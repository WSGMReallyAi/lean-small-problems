module

public import LeanSmallProblems.TopKVoting.SparseReplicas
public import LeanSmallProblems.TopKVoting.Marginal

/-! # An exact test using a common marginal rate and active voters

Each label has a fixed nonnegative floor at the omitted reference,
and can receive a further allocation. A common shift of one row does
not change any of its internal differences. The marginal price sees
only the voters where those differences or the reference dominate
the weak prefix bound.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseThreshold
open SparseCover SparseReplicas Marginal

structure Frame (A V : Type) [Fintype A] [Fintype V] where
  key : V → A → ℕ
  last : ℕ
  w : V → ℝ
  w0 : ∀ i, 0 ≤ w i
  w1 : ∑ i, w i = 1
  l : A → ℝ
  l0 : ∀ s, 0 ≤ l s
  l1 : ∑ s, l s ≤ 1
  y : A → A → ℝ
  y0 : ∀ s a, 0 ≤ y s a
  col : ∀ a, (∑ s, l s) + (∑ i, w i * (if key i a ≤ last then 1 else 0)) ≤ ∑ s, y s a
  H : A → V → ℝ
  D : A → V → ℝ
  H0 : ∀ s i, 0 ≤ H s i
  D0 : ∀ s i, 0 ≤ D s i
  ref : ∀ i s a, key i a ≤ last → y s a - l s ≤ H s i + D s i
  front : ∀ i s a, key i a ≤ last → key i a ≤ key i s → y s a ≤ H s i
  order : ∀ i s a b, key i a ≤ last → key i a ≤ key i b → y s a - y s b ≤ H s i + D s i

variable {A V : Type} [Fintype A] [Fintype V] {c : ℝ}

lemma cap (y : A → ℝ) (hy : ∀ j, 0 ≤ y j) {u : ℝ} (hu : u ≤ 2)
    (h : u ≤ ∑ j, y j) : u ≤ ∑ j, min (y j) 2 := by
  by_cases he : ∀ j, y j ≤ 2
  · simpa only [min_eq_left (he _)] using h
  push Not at he
  obtain ⟨j,hj⟩ := he
  exact hu.trans ((min_eq_right hj.le).ge.trans
    (single_le_sum (f := fun j => min (y j) 2)
      (fun a _ => le_min (hy a) (by norm_num)) (mem_univ _)))

lemma cap_drop {x y I : ℝ} (h : x - y ≤ I) (hI : 0 ≤ I) : min x 2 - min y 2 ≤ I := by
  rcases le_total y 2 with hy|hy
  · rw [min_eq_left hy]
    exact (sub_le_sub_right (min_le_left _ _) _).trans h
  rw [min_eq_right hy]
  exact (sub_nonpos.mpr (min_le_right _ _)).trans hI

namespace Frame
variable (F : Frame A V)

def Covers (u : A → ℝ) := (∀ a, 0 ≤ u a) ∧
  ∀ i, 1 ≤ ∑ a, if F.key i a ≤ F.last then u a else 0

def B := 1 - ∑ s, F.l s

def fixed := (∑ s, ∑ i, F.w i * F.H s i) - ∑ s, F.l s

variable {p : A → ℝ} (hp : Budget F.B p)

include hp in
lemma price0 (s : A) (i : V) : 0 ≤ F.H s i + p s + max (F.D s i - p s) 0 :=
  add_nonneg (add_nonneg (F.H0 s i) (hp.1 s)) (le_max_right _ _)

def shift (hp : Budget F.B p) : Design A V where
  key := F.key
  last := F.last
  w := F.w
  w0 := F.w0
  w1 := F.w1
  p s := F.l s + p s
  prob := ⟨fun s => add_nonneg (F.l0 s) (hp.1 s),by
    rw [sum_add_distrib,hp.2,B]; ring⟩
  x s a := min (F.y s a + p s) 2
  I i s := F.H s i + p s + max (F.D s i - p s) 0
  box s a := ⟨le_min (add_nonneg (F.y0 s a) (hp.1 s)) (by norm_num),min_le_right _ _⟩
  I0 i s := F.price0 hp s i
  col a := by
    apply cap _ (fun s => add_nonneg (F.y0 s a) (hp.1 s))
    · have hw : (∑ i, F.w i * (if F.key i a ≤ F.last then (1:ℝ) else 0)) ≤ ∑ i, F.w i :=
        sum_le_sum fun i _ => by split <;> simp [F.w0]
      linarith only [F.w1,hw]
    rw [sum_add_distrib,hp.2,B]
    linarith only [F.col a]
  ref i s a ha := by
    linarith only [F.ref i s a ha,min_le_left (F.y s a + p s) 2,le_max_left (F.D s i - p s) 0]
  front i s a ha hb := by
    linarith only [F.front i s a ha hb,min_le_left (F.y s a + p s) 2,le_max_right (F.D s i - p s) 0]
  order i s a b ha hb := cap_drop
    (by linarith only [F.order i s a b ha hb,le_max_left (F.D s i - p s) 0]) (F.price0 hp s i)

lemma cost (hp : Budget F.B p) :
    (F.shift hp).M - 1 = F.fixed + total F.w F.D p := by
  simp only [Design.M,shift,mul_add,sum_add_distrib,← sum_mul,F.w1,one_mul,hp.2,
    B,fixed,total,charge]
  ring

variable [Nonempty A]

/-- A single rate, including all ties, certifies an optimum over
all common row shifts. -/
theorem saddle :
    ∃ p, Budget F.B p ∧ ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ Rate F.w F.D p r ∧
      ∃ μ, Selection F.w r μ ∧ F.fixed + value F.D F.B r μ = F.fixed + total F.w F.D p := by
  obtain ⟨p,hp,r,hr,hr',he,μ,hm,h⟩ := strong F.w F.D F.w0 (sub_nonneg.mpr F.l1)
  exact ⟨p,hp,r,hr,hr'.trans_eq F.w1,he,μ,hm,congrArg (F.fixed + ·) h⟩

end Frame

def lift (G : Design A V) : Frame A V where
  key := G.key
  last := G.last
  w := G.w
  w0 := G.w0
  w1 := G.w1
  l := G.p
  l0 := G.prob.1
  l1 := G.prob.2.le
  y := G.x
  y0 s a := (G.box s a).1
  col a := G.prob.2.symm ▸ G.col a
  H s i := G.I i s
  D _ _ := 0
  H0 s i := G.I0 i s
  D0 _ _ := le_rfl
  ref i s a ha := by simpa using G.ref i s a ha
  front := G.front
  order i s a b ha hb := by simpa using G.order i s a b ha hb

/-- Exact criterion for every nonnegative lower bound on half the sparse
coefficient, over all list lengths, weights and common radius matrices. -/
theorem uniform_iff (hc : 0 ≤ c) : Uniform c ↔
    ∀ (A V : Type) [Fintype A] [Fintype V] [Nonempty A] (F : Frame A V) (u : A → ℝ),
    F.Covers u → ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ ∃ μ, Selection F.w r μ ∧
      c ≤ (F.fixed + value F.D F.B r μ) * ∑ a, u a := by
  rw [SparseReplicas.uniform_iff hc]
  constructor
  · intro h A V _ _ _ F u hu
    obtain ⟨p,hp,r,hr,hr',_,μ,hm,he⟩ := F.saddle
    refine ⟨r,hr,hr',μ,hm,?_⟩
    rw [he,← F.cost hp]
    exact h _ _ (F.shift hp) u hu
  intro h A V _ _ G u hu
  have : Nonempty A := by
    by_contra! h₀
    simpa using G.prob.2
  obtain ⟨r,_,_,μ,_,he⟩ := h A V (lift G) u hu
  simpa [Frame.fixed,Frame.B,value,lift,G.prob.2,Design.M] using he

end TopKVoting.SparseThreshold
