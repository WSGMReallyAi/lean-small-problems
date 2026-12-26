module

public import LeanSmallProblems.TopKVoting.SparseCover

/-! # Moving diagonal zeros to individual replicas

Each potential zero has an ordinary radius in its own column. On a
ballot, names weakly before the zero must still fit below its inversion
budget. Assigning the zero to one out of L replicas costs at most 2/L
in every column. The aggregate lower-bound problem is unchanged.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseReplicas
open SparseDual SparseMatrix SparseCover Decision Biased

structure Design (A V : Type) [Fintype A] [Fintype V] where
  key : V → A → ℕ
  last : ℕ
  w : V → ℝ
  w0 : ∀ i, 0 ≤ w i
  w1 : ∑ i, w i = 1
  p : A → ℝ
  prob : p ∈ simplex A
  x : A → A → ℝ
  I : V → A → ℝ
  box : ∀ s a, 0 ≤ x s a ∧ x s a ≤ 2
  I0 : ∀ i s, 0 ≤ I i s
  col : ∀ a, 1 + (∑ i, w i * (if key i a ≤ last then 1 else 0)) ≤ ∑ s, x s a
  ref : ∀ i s a, key i a ≤ last → x s a - p s ≤ I i s
  front : ∀ i s a, key i a ≤ last → key i a ≤ key i s → x s a ≤ I i s
  order : ∀ i s a b, key i a ≤ last → key i a ≤ key i b → x s a - x s b ≤ I i s

variable {A V : Type} [Fintype A] [Fintype V] {c : ℝ}

namespace Design
variable (G : Design A V)

def M := ∑ s, ∑ i, G.w i * G.I i s

def Covers (u : A → ℝ) := (∀ a, 0 ≤ u a) ∧
  ∀ i, 1 ≤ ∑ a, if G.key i a ≤ G.last then u a else 0

abbrev Names (A : Type) (L : ℕ) := Option (A × Fin L)

variable {L : ℕ}

def priority (i : V) : Names A L → ℕ
  | none => G.last + 1
  | some a => G.key i a.1

open scoped Classical in
def radius (s : A × Fin L) : Names A L → ℝ
  | none => G.p s.1
  | some a => if s = a then 0 else G.x s.1 a.1

lemma positive (s : A × Fin L) (a : Names A L) : 0 ≤ G.radius s a := by
  cases a with
  | none => exact G.prob.1 _
  | some a =>
    unfold radius
    dsimp
    split
    · exact le_rfl
    exact (G.box _ _).1

lemma drop (i : V) (s : A × Fin L) (a b : Names A L)
    (ha : G.priority i a ≤ G.last) (hb : G.priority i a ≤ G.priority i b) :
    G.radius s a - G.radius s b ≤ G.I i s.1 := by
  cases a with
  | none => simp [priority] at ha
  | some a =>
    have h₁ : G.radius s (some a) ≤ G.x s.1 a.1 := by
      simp only [radius]
      split
      · exact (G.box _ _).1
      exact le_rfl
    refine (sub_le_sub_right h₁ _).trans ?_
    cases b with
    | none => exact G.ref i s.1 a.1 ha
    | some b =>
      simp only [radius]
      split
      next he =>
        subst b
        rw [sub_zero]
        exact G.front i s.1 a.1 ha hb
      exact G.order i s.1 a.1 b.1 ha hb

def replica (L : ℕ) [NeZero L] : Instance (Names A L) V (A × Fin L) where
  key := G.priority
  last := G.last
  d := none
  w := G.w
  w0 := G.w0
  w1 := G.w1
  missed _ := Nat.lt_succ_self _
  x := G.radius
  z _ := 1 / L
  I i s := G.I i s.1
  z0 _ := by positivity
  x0 := G.positive
  zero s := ⟨some s,by simp [radius]⟩
  ref := by
    rw [Fintype.sum_prod_type]
    have hl := NeZero.ne L
    simp [radius,G.prob.2,hl]
  I0 i s := G.I0 i s.1
  drop := G.drop

def weight (u : A → ℝ) (a : Names A L) : ℝ :=
  a.elim 0 fun b => u b.1 / L

variable (L : ℕ) [NeZero L]

lemma mass (u : A → ℝ) : ∑ a : Names A L, weight u a = ∑ a, u a := by
  simp only [Fintype.sum_option,Fintype.sum_prod_type,weight,Option.elim_none,Option.elim_some,
    zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hL := NeZero.pos L
  exact sum_congr rfl fun _ _ => by field_simp

lemma cover {u : A → ℝ} (hu : G.Covers u) : (G.replica L).Covers (weight u) := by
  refine ⟨?_,fun i => (hu.2 i).trans_eq ?_⟩
  · rintro (_|a)
    · exact le_rfl
    exact div_nonneg (hu.1 _) (Nat.cast_nonneg _)
  have hL := NeZero.pos L
  simp [Fintype.sum_option,Fintype.sum_prod_type,weight,replica,priority,
    NeZero.ne L,← mul_div_assoc]

lemma price_eq : (G.replica L).M = G.M := by
  simp only [Instance.M,Fintype.sum_prod_type,replica,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,M]
  apply sum_congr rfl
  intro a _
  have hL := NeZero.pos L
  field_simp

lemma column (a : A × Fin L) :
    (G.replica L).X (some a) = (∑ s, G.x s a.1) - G.x a.1 a.1 / L := by
  classical
  have he (s : A × Fin L) : G.radius s (some a) =
      G.x s.1 a.1 - if s = a then G.x a.1 a.1 else 0 := by
    by_cases h : s = a <;> simp [h,radius]
  simp only [Instance.X,replica,he,mul_sub,sum_sub_distrib]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  · have hL := NeZero.pos L
    exact sum_congr rfl fun _ _ => by field_simp
  ring

lemma gap (a : Names A L) :
    1 - 2 / L ≤ (G.replica L).X a - (G.replica L).t a := by
  cases a with
  | none =>
    have he : (G.replica L).X none = 1 := (G.replica L).ref
    rw [he]
    have ht : (G.replica L).t none = 0 := by simp [Instance.t,replica,priority]
    rw [ht,sub_zero]
    exact sub_le_self _ (by positivity)
  | some a =>
    rw [column]
    change _ ≤ _ - ∑ i, G.w i * (if G.key i a.1 ≤ G.last then 1 else 0)
    linarith only [G.col a.1,div_le_div_of_nonneg_right (G.box a.1 a.1).2 (Nat.cast_nonneg L)]

variable {L}

theorem bound (h : Uniform c) (hc : 0 ≤ c) {u : A → ℝ} (hu : G.Covers u) :
    c ≤ (G.M - 1) * ∑ a, u a := by
  by_contra! ht
  have hg := sub_pos.mpr ht
  have hsum := sum_nonneg (s := univ) fun a _ => hu.1 a
  obtain ⟨L,hL⟩ := exists_nat_gt (2 * (∑ a, u a) / (c - (G.M - 1) * ∑ a, u a))
  have h₀ : (0:ℝ) < L := lt_of_le_of_lt (by positivity) hL
  let _ : NeZero L := ⟨by exact_mod_cast h₀.ne'⟩
  have he := (G.replica L).bound h hc (G.gap L) (G.cover L hu)
  rw [mass,price_eq,sub_sub_eq_add_sub,add_sub_right_comm,add_mul,
    div_mul_eq_mul_div] at he
  linarith only [he,(div_lt_iff₀ h₀).mpr (by linarith only [(div_lt_iff₀ hg).mp hL] :
    2 * (∑ a, u a) < (c - (G.M - 1) * ∑ a, u a) * L)]

end Design
variable {n k : ℕ} [NeZero n]

def original (E : Election V k n) (hk : 0 < k) (Y : Table n) (hY : Y ∈ domain E) :
    Design (Fin n) V where
  key i := rank (E.b i)
  last := k - 1
  w := E.w
  w0 := E.w0
  w1 := E.w1
  p := fun s => Y s E.d
  prob := ⟨fun s => hY.1.1 s _,hY.2.2.1⟩
  x := Y
  I i s := inversion (E.b i) (Y s)
  box s a := ⟨hY.1.1 s a,hY.1.2 s a⟩
  I0 _ _ := le_max_left _ _
  col a := by simpa only [Election.t,seen _ hk] using hY.2.2.2 a
  ref i s a ha := by
    have hd := (SparseCover.original E hk Y hY).missed i
    exact rank_drop _ hk a E.d (Y s) ha (ha.trans hd.le)
  front i s a ha he := by
    simpa only [hY.2.1,sub_zero] using rank_drop (E.b i) hk a s (Y s) ha he
  order i s a u := rank_drop _ hk a u (Y s)

/-- Diagonal entries may be freed without changing any nonnegative
uniform bound. The other comparisons still use a common radius matrix. -/
theorem uniform_iff (hc : 0 ≤ c) : Uniform c ↔
    ∀ (A V : Type) [Fintype A] [Fintype V] (G : Design A V) (u : A → ℝ),
      G.Covers u → c ≤ (G.M - 1) * ∑ a, u a := by
  constructor
  · exact fun h _ _ _ _ G _ => G.bound h hc
  intro H V _ k n _ hk _ E
  rw [compact_iff]
  intro Y hY
  let G := original E hk Y hY
  let u (_ : Fin n) := 1 / (k : ℝ)
  have hcov : G.Covers u := by
    refine ⟨fun _ => by unfold u; positivity,?_⟩
    intro i
    simp only [G,original,seen _ hk,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [u,ne_of_gt hk]
  have hh := H _ _ G u hcov
  have he : ∑ a, u a = (n:ℝ) / k := by simp [u,div_eq_mul_inv]
  change c ≤ (price E Y - 1) * ∑ a, u a at hh
  rw [he,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < k)] at hh
  have hn := NeZero.pos n
  have hh' := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr hh
  linarith

end TopKVoting.SparseReplicas
