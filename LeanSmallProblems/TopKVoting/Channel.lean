module

public import LeanSmallProblems.TopKVoting.SparseTransport

/-! # Independent budgets on finite sets of comparisons

An absolute flow variable for each budget and ordered pair replaces a
probability distribution over the product of the choice sets.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Channel
open Decision SparseTransport SparseDual Paper Biased

variable {C : Type} [Fintype C] {n : ℕ} [NeZero n]

abbrev Edge (n : ℕ) := Fin n × Fin n

open scoped Classical in
def use (A : Edge n → Prop) (e : Edge n) (x : Fin n → ℝ) :=
  if A e then x e.1 - x e.2 else 0

def column (A : Edge n → Prop) (e : Edge n) (a : Fin n) :=
  use A e (Pi.single a 1)

omit [NeZero n] in
lemma linear (A : Edge n → Prop) (e : Edge n) (x : Fin n → ℝ) :
    ∑ a, x a * column A e a = use A e x := by
  unfold column use
  split
  · simp [Pi.single_apply,mul_sub,sum_sub_distrib]
  simp

/-- Disallowed edges and loops idle. All sums are in absolute units. -/
def Sends (A : C → Edge n → Prop) (u : C → ℝ) (b : Fin n → ℝ) :=
  ∃ f : C → Edge n → ℝ, (∀ i e, 0 ≤ f i e) ∧ (∀ i, ∑ e, f i e = u i) ∧
    ∀ a, ∑ i, ∑ e, f i e * column (A i) e a = b a

variable (A : C → Edge n → Prop) (u : C → ℝ) (b : Fin n → ℝ)

omit [NeZero n] in
lemma weak (h : Sends A u b) (x : Fin n → ℝ) (M : C → ℝ)
    (hm : ∀ i e, use (A i) e x ≤ M i) :
    ∑ a, x a * b a ≤ ∑ i, u i * M i := by
  obtain ⟨f,hf,hu,hb⟩ := h
  simp only [← hb,← hu,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  simp only [mul_left_comm (x _) (f _ _),← mul_sum,linear]
  exact mul_le_mul_of_nonneg_left (hm i e) (hf i e)

/-- Exact finite separation for an arbitrary collection of budgets. -/
theorem exact_iff (hu : ∀ i, 0 ≤ u i) (M : C → (Fin n → ℝ) → ℝ)
    (hm : ∀ i x e, use (A i) e x ≤ M i x) (he : ∀ i x, ∃ e, use (A i) e x = M i x) :
    Sends A u b ↔ ∀ x : Fin n → ℝ, ∑ a, x a * b a ≤ ∑ i, u i * M i x := by
  classical
  constructor
  · exact fun h x => weak A u b h x _ (fun i => hm i x)
  intro h
  let v (m : C → Edge n) (a : Fin n) := ∑ i, u i * column (A i) (m i) a
  have hv (x : Fin n → ℝ) : ∃ m, ∑ a, x a * b a ≤ ∑ a, x a * v m a := by
    choose m hmax using fun i => he i x
    refine ⟨m,(h x).trans_eq ?_⟩
    simp only [v,mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    simp only [mul_left_comm (x _) (u _),← mul_sum,linear,hmax]
  obtain ⟨p,hp,hp'⟩ := (moment_image v b).mpr hv
  let f (i : C) (e : Edge n) := ∑ m, if m i = e then p m * u i else 0
  refine ⟨f,fun i e => sum_nonneg fun m _ => ?_,?_,?_⟩
  · split
    · exact mul_nonneg (hp.1 m) (hu i)
    exact le_rfl
  · intro i
    unfold f
    rw [sum_comm]
    simp [← sum_mul,hp.2]
  intro a
  rw [← hp']
  simp only [f,v,sum_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset (C → Edge n)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [ite_mul,mul_assoc]

variable {V : Type} [Fintype V] {k : ℕ} (E : Election V k n)

theorem sparse_iff [DecidableEq V] (q : Fin n → ℝ) (r : ℝ) (s : Fin n) :
    Ships E q r s ↔ Sends (fun i e => Above (E.b i) e.1 e.2) E.w (demand E q r s) := by
  rw [support,exact_iff _ _ _ E.w0 (fun i x => inversion (E.b i) x)
    (fun i x e => edge_le (E.b i) e x) (fun i x => choose_edge (E.b i) x)]
  apply forall_congr'
  intro x
  rw [dot,sub_le_iff_le_add,Election.drop]

/-- The sparse game in absolute row flows. -/
theorem sparse {c : ℝ} (hc : 0 ≤ c) (hne : ∃ a, a ≠ E.d) :
    E.Lower c ↔ ∃ q ∈ simplex (Fin n), ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      c = E.valueAt q - r ∧
      ∀ s, Sends (fun i e => Above (E.b i) e.1 e.2) E.w (demand E q r s) := by
  classical
  rw [dual E hc hne]
  simp_rw [sparse_iff]

end TopKVoting.Channel
