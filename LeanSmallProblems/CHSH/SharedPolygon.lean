module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith

/-! # Intervals and uniform distance in the polygon cone

For nonnegative numbers, every side must be bounded by the sum of all
other sides. The TV normalization in this application is half the
coordinatewise distance. The identification with the two physical
models on cycles is a separate argument.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Polygon

variable {I : Type*} [Fintype I] [DecidableEq I]

def Sides (x : I → ℝ) := (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ ∑ j ∈ univ.erase i, x j

variable {l u : I → ℝ}

theorem whole (hl : ∀ i, 0 ≤ l i) (h : ∀ i, l i ≤ u i) :
    (∀ x : I → ℝ, (∀ i, l i ≤ x i ∧ x i ≤ u i) → Sides x) ↔
      ∀ i, u i ≤ ∑ j ∈ univ.erase i, l j := by
  constructor
  · intro H i
    let x := fun j => if j = i then u i else l j
    have hx : ∀ j, l j ≤ x j ∧ x j ≤ u j := by
      intro j
      by_cases he : j = i
      · subst j; simp [x,h i]
      · simp [x,he,h j]
    apply le_trans _ (le_of_eq (sum_congr rfl (f := x) fun j hj =>
      show x j = l j by simp [x,(mem_erase.mp hj).1]))
    simpa [x] using (H x hx).2 i
  · intro p x hx
    exact ⟨fun i => (hl i).trans (hx i).1,fun i =>
      (hx i).2.trans ((p i).trans (sum_le_sum fun j _ => (hx j).1))⟩

lemma truncated (hu : ∀ i, 0 ≤ u i) :
    Sides (fun i => min (u i) (∑ j ∈ univ.erase i, u j)) := by
  constructor
  · exact fun _ => le_min (hu _) (sum_nonneg fun i _ => hu i)
  intro i
  by_cases h : ∀ j ∈ univ.erase i, u j ≤ ∑ k ∈ univ.erase j, u k
  · rw [sum_congr (s₂ := univ.erase i) (g := u) rfl (fun j hj => min_eq_left (h j hj))]
    exact min_le_right _ _
  push Not at h
  obtain ⟨j,hj,hlt⟩ := h
  refine le_trans ?_ (single_le_sum (f := fun s => min (u s) (∑ k ∈ univ.erase s, u k))
    (fun s _ => le_min (hu _) (sum_nonneg fun k _ => hu k)) hj)
  rw [min_eq_right hlt.le]
  exact (min_le_left _ _).trans (single_le_sum (f := u) (fun k _ => hu k)
    (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hj).1,mem_univ _⟩))

theorem intersects (hu : ∀ i, 0 ≤ u i) (h : ∀ i, l i ≤ u i) :
    (∃ x : I → ℝ, Sides x ∧ ∀ i, l i ≤ x i ∧ x i ≤ u i) ↔
      ∀ i, l i ≤ ∑ j ∈ univ.erase i, u j := by
  constructor
  · rintro ⟨x,hx,hb⟩ i
    exact (hb i).1.trans ((hx.2 i).trans (sum_le_sum fun j _ => (hb j).2))
  · intro p
    exact ⟨_,truncated hu,fun i => ⟨le_min (h i) (p i),min_le_left _ _⟩⟩

theorem distance_iff {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) {d : ℝ} (hd : 0 ≤ d) :
    (∃ x : I → ℝ, Sides x ∧ ∀ i, |x i - p i| ≤ 2*d) ↔
      ∀ i, p i - ∑ j ∈ univ.erase i, p j ≤ (Fintype.card I : ℝ) * (2*d) := by
  have e (x : I → ℝ) (i : I) : |x i - p i| ≤ 2*d ↔
      p i - 2*d ≤ x i ∧ x i ≤ p i + 2*d := by
    rw [abs_le]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp_rw [e]
  rw [intersects (fun i => by linarith [hp i]) (fun i => by linarith)]
  apply forall_congr'
  intro i
  have c := sum_erase_add (s := univ) (fun _ : I => 2*d) (mem_univ i)
  conv_rhs at c => rw [sum_const,card_univ,nsmul_eq_mul]
  rw [sum_add_distrib]
  constructor <;> intro H <;> linarith

end CHSH.Quantum.Shared.Polygon
