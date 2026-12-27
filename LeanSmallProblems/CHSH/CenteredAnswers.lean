module
public import LeanSmallProblems.CHSH.CenteredRays

/-! # Answer labels that remain neutral after merging independent blocks -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
open Axis Bundle

abbrev Role (J : Type*) := Bool ⊕ J
abbrev Answer (J : Type*) := Option (Role J)

variable {J I : Type*} [Fintype J]

def Clear (role : Role J) (v : Column J) : Prop :=
  match role with
  | .inl true => v.u = v.mass
  | .inl false => v.u = 0
  | .inr k => ∀ j, j ≠ k → v.w j = 0

theorem Clear.inactive {role : Role J} {v : Column J} (h : Clear role v) :
    ¬ v.Active := by
  intro hv
  rcases role with (_ | _) | k
  · exact hv.1.ne' h
  · exact hv.2.1.ne h
  obtain ⟨j,hj,hp⟩ := hv.2.2 k
  exact hp.ne' (h j hj)

theorem Clear.whole [Fintype I] {role : Role J} {v : I → Column J}
    (h : ∀ i, Clear role (v i)) : Clear role (Column.whole v) := by
  rcases role with (_ | _) | k
  · exact sum_eq_zero fun i _ => h i
  · change (∑ i, (v i).u) = ∑ j, ∑ i, (v i).w j
    rw [sum_comm (f := fun j i => (v i).w j)]
    exact sum_congr rfl fun i _ => h i
  exact fun j hj => sum_eq_zero fun i _ => h i j hj

theorem answer_count (J : Type*) [Fintype J] : Fintype.card (Answer J) = Fintype.card J + 3 := by
  simp only [Answer, Role, Fintype.card_option, Fintype.card_sum, Fintype.card_bool]
  omega

namespace Tilt
variable {c : ℝ} (t : Tilt c) [DecidableEq J] (l j : J)

def device := Pure.probe t.plus t.normal fun b => if b then l else j

theorem weight (v : Space Bool) (k : J) :
    ((t.device l j).read v).w k =
      (if l = k then v true ^ 2 else 0) + (if j = k then v false ^ 2 else 0) := by
  rw [device, Pure.weight, Fintype.sum_bool]
  rfl

theorem other (v : Space Bool) (k : J) (hk : k ≠ l) :
    ((t.device l j).read v).w k = (if j = k then v false ^ 2 else 0) ∧
    ((t.device l j).read v).z k =
      (if j = k then v false * (⟪t.plus, v⟫ * t.b) else 0) := by
  rw [weight, device, Pure.entry, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_true, ite_false, ite_eq_right (Ne.symm hk), zero_add]
  exact ⟨trivial, rfl⟩

def neutral (p n f g : ℝ) : Role J → Space Bool
  | .inl true => t.pos p
  | .inl false => t.neg n
  | .inr k => if k = l then up f else if k = j then down g else 0

theorem clear (p n f g : ℝ) (r : Role J) :
    Clear r ((t.device l j).read (t.neutral l j p n f g r)) := by
  rcases r with (_ | _) | k
  · simp only [Clear, neutral, device, Pure.plus, dot_neg, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
  · rw [Clear, neutral, Probe.mass, device, Pure.plus, dot_pos, ← real_inner_self_eq_norm_sq,
      dot]
    simp only [pos, high, low]
    linear_combination (√p) ^ 2 * t.unit * (-1)
  change ∀ i, i ≠ k → _
  intro i hi
  rw [weight, neutral]
  by_cases hl : k = l
  · subst l
    simp [up, Ne.symm hi]
  by_cases hj : k = j
  · subst j
    simp [hl, down, Ne.symm hi]
  simp [hl, hj]

theorem neutral_sum (hj : j ≠ l) (p n f g : ℝ)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∑ r, t.value (t.neutral l j p n f g r) = corners p n f g := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, ← t.four p n f g hp hn hf hg]
  have hh (k : J) : t.value (t.neutral l j p n f g (.inr k)) =
      (if l = k then t.value (up f) else 0) + (if j = k then t.value (down g) else 0) := by
    by_cases h : k = l
    · simp [neutral, h, hj]
    by_cases hh : k = j
    · simp [neutral, hh, hj, Ne.symm hj]
    simp [neutral, h, hh, Ne.symm h, Ne.symm hh, t.zero]
  simp_rw [hh, sum_add_distrib, Fintype.sum_ite_eq]
  rw [add_assoc _ (t.value (up f))]
  rfl

end Tilt

end CHSH.Centered
