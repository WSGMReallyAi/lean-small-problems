module
public import LeanSmallProblems.BlackHoles.RotationFloorTreeWeight

/-! # Stopping binary words at a prescribed total cost
See notes/rotation-tree.md. At either child the remaining budget uses
truncated subtraction, so an overshoot terminates immediately.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreeStop
open RotationFloorTreeWeight Finset

def charge (b : Bool) : ℕ := if b then 80 else 576

theorem stepPrice (b : Bool) (B : ℕ) :
    (2 : ℝ) ^ B * weight b ^ 256 ≤ 2 ^ (B - charge b) := by
  have pr : price b = ((2 : ℝ) ^ charge b)⁻¹ := by cases b <;> rfl
  refine le_trans (mul_le_mul_of_nonneg_left (priceBound b) (by positivity)) ?_
  rw [pr, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem child {x y : ℝ} (py : 0 ≤ y) {B : ℕ} (b : Bool)
    (fail : x ^ 256 < 2 ^ B) (paid : (2 : ℝ) ^ (B - charge b) ≤ y ^ 256) :
    x * weight b < y := by
  have pw : 0 < weight b := by cases b <;> norm_num [weight]
  have lt : (x * weight b) ^ 256 < y ^ 256 := by
    rw [mul_pow]
    exact (mul_lt_mul_of_pos_right fail (pow_pos pw _)).trans_le ((stepPrice b B).trans paid)
  by_contra! h
  exact lt.not_ge (pow_le_pow_left₀ py h _)

/-- The positivity assumption is required only at zero budget. -/
theorem countLower (N : ℕ → ℕ) (base : 1 ≤ N 0)
    (fork : ∀ B, 0 < B → N (B - 80) + N (B - 576) ≤ N B) (B : ℕ) :
    (2 : ℝ) ^ B ≤ (N B : ℝ) ^ 256 := by
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    rcases Nat.eq_zero_or_pos B with h|h
    · subst B
      rw [pow_zero]
      exact one_le_pow₀ (by exact_mod_cast base)
    by_contra! fail
    have left := child (Nat.cast_nonneg _) true fail
      (ih (B - 80) (by omega))
    have right := child (Nat.cast_nonneg _) false fail
      (ih (B - 576) (by omega))
    change (N B : ℝ) * (4 / 5) < N (B - 80) at left
    change (N B : ℝ) * (1 / 5) < N (B - 576) at right
    have bd : (N (B - 80) : ℝ) + N (B - 576) ≤ N B := by exact_mod_cast fork B h
    linarith

/-- Stop as soon as the accumulated charge reaches the budget. -/
def leaves (n : ℕ) : Finset (List Bool) :=
  if n = 0 then {[]} else
    ((leaves (n - 80)).image (List.cons true)) ∪
      ((leaves (n - 576)).image (List.cons false))
termination_by n
decreasing_by all_goals omega

theorem split (n : ℕ) :
    (leaves (n + 1)).card =
      (leaves (n + 1 - 80)).card + (leaves (n + 1 - 576)).card := by
  have dis (s t : Finset (List Bool)) :
      Disjoint (s.image (List.cons true)) (t.image (List.cons false)) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    obtain ⟨w, _, eq⟩ := mem_image.mp h
    simp at eq
  have inj (b : Bool) : Function.Injective (List.cons b) := by
    intro u v h
    simpa using h
  rw [leaves, ite_eq_right (Nat.succ_ne_zero n), card_union_of_disjoint (dis _ _),
    card_image_of_injective _ (inj true), card_image_of_injective _ (inj false)]

theorem leafCount (B : ℕ) : (2 : ℝ) ^ B ≤ ((leaves B).card : ℝ) ^ 256 := by
  apply countLower (fun n => (leaves n).card) _ _ B
  · rw [leaves, ite_eq_left rfl, card_singleton]
  · intro n h
    cases n with
    | zero => omega
    | succ k => exact (split k).ge

def totalCharge (w : List Bool) : ℕ := (w.map charge).sum

theorem leafCharge (B : ℕ) (w : List Bool) (hw : w ∈ leaves B) :
    B ≤ totalCharge w ∧ totalCharge w < B + 576 ∧ (B = 0 → totalCharge w = 0) := by
  induction B using Nat.strong_induction_on generalizing w with
  | ind B ih =>
    cases B with
    | zero =>
      rw [leaves, ite_eq_left rfl, mem_singleton] at hw
      subst w
      simp [totalCharge]
    | succ n =>
      rw [leaves, ite_eq_right (Nat.succ_ne_zero n)] at hw
      rcases mem_union.mp hw with ht|hf
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
        have bounds := ih (n + 1 - 80) (by omega) v hv
        have add : totalCharge (true :: v) = 80 + totalCharge v := by
          simp [totalCharge, charge]
        simp only [add, Nat.succ_ne_zero, false_implies, and_true]
        omega
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hf
        have bounds := ih (n + 1 - 576) (by omega) v hv
        have add : totalCharge (false :: v) = 576 + totalCharge v := by
          simp [totalCharge, charge]
        simp only [add, Nat.succ_ne_zero, false_implies, and_true]
        omega

end RotationFloorTreeStop
