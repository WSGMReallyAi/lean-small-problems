module
public import LeanSmallProblems.CHSH.SharedExactMenu

/-! # Inversion of the two letter bases used by the rectangle construction

The alphabet can be any finite type.  With penalty one the score is the
complement incidence transform, with penalty two the signed transform.
The statements include both directions and the positivity test. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Rectangle

variable {Y : Type*} [Fintype Y]

def transform (k : ℝ) (w : Y → ℝ) (y : Y) : ℝ :=
  (∑ j, w j) - k * w y

def recover (k : ℝ) (F : Y → ℝ) (y : Y) : ℝ :=
  ((∑ j, F j) / (Fintype.card Y - k) - F y) / k

theorem transform_sum [DecidableEq Y] (k : ℝ) (w : Y → ℝ) (y : Y) :
    (∑ j, (1 - k * (if y = j then 1 else 0)) * w j) = transform k w y := by
  simp [transform, sub_mul, sum_sub_distrib]

theorem sum_transform (k : ℝ) (w : Y → ℝ) :
    ∑ j, transform k w j = (Fintype.card Y - k) * ∑ j, w j := by
  simp [transform, sum_sub_distrib, ← mul_sum, sub_mul]

variable {k : ℝ} (hk : 0 < k) (hd : k < Fintype.card Y)

include hk hd in
theorem recover_transform (w : Y → ℝ) : recover k (transform k w) = w := by
  funext y
  unfold recover
  rw [sum_transform, mul_div_cancel_left₀ _ (sub_pos.mpr hd).ne']
  simp [transform, mul_div_cancel_left₀ _ hk.ne']

include hk hd in
theorem sum_recover (F : Y → ℝ) :
    ∑ j, recover k F j = (∑ j, F j) / (Fintype.card Y - k) := by
  unfold recover
  rw [← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp [(sub_pos.mpr hd).ne', hk.ne']
  ring

include hk hd in
theorem transform_recover (F : Y → ℝ) : transform k (recover k F) = F := by
  funext y
  unfold transform
  rw [sum_recover hk hd]
  unfold recover
  field_simp [hk.ne']
  ring

include hk hd in
theorem transform_iff (w F : Y → ℝ) : transform k w = F ↔ w = recover k F := by
  constructor
  · rintro rfl
    exact (recover_transform hk hd w).symm
  · rintro rfl
    exact transform_recover hk hd F

include hk hd in
theorem recover_pos_iff (F : Y → ℝ) (y : Y) :
    0 < recover k F y ↔ (Fintype.card Y - k) * F y < ∑ j, F j := by
  rw [recover, lt_div_iff₀ hk, zero_mul, sub_pos, lt_div_iff₀ (sub_pos.mpr hd), mul_comm (F y)]

section OneException
variable [DecidableEq Y] (o : Y) (top low : ℝ)

/-- All letters except perhaps one attain the same upper value. -/
def profile (y : Y) : ℝ := if y = o then low else top

theorem sum_profile :
    ∑ y, profile o top low y = (Fintype.card Y - 1 : ℝ) * top + low := by
  have h (y : Y) : profile o top low y = top + if y = o then low - top else 0 := by
    by_cases h : y = o <;> simp [profile, h]
  simp_rw [h, sum_add_distrib]
  simp
  ring

include hk hd in
theorem recover_lower (h1 : 1 ≤ k) (ht : low ≤ top) (hl : 0 ≤ low) (y : Y) :
    low / ((Fintype.card Y - k) * k) ≤ recover k (profile o top low) y := by
  rw [recover, sum_profile, div_mul_eq_div_div, div_le_div_iff_of_pos_right hk]
  have hy : profile o top low y ≤ top := by
    unfold profile
    split <;> linarith
  rw [le_sub_iff_add_le, div_add' _ _ _ (sub_pos.mpr hd).ne',
    div_le_div_iff_of_pos_right (sub_pos.mpr hd)]
  nlinarith [mul_le_mul_of_nonneg_left hy (sub_pos.mpr hd).le,
    mul_nonneg (sub_nonneg.mpr h1) (hl.trans ht)]

include hk hd in
theorem recover_pos (h1 : 1 ≤ k) (ht : low ≤ top) (hl : 0 < low) (y : Y) :
    0 < recover k (profile o top low) y :=
  (div_pos hl (mul_pos (sub_pos.mpr hd) hk)).trans_le
    (recover_lower hk hd o top low h1 ht hl.le y)

end OneException

include hk hd in
/-- Stability bound for the inverse, valid for any real penalty strictly
between zero and the alphabet size, even for profiles with many levels. -/
theorem recover_stability {F G : Y → ℝ} {ε : ℝ} (h : ∀ y, |F y - G y| ≤ ε) (y : Y) :
    |recover k F y - recover k G y| ≤
      (((Fintype.card Y : ℝ) * ε) / (Fintype.card Y - k) + ε) / k := by
  have hs : |∑ j, (F j - G j)| ≤ (Fintype.card Y : ℝ) * ε :=
    (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun j _ => h j)).trans (by simp))
  have he : recover k F y - recover k G y =
      ((∑ j, (F j - G j)) / (Fintype.card Y - k) - (F y - G y)) / k := by
    rw [sum_sub_distrib]
    unfold recover
    ring
  rw [he, abs_div, abs_of_pos hk]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ (h y))) hk.le
  rw [abs_div, abs_of_pos (sub_pos.mpr hd)]
  exact div_le_div_of_nonneg_right hs (sub_pos.mpr hd).le

end CHSH.Quantum.Shared.Rectangle
