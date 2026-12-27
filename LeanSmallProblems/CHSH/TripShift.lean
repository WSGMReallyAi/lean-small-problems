module
public import LeanSmallProblems.CHSH.TripPenalty

/-! # One shift of both errors replaces optimization over the prior -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

def surplus (t δ x y : ℝ) := (a t * x + b t * y) * (t ^ 2 * b t * x + a t * y) - bound t δ x y

def slopeCost (t x : ℝ) :=
  3 * a t * b t * (t ^ 2 + 1) + 2 * (t * b t + a t) ^ 2 -
    x * ((a t + b t) * (t ^ 2 * b t + a t * t ^ 2) + (t ^ 2 * b t + a t) * (a t + b t * t ^ 2))

theorem slopeCost_bound {t x : ℝ} (ht : 0 < t) (hl : (1 + t + t ^ 2) * x ≤ 3 / 2) :
    (t * b t + a t) ^ 2 * (rate t / 2) ≤ slopeCost t x := by
  have e : (t * b t + a t) ^ 2 * (rate t / 2) = 9 / 2 * t * (t + 1) ^ 4 := by
    unfold rate a b
    field_simp
    ring
  rw [e]
  have aux : 0 ≤ 3 * t * (t ^ 2 + 4 * t + 1) * (t ^ 4 + 2 * t ^ 3 + 2 * t + 1) := by positivity
  have h := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 2 * t ^ 2 * (5 * t ^ 4 + 16 * t ^ 3 + 30 * t ^ 2 + 16 * t + 5) by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (1 + t + t ^ 2))
  unfold slopeCost a b
  linarith only [h, aux]

theorem shift_account (t h e x : ℝ) :
    surplus t (fee t h) (x - e) (t ^ 2 * x - e) =
    surplus t 0 x (t ^ 2 * x) + slopeCost t x * e -
      (t * b t + a t) ^ 2 * (rate t / 2) * (9 * h) +
      (a t + b t) * (t ^ 2 * b t + a t) * e ^ 2 := by
  unfold surplus bound fee slopeCost
  ring

theorem shifted_contact {t h e x : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (he : 0 ≤ e) (hh : 9 * h ≤ e)
    (hu : surplus t (fee t h) (x - e) (t ^ 2 * x - e) ≤ 0) :
    3 / 2 ≤ loss x (t ^ 2 * x) := by
  by_contra! hd
  have hL := hd.le
  rw [scaled_loss hx ht] at hL
  have ha : 0 < a t := by unfold a; positivity
  have hb : 0 < b t := by unfold b; positivity
  have hr : 0 < rate t := by unfold rate; positivity
  have h1 := mul_le_mul_of_nonneg_right (slopeCost_bound ht hL) he
  have h2 := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (t * b t + a t) ^ 2 * (rate t / 2))
  have h3 : 0 ≤ (a t + b t) * (t ^ 2 * b t + a t) * e ^ 2 := by positivity
  rw [shift_account] at hu
  have h4 : surplus t 0 x (t ^ 2 * x) ≤ 0 := by linarith only [hu, h1, h2, h3]
  exact hd.not_ge (floor_zero ▸ contact (δ := 0) le_rfl hx ht (sub_nonpos.mp h4))

end CHSH.Trip.W
