module
public import LeanSmallProblems.CHSH.TripBlock

/-! # An exact sum of squares for the asymmetric cloning boundary -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.Block

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {X Y : Op H} {t : ℝ}

def target (X Y : Op H) (t : ℝ) (w : H) :=
  c t • w - a t • X w - b t • Y w

def link (X Y : Op H) (t : ℝ) (w : H) :=
  (t + 1)⁻¹ • (t • X w - Y w)

def residual (X : Op H) (u : H) := u - X u

/-- The four missing vectors at equality. The last one is fixed by the
other three terms of the linear bound. -/
def bill (X Y : Op H) (t : ℝ) (w h : H) :=
  energy X Y t (w + h) (w - h) (t • w) ( - w) +
  charge t (residual X (w + h)) (residual Y (w - h)) (target X Y t w)

set_option maxHeartbeats 1800000 in
-- Expand the entire polarized identity over the six input vectors at once.
theorem polar_identity (X Y : Op H) (t : ℝ) (w h : H) :
    let p := residual X (w + h)
    let q := residual Y (w - h)
    let k := target X Y t w
    8 * f t * ⟪w, k⟫ =
      bill X Y t w h +
      2 * ⟪t • X w - Y w - (t + 1) • h,
        (a t * (t + 1)) • p - (b t * (t + 1)) • q - (2 * (t - 1)) • k⟫ +
      6 * t * c t * (⟪w, X h⟫ - ⟪h, X w⟫ - ⟪w, Y h⟫ + ⟪h, Y w⟫) := by
  simp only [bill, energy, charge, target, residual, Q, D, map_add, map_sub, map_neg, map_smul,
    map_zero, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, inner_zero_left, inner_zero_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, a, b, c, f]
  ring

theorem equality (L : Law X Y) (ht : 0 < t) (w : H) :
    8 * f t * ⟪w, target X Y t w⟫ = bill X Y t w (link X Y t w) := by
  let h := link X Y t w
  have e : t • X w - Y w - (t + 1) • h = 0 :=
    sub_eq_zero.mpr (smul_inv_smul₀ (by positivity) _).symm
  have hr : ⟪w, X h⟫ - ⟪h, X w⟫ - ⟪w, Y h⟫ + ⟪h, Y w⟫ = 0 := by
    rw [← L.left, ← L.right, real_inner_comm (X w), real_inner_comm (Y w)]
    ring
  simpa only [e, hr, inner_zero_left, mul_zero, add_zero] using polar_identity X Y t w h

theorem energy_nn (h : Law X Y) (ht : 0 < t) (u v w z : H) :
    0 ≤ energy X Y t u v w z := by
  have b := h.gram w z
  have p : 0 ≤ f t := by unfold f; positivity
  have q : 0 < c t := by unfold c; positivity
  exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (energy_bound h ht u v w z)) q

theorem charge_nn (ht : 0 < t) (p q k : H) : 0 ≤ charge t p q k := by
  have hp : 0 ≤ ⟪p, p⟫ := real_inner_self_nonneg
  have hq : 0 ≤ ⟪q, q⟫ := real_inner_self_nonneg
  exact le_trans (by unfold a b c; positivity) (charge_bound ht p q k)

/-- This proof does not require compactness or matched observables. -/
theorem support (L : Law X Y) (ht : 0 < t) (w : H) :
    a t * ⟪w, X w⟫ + b t * ⟪w, Y w⟫ ≤ c t * ⟪w, w⟫ := by
  have h : 0 ≤ bill X Y t w (link X Y t w) :=
    add_nonneg (energy_nn L ht _ _ _ _) (charge_nn ht _ _ _)
  rw [← equality L ht] at h
  have e : 0 ≤ ⟪w, target X Y t w⟫ :=
    nonneg_of_mul_nonneg_right h (by unfold f; positivity)
  simp only [target, inner_sub_right, real_inner_smul_right] at e
  linarith only [e]

end CHSH.Trip.Block
