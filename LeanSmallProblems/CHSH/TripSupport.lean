module
public import LeanSmallProblems.CHSH.TripProjection

/-! # All nonnegative receiver weights and the exact boundary parametrization -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum Tight

def rad (p : ℝ) := Real.sqrt (1 - 3 * p * (1 - p))
def optimum (p : ℝ) := 2 / 3 + Real.sqrt (1 + 3 * (2 * p - 1) ^ 2) / 6
def priceSlope (p : ℝ) := 2 * (1 - rad p) / 3

theorem rad_sq (p : ℝ) : rad p ^ 2 = 1 - 3 * p * (1 - p) :=
  Real.sq_sqrt (by nlinarith [sq_nonneg (2 * p - 1)])

theorem rad_eq (p : ℝ) : Real.sqrt (1 + 3 * (2 * p - 1) ^ 2) = 2 * rad p := by
  have h : 1 + 3 * (2 * p - 1) ^ 2 = (2 * rad p) ^ 2 := by
    rw [mul_pow, rad_sq]
    ring
  rw [h, Real.sqrt_sq (by unfold rad; positivity)]

theorem slope {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ priceSlope p ∧ priceSlope p ≤ p ∧ priceSlope p ≤ 1 - p ∧
    4 * ((p - priceSlope p) * (1 - p - priceSlope p)) = priceSlope p ^ 2 := by
  have e := rad_sq p
  have h : 0 ≤ rad p := Real.sqrt_nonneg _
  have h1 : 1 / 2 ≤ rad p := by nlinarith [sq_nonneg (2 * p - 1)]
  unfold priceSlope
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [e, h, mul_nonneg hp (sub_nonneg.mpr hq)]
  · by_contra! d
    have u : 2 * rad p < 2 - 3 * p := by linarith
    nlinarith only [e, sq_nonneg p, mul_pos (sub_pos.mpr u)
      (show 0 < (2 - 3 * p) + 2 * rad p by linarith)]
  · by_contra! d
    have u : 2 * rad p < 2 - 3 * (1 - p) := by linarith
    nlinarith only [e, sq_nonneg (1 - p), mul_pos (sub_pos.mpr u)
      (show 0 < (2 - 3 * (1 - p)) + 2 * rad p by linarith)]
  · linarith only [e]

theorem supporting {p m n : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    priceSlope p * loss m n ≤ p * m + (1 - p) * n := by
  obtain ⟨_, ha, hb, he⟩ := slope hp hq
  let s := priceSlope p
  have h : s * Real.sqrt (m * n) ≤ (p - s) * m + (1 - p - s) * n := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) hm)
      (mul_nonneg (sub_nonneg.mpr hb) hn))
    rw [mul_pow, Real.sq_sqrt (by positivity), ← he]
    linarith only [sq_nonneg ((p - s) * m - (1 - p - s) * n)]
  unfold loss
  dsimp only [s] at h
  linarith only [h]

theorem win_bound {p x y : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (h : 3 / 2 ≤ loss ((3 - 3 * x) / 2) ((3 - 3 * y) / 2)) :
    (1 + p * x + (1 - p) * y) / 2 ≤ optimum p := by
  have e := le_trans (mul_le_mul_of_nonneg_left h (slope hp hq).1)
    (supporting hp hq (by linarith) (by linarith))
  rw [optimum, rad_eq]
  unfold priceSlope at e
  linarith only [e]

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {A B C : I → Op H} (f : Design I)

theorem frame_win (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (f.c * f.T i j))
    (dim : f.c ≤ 1 / 3) (w : H) (hw : ⟪w, w⟫ = 1) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    (1 + p * f.score A B w + (1 - p) * f.score A C w) / 2 ≤ optimum p := by
  have W := frame_weights f
  have h := frame_certificate f pair dim
  have hl := h.left.nonneg w
  have hr := h.right.nonneg w
  rw [errors_score W hw, frame_score] at hl hr
  exact win_bound hp hq (by linarith) (by linarith) (frame_bound f pair dim w hw)

/-- The case of Theorem IV.2 in Schleppy--Soljanin. Here both receivers
can act on an arbitrary common real space and need only commute across parties. -/
theorem pauli_win [DecidableEq I] (card : Fintype.card I = 3)
    (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (if i = j then 1 else 0))
    (w : H) (hw : ⟪w, w⟫ = 1) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    1 / 2 + (p * (∑ i, ⟪w, A i (B i w)⟫) + (1 - p) * (∑ i, ⟪w, A i (C i w)⟫)) / 6 ≤
      optimum p := by
  let g : Design I := Design.axes (by omega)
  have pa (i j : I) : Spin.Pair (A i) (A j) (B i) (C j) (g.c * g.T i j) := by
    have eq : g.c * g.T i j = if i = j then 1 else 0 := by
      simp [g, Design.axes, card, mul_ite]
    rw [eq]
    exact pair i j
  have h := frame_win g pa (by simp [g, Design.axes, card, one_div]) w hw hp hq
  simp only [Design.score, g, Design.axes, card, Nat.cast_ofNat, ← mul_sum] at h
  linarith only [h]

end CHSH.Trip
