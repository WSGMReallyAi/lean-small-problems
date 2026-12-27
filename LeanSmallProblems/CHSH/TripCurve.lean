module
public import LeanSmallProblems.CHSH.TripTangent

/-! # A stability bound for two coupled sums of errors -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum Set

def loss (m n : ℝ) := m + n + Real.sqrt (m * n)

def floorAt (δ : ℝ) := (21 - Real.sqrt (225 + 144 * δ)) / 4

/-- The tangent coefficients are scaled to avoid division. -/
def a (t : ℝ) := t * (2 + t)
def b (t : ℝ) := 2 * t + 1
def bound (t δ m n : ℝ) :=
  3 * a t * b t * (t ^ 2 * m + n) +
    (t * b t + a t) ^ 2 * (m + n - 3 / 2 + δ)

theorem floor_le {δ : ℝ} (hd : 0 ≤ δ) : floorAt δ ≤ 3 / 2 := by
  have hs : 15 ≤ Real.sqrt (225 + 144 * δ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  unfold floorAt
  linarith

theorem floor_linear {δ : ℝ} (hd : 0 ≤ δ) : 3 / 2 - 6 * δ / 5 ≤ floorAt δ := by
  have hs : Real.sqrt (225 + 144 * δ) ≤ 15 + 24 * δ / 5 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg δ]⟩
  unfold floorAt
  linarith

theorem floor_end {δ : ℝ} (hd : 0 ≤ δ) : floorAt δ ≤ max (3 / 2 - δ) 0 := by
  by_cases h : δ ≤ 3 / 2
  · have hs : 15 + 4 * δ ≤ Real.sqrt (225 + 144 * δ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith
    apply le_trans _ (le_max_left _ _)
    unfold floorAt
    linarith
  · have hs : 21 ≤ Real.sqrt (225 + 144 * δ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    apply le_trans _ (le_max_right _ _)
    unfold floorAt
    linarith

theorem scaled_loss {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) :
    loss m (t ^ 2 * m) = (1 + t + t ^ 2) * m := by
  have h : m * (t ^ 2 * m) = (t * m) ^ 2 := by ring
  rw [loss, h, Real.sqrt_sq (by positivity)]
  ring

theorem price {m n t : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (2 * t) * loss m n ≤ a t * m + b t * n := by
  have h := sq_nonneg (t * Real.sqrt m - Real.sqrt n)
  unfold a b loss
  rw [Real.sqrt_mul hm]
  nlinarith only [h, Real.sq_sqrt hn,
    congrArg (fun x => t ^ 2 * x) (Real.sq_sqrt hm)]

theorem price_eq {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) :
    (2 * t) * loss m (t ^ 2 * m) = a t * m + b t * (t ^ 2 * m) := by
  rw [scaled_loss hm ht, a, b]
  ring

/-- The polynomial on a supporting line factors into the desired defect
and a second factor uniformly bounded away from zero. -/
theorem contact {δ m t : ℝ} (hd : 0 ≤ δ) (hm : 0 ≤ m) (ht : 0 < t)
    (h : (a t * m + b t * (t ^ 2 * m)) * (t ^ 2 * b t * m + a t * (t ^ 2 * m)) ≤
      bound t δ m (t ^ 2 * m)) :
    floorAt δ ≤ loss m (t ^ 2 * m) := by
  rw [scaled_loss hm ht]
  let L := (1 + t + t ^ 2) * m
  change floorAt δ ≤ L
  rcases le_total (3 / 2 : ℝ) L with hL|hL
  · exact le_trans (floor_le hd) hL
  have fac : (3 - 2 * L) * (9 * (t + 1) ^ 2 - 2 * m * t * (t ^ 2 + 4 * t + 1)) ≤
      18 * (t + 1) ^ 2 * δ := by
    apply le_of_mul_le_mul_left _ (show 0 < t ^ 2 by positivity)
    dsimp only [L]
    unfold bound a b at h
    linarith only [h]
  have aux : 2 * m * t * (t ^ 2 + 4 * t + 1) ≤ L * (t + 1) ^ 2 := by
    have z := mul_nonneg hm (mul_nonneg (sq_nonneg (t - 1))
      (show 0 ≤ t ^ 2 + 3 * t + 1 by positivity))
    dsimp only [L]
    linarith only [z]
  have fin : (3 - 2 * L) * (9 - L) ≤ 18 * δ := by
    apply le_of_mul_le_mul_left _ (show 0 < (t + 1) ^ 2 by positivity)
    linarith only [fac, mul_le_mul_of_nonneg_left aux (show 0 ≤ 3 - 2 * L by linarith)]
  have hs : 21 - 4 * L ≤ Real.sqrt (225 + 144 * δ) := by
    rw [Real.le_sqrt (by linarith) (by positivity)]
    linarith only [fin]
  unfold floorAt
  linarith

end CHSH.Trip
