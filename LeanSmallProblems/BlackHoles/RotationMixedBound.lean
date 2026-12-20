module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Error budget and the scalar threshold for the mixed quartic -/
@[expose] public section
namespace RotationMixedBound

/-- Completing the square with a certified error in the linear residual. -/
theorem stationary_loss {a r e : ℝ} (hr : |r| ≤ e * |a|) :
    -e ^ 2 ≤ a ^ 2 + 2 * r := by
  nlinarith [neg_le_abs r, sq_nonneg (|a|-e), sq_abs a]

/-- Bounds refer to a fixed trial with scalar energy norm < 1 and
electromagnetic energy norm < 2. -/
theorem trial_error {value trial raw em src loss : ℝ}
    (hid : value = trial + raw + 2 * em + 2 * (518381 / 100000) * src - loss)
    (ht : |trial| ≤ 3 / 10 ^ 7) (hr : |raw| ≤ 2 / 10 ^ 5)
    (hm : |em| ≤ 2 / 10 ^ 6) (hs : |src| ≤ 3 / 10 ^ 8)
    (hl : 0 ≤ loss) (hu : loss ≤ (6 / 10 ^ 5) ^ 2) :
    |value| < 25 / 10 ^ 6 := by
  rw [abs_lt]
  rw [abs_le] at ht hr hm hs
  constructor <;> linarith

theorem dual_error {a b r : ℝ} (ha : a ≤ 2) (hb : b ≤ 35)
    (hr : r ≤ (2 / 10 ^ 7) * (a + 2 * b) + b / 10 ^ 6 + 6 * (3 / 10 ^ 8) * a) :
    r < 6 / 10 ^ 5 := by linarith

/-- The critical eigenline alone gives enough slope. -/
theorem slope {t s c E : ℝ} (ht : 51836 / 10000 ≤ t) (hts : t < s)
    (hs : s < 627 / 100) (hc : 124 / 1000 < |c|) (he : 0 < E) (hE : E < 55 / 100) :
    15 / 100 < 2 * t * (3 * c / (2 * s)) ^ 2 / (E * (1 - t ^ 2 / s ^ 2) ^ 2) := by
  have t0 : 0 < t := by linarith
  have s0 : 0 < s := by linarith
  have hp : 0 < 1 - t ^ 2 / s ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have hq : 1 - t ^ 2 / s ^ 2 < 32 / 100 := by
    rw [sub_lt_comm, lt_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t - 51836 / 10000),
      mul_pos (sub_pos.mpr hs) (show 0 < 627 / 100 + s by linarith)]
  have hsq : (29 / 1000 : ℝ) ^ 2 < (3 * c / (2 * s)) ^ 2 := by
    rw [← sq_abs (3 * c / (2 * s)), abs_div, abs_of_pos (show 0 < 2 * s by positivity),
      abs_mul, abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    have hb : 29 / 1000 < 3 * |c| / (2 * s) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    nlinarith
  rw [lt_div_iff₀ (by positivity)]
  have hu : (1 - t ^ 2 / s ^ 2) ^ 2 < (32 / 100 : ℝ) ^ 2 := by nlinarith
  have hh := mul_lt_mul hE hu.le (by positivity) (by norm_num)
  have hl := mul_le_mul ht hsq.le (by positivity) t0.le
  linarith only [hh, hl]

theorem bracket {lo mid hi : ℝ} (h : |mid| < 25 / 10 ^ 6)
    (hl : 15 / 100 * (518381 / 100000 - 51836 / 10000) ≤ lo - mid)
    (hu : 15 / 100 * (51840 / 10000 - 518381 / 100000) ≤ mid - hi) :
    0 < lo ∧ hi < 0 := by
  rw [abs_lt] at h
  constructor <;> linarith

/-- Variance not seen by the subcritical blocks is harmless. -/
theorem safe {k m eta v cost : ℝ} (hk : 0 < k) (hm : 0 < m)
    (h : cost ≤ eta * v) : 0 < k * m ^ 2 + eta * v - cost := by
  linarith [show 0 < k * m ^ 2 by positivity]

theorem sharp {k b : ℝ} (hk : 0 < k) (hb : b < 0) :
    ∃ v : ℝ, 0 < v ∧ k + b * v = 0 ∧ k + b * (2 * v) < 0 := by
  refine ⟨k / (-b), div_pos hk (neg_pos.mpr hb), ?_⟩
  have hz : k + b * (k / (-b)) = 0 := by
    have hn := hb.ne
    field_simp
    ring
  exact ⟨hz, by linarith⟩

/-- The missing third moment cuts the elementary fourth-moment bound in half.
Choose the common sign of all x so a maximizer of |x| is positive. -/
theorem kurtosis {ι : Type*} [Fintype ι] (p x : ι → ℝ) (i : ι)
    (hp : ∀ j, 0 ≤ p j) (hi : 0 < x i) (hm : ∀ j, |x j| ≤ x i)
    (h₂ : ∑ j, p j * x j ^ 2 = 1) (h₃ : ∑ j, p j * x j ^ 3 = 0) :
    2 * p i * (∑ j, p j * x j ^ 4) ≤ 1 := by
  have hn (j : ι) : 0 ≤ x i * (p j * x j ^ 2) + p j * x j ^ 3 := by
    have h := mul_nonneg (mul_nonneg (hp j) (sq_nonneg (x j)))
      (show 0 ≤ x i + x j by linarith [(abs_le.mp (hm j)).1])
    linarith
  have hs := Finset.single_le_sum (f := fun j => x i * (p j * x j ^ 2) + p j * x j ^ 3)
    (fun j _ => hn j) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₂, h₃] at hs
  have hb : 2 * p i * x i ^ 2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ hi
    linarith
  have hv : (∑ j, p j * x j ^ 4) ≤ x i ^ 2 := by
    calc
      _ ≤ ∑ j, x i ^ 2 * (p j * x j ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have h : x j ^ 2 ≤ x i ^ 2 := by nlinarith [hm j, abs_nonneg (x j), sq_abs (x j)]
        linarith [mul_le_mul_of_nonneg_right h (mul_nonneg (hp j) (sq_nonneg (x j)))]
      _ = _ := by rw [← Finset.mul_sum, h₂, mul_one]
  exact (mul_le_mul_of_nonneg_left hv (by have := hp i; positivity)).trans hb

theorem extended {eta mid val : ℝ} (he : eta ≤ 481 / 1000)
    (hm : |mid| < 25 / 10 ^ 6)
    (hv : eta - val ≤ 1831 / 1000 * (eta - mid)) : -(2 / 5) < val := by
  linarith [(abs_lt.mp hm).1]

end RotationMixedBound
