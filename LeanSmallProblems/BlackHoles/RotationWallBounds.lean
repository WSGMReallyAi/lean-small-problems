module
public import LeanSmallProblems.BlackHoles.RotationDecision

/-! # Scalar bounds for the two-constraint family -/
@[expose] public section
namespace RotationWallBounds

/-- If three nearly equal absolute values almost sum to zero with signs, all are small. -/
theorem odd_three {x y z u v w R D : ℝ}
    (h : R ≤ |u + v + w|) (hs : |x + y + z| ≤ D)
    (hx : |u - x| ≤ D) (hy : |v - y| ≤ D) (hz : |w - z| ≤ D) : R ≤ 4 * D := by
  rw [abs_le] at hs hx hy hz
  rcases le_total 0 (u + v + w) with he | he
  · rw [abs_of_nonneg he] at h; linarith
  rw [abs_of_nonpos he] at h; linarith

theorem spread {r s d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 < d)
    (he : |r ^ 2 - s ^ 2| < d ^ 2) : |r - s| < d := by
  rw [abs_lt] at he ⊢
  constructor
  · by_contra! h
    nlinarith [mul_nonneg hr (show 0 ≤ s - r by linarith)]
  by_contra! h
  nlinarith [mul_nonneg hs (show 0 ≤ r - s by linarith)]

theorem gap {a u w : ℝ} (hu : -(a / 2) ≤ u) (hw : 2 * a ≤ w) :
    9 / 2 - u - w + a ≤ 9 / 2 + u := by linarith

theorem gapEqual {a u w : ℝ} (hu : -a ≤ u) (hw : 2 * a ≤ w) :
    9 / 2 - u - 2 * w + 2 * a ≤ 9 / 2 + u := by linarith

theorem inertia {a b c : ℝ} (h : a * b < 0) : a * b - c ^ 2 < 0 := by
  linarith [sq_nonneg c]

theorem derivative {c d e t x y : ℝ} (hc : 999 / 1000 ≤ c)
    (hd : e ≤ d) (he : 0 ≤ e) (hx : 0 ≤ x) (hy : y ≤ x)
    (ht : |t| ≤ 1 / 1000) :
    99 / 100 < c + d * x - e * y + t := by
  nlinarith [mul_le_mul_of_nonneg_left hy he, (abs_le.mp ht).1]

theorem interval {a d u k : ℝ} (ha : 0 < a) (hd : d ≤ a / 1000)
    (hk : |k + 2 * u| ≤ 40 * d) :
    (u ≤ -(a / 2) → 0 < k) ∧ (a / 2 ≤ u → k < 0) := by
  rw [abs_le] at hk
  constructor <;> intro h <;> linarith

theorem split {d r x lo hi : ℝ} (hr : 0 < r) (hd : r ≤ 1 / 50)
    (he : d = r ^ 2) (ha : |x| ≤ 14 * d ^ 2)
    (hl : lo ≤ -r ^ 3) (hh : r ^ 3 ≤ hi) :
    r ^ 3 < x + hi - lo := by
  have hm : 14 * d ^ 2 < r ^ 3 := by
    rw [he]
    nlinarith only [mul_lt_mul_of_pos_right (show 14 * r < 1 by linarith) (pow_pos hr 3)]
  linarith [(abs_le.mp ha).1]

/-- Solving the affine equation first preserves strict increase of the remaining one. -/
theorem substitute {x y u v : ℝ} {F K : ℝ → ℝ → ℝ} (hxy : x < y)
    (hu : K x u = 0) (hv : K y v = 0)
    (hk : 19 / 10 * |v - u| ≤ |K y v - K y u|)
    (hp : |K y u - K x u| ≤ 1 / 1000 * (y - x))
    (hf : 99 / 100 * (y - x) ≤ F y u - F x u)
    (ht : |F y v - F y u| ≤ 41 / 1000 * |v - u|) :
    F x u < F y v := by
  rw [hv, zero_sub, abs_neg] at hk
  rw [hu, sub_zero] at hp
  linarith [(abs_le.mp ht).1]

end RotationWallBounds
