module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Attenuation across a constant-height interval

Use x = T / 2. The functions p and q are the two positive scalar speeds,
u and w the radial readings, and k the non-extremal factor. Only p/k
is constant on a plateau. The full normalized difference varies.
-/
@[expose] public section
noncomputable section
namespace RotationFloorPlateau
open Set Real

def excess (p q k : ℝ) : ℝ := (p ^ 2 - q ^ 2) / k ^ 2

theorem shell {p q u w k : ℝ} (pk : 0 < k)
    (eq : p ^ 2 + u ^ 2 = q ^ 2 + w ^ 2 + k ^ 2) :
    (1 - excess p q k) * k ^ 2 = (u - w) * (u + w) := by
  unfold excess
  field_simp
  linarith

/-- The derivative of the squared speed difference eliminates the common
potential derivative. -/
theorem derivative {p q k : ℝ → ℝ} {x u w : ℝ}
    (pp : 0 < p x) (pq : 0 < q x) (pk : 0 < k x)
    (pu : 0 < u) (pw : 0 < w)
    (eq : p x ^ 2 + u ^ 2 = q x ^ 2 + w ^ 2 + k x ^ 2)
    (dz : HasDerivAt (fun t => p t ^ 2 - q t ^ 2) (2 * (u * p x - w * q x)) x)
    (dk : HasDerivAt k (u * k x / p x) x) :
    HasDerivAt (fun t => excess (p t) (q t) (k t))
      (2 * q x * ((1 - excess (p x) (q x) (k x)) / (u + w) -
        u * excess (p x) (q x) (k x) / (p x * (p x + q x)))) x := by
  have h := dz.div (dk.pow 2) (show k x ^ 2 ≠ 0 by positivity)
  have e : (1 - excess (p x) (q x) (k x)) / (u + w) =
      (u - w) / (k x) ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact shell pk eq
  rw [e]
  unfold excess
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- At nonnegative excess, u+w at least one suffices for the uniform bound. -/
theorem upper {p q u w H : ℝ} (pp : 0 < p) (pq : 0 < q) (pu : 0 ≤ u)
    (lo : 1 ≤ u + w) (ph : 0 ≤ H) :
    2 * q * ((1 - H) / (u + w) - u * H / (p * (p + q))) ≤ 2 * q := by
  have h : (1 - H) / (u + w) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < u + w)]
    linarith
  exact mul_le_of_le_one_right (by positivity)
    ((sub_le_self _ (by positivity)).trans h)

theorem positive {p q k : ℝ} (pp : 0 < p) (pq : 0 ≤ q) (_pk : 0 < k) :
    max (excess p q k) 0 = max (p - q) 0 * (p + q) / k ^ 2 := by
  unfold excess
  rcases le_total q p with h|h
  · rw [max_eq_left (div_nonneg (by nlinarith) (sq_nonneg k)),
        max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg k)),
        max_eq_right (sub_nonpos.mpr h)]
    simp

/-- Transport the positive input difference through the conserved ratio p/k. -/
theorem transport {p q k P K : ℝ} (pp : 0 < p) (pq : 0 ≤ q)
    (pk : 0 < k) (pP : 0 < P) (pK : 0 < K) (ratio : p * K = P * k) :
    max (p - q) 0 * P / K ^ 2 ≤ max (excess p q k) 0 * p / P := by
  rw [positive pp pq pk]
  have e : max (p - q) 0 * P / K ^ 2 =
      max (p - q) 0 * p / k ^ 2 * p / P := by
    field_simp
    nlinarith only [congrArg (fun t => max (p - q) 0 * t ^ 2) ratio]
  rw [e]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pq) (le_max_right _ _))
      (sq_nonneg _)) pp.le) pP.le

/-- The endpoint estimate uses no upper bound on the non-extremal factor.
Here δ is the squared drop in the units chosen for the interval. -/
theorem attenuation {p q k P Q K C δ : ℝ}
    (pp : 0 < p) (pq : 0 ≤ q) (pk : 0 < k)
    (pP : 0 < P) (pQ : 0 ≤ Q) (pK : 0 < K)
    (pc : 0 ≤ C) (pd : 0 ≤ δ)
    (ratio : p * K = P * k) (size : P ≤ 2 * √δ)
    (bound : P - Q ≤ max (p - q) 0 + C * √δ * K ^ 2) :
    max (excess P Q K) 0 ≤ 2 * max (excess p q k) 0 * p / P + 4 * C * δ := by
  rcases le_total Q P with h|h
  · have tr := transport pp pq pk pP pK ratio
    rw [positive pP pQ pK, max_eq_left (sub_nonneg.mpr h)]
    calc
      _ ≤ (max (p - q) 0 + C * √δ * K ^ 2) * (2 * P) / K ^ 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul bound (by linarith) (by positivity)
            ((sub_nonneg.mpr h).trans bound)) (sq_nonneg K)
      _ = 2 * (max (p - q) 0 * P / K ^ 2) + 2 * C * √δ * P := by field_simp
      _ ≤ 2 * (max (excess p q k) 0 * p / P) + 2 * C * √δ * (2 * √δ) :=
        add_le_add (mul_le_mul_of_nonneg_left tr (by norm_num))
          (mul_le_mul_of_nonneg_left size (by positivity))
      _ = _ := by
        rw [show 2 * C * √δ * (2 * √δ) = 4 * C * δ by
          linear_combination 4 * C * Real.sq_sqrt pd]
        ring
  · rw [positive pP pQ pK, max_eq_right (sub_nonpos.mpr h), zero_mul, zero_div]
    exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (le_max_right _ _)) pp.le) pP.le) (by positivity)

/-- The signs of the ordinary and squared speed derivatives when p ≥ q.
The common force f is nonpositive for a decreasing potential. -/
theorem monotoneTerms {p q u w f : ℝ} (pq : 0 < q) (qp : q ≤ p)
    (pw : 0 ≤ w) (wu : w ≤ u) (nf : f ≤ 0) :
    w + f / q ≤ u + f / p ∧ 0 ≤ 2 * (u * p - w * q) := by
  have h : f / q ≤ f / p := by
    rw [div_le_div_iff₀ pq (pq.trans_le qp)]
    exact mul_le_mul_of_nonpos_left qp nf
  constructor
  · exact add_le_add wu h
  · linarith [mul_le_mul wu qp pq.le (pw.trans wu)]

/-- A small squared difference at the right end and small q at the
left end propagate backwards. The common scale s is the square root
of the absolute drop. -/
theorem backward {p q P Q s γ : ℝ} (pp : 0 < p) (pq : 0 ≤ q)
    (ps : 0 < s) (pg : 0 ≤ γ)
    (left : q ≤ γ * s) (right : s / 2 ≤ Q) (size : s / 2 ≤ P)
    (small : max (P ^ 2 - Q ^ 2) 0 ≤ γ * s ^ 2)
    (mono : max (p - q) 0 ≤ max (P - Q) 0) :
    p ≤ 4 * γ * P ∧
    max (p ^ 2 - q ^ 2) 0 ≤ 3 * γ * max (P ^ 2 - Q ^ 2) 0 := by
  have lower : s ≤ P + Q := by linarith
  have e : max (P - Q) 0 * (P + Q) = max (P ^ 2 - Q ^ 2) 0 := by
    rw [max_mul_of_nonneg _ _ (ps.le.trans lower), zero_mul,
      show (P - Q) * (P + Q) = P ^ 2 - Q ^ 2 by ring]
  have u : max (P - Q) 0 ≤ γ * s := by
    apply le_of_mul_le_mul_right _ ps
    nlinarith only [mul_le_mul_of_nonneg_left lower (le_max_right (P - Q) 0), e, small]
  have pin : p ≤ 2 * γ * s := by linarith [(le_max_left (p - q) 0).trans (mono.trans u)]
  constructor
  · nlinarith only [pin, mul_le_mul_of_nonneg_left size pg]
  · rw [← e]
    have b := mul_le_mul mono (show p + q ≤ 3 * γ * (P + Q) by
      nlinarith only [pin, left, mul_le_mul_of_nonneg_left lower pg])
      (add_nonneg pp.le pq) (le_max_right _ _)
    rw [show p ^ 2 - q ^ 2 = (p - q) * (p + q) by ring, ← zero_mul (p + q),
      ← max_mul_of_nonneg _ _ (add_nonneg pp.le pq)]
    rw [zero_mul]
    linarith only [b]

end RotationFloorPlateau
