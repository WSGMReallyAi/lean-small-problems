module
public import LeanSmallProblems.BlackHoles.RotationRadialGap

/-! # The angular gain from the turning electromagnetic direction -/
@[expose] public section
noncomputable section
namespace RotationAngularGap

/-- The two principal directions have different adverse eigenvalues. -/
theorem axes (s a b A B : ℝ) :
    (B*b^2 + A*a^2) * (1-s^2) + A*b^2 + B*a^2 =
      (B - (s^2-1)*A)*a^2 + (A - (s^2-1)*B)*b^2 := by ring

theorem retain (h l q : ℝ) :
    (h-l)^2/2 ≤ (h+q)^2+(l+q)^2 := by nlinarith [sq_nonneg (h+l+2*q)]

/-- The divergence term is d/dy (S*a*b) with S' = -2y. -/
theorem angular (y S k a b da db P w r : ℝ) (hs : 0 ≤ S) :
    2*k*(-2*y*a*b+S*(da*b+a*db)) +
      S*(2*k*w-k^2)*a^2 - S*(2*k*r+2*k^2)*b^2 + 2*k*(2*y-S*P)*a*b ≤
    S*((db+w*a)^2 + (da-P*a-r*b)^2/2) := by
  linarith only [mul_nonneg hs (sq_nonneg (db+w*a-k*a)),
    mul_nonneg hs (sq_nonneg (da-P*a-r*b-2*k*b))]

/-- With t=P/R and k=t³/10, these are the retained gains divided by
t⁴ and the costs divided by t², respectively. -/
theorem gains {t S w r : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hS : 0 ≤ S) (hh : S ≤ 1) (hw : 0.88 ≤ w) (hr : r ≤ 1.21) :
    0.166*S ≤ S*(w/5-t^2/100) ∧ S*(t^2*r/5+t^4/50) ≤ 0.262 := by
  have h : t^2 ≤ 1 := by nlinarith
  have h4 : t^4 ≤ 1 := by nlinarith [sq_nonneg t]
  constructor
  · rw [mul_comm 0.166]
    exact mul_le_mul_of_nonneg_left (by linarith) hS
  · have h1 : t^2*r/5+t^4/50 ≤ 0.262 := by
      linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg t)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hS]

/-- a = t² times the parallel amplitude, b = t times the orthogonal one. -/
theorem finish {m y : ℝ} (hm : 0 ≤ m) (hu : m ≤ 3.362) (hy : y ^ 2 ≤ 1)
    (a b : ℝ) :
    0 ≤ (0.298*y^2 - 0.14 + 0.166*(1-y^2))*a^2 +
      (0.99+0.10-0.262)*b^2 + m/5*y*a*b := by
  have hh : m^2 ≤ 12 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hh (sq_nonneg (y*a))
  have h2 := mul_le_mul_of_nonneg_right hy (sq_nonneg a)
  linarith only [h1,h2,sq_nonneg (m*y*a+8*b),sq_nonneg b,sq_nonneg (y*a)]

/-- The extra denominator in the charge projection pays for the polar loss. -/
theorem polar {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (hv : u ≤ 1) :
    1.13*(1+l)/(1+0.36*u) ≤ 1.13*(1+l)-0.298*u := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem ratio {j x S : ℝ} (hj : 0 ≤ j) (hx : 0 ≤ x) (hu : x ≤ 1)
    (ht : S ≤ 1) :
    let K := 1+j
    let D := K^2-j*x*S
    1 ≤ D ∧ K^2/D ≤ 1+j*x ∧ j*x*S/D ≤ j*x := by
  dsimp
  have h : j*x*S ≤ j*x := mul_le_of_le_one_right (by positivity) ht
  have h1 : 1 ≤ (1+j)^2-j*x*S := by nlinarith
  have h2 : 0 < (1+j)^2-j*x*S := by linarith
  refine ⟨h1, (div_le_iff₀ h2).mpr ?_, (div_le_iff₀ h2).mpr ?_⟩ <;>
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ j*x by positivity)]

/-- Combine the radial and angular lower bounds after integrating the
two fluxes. A and B are the squared y and R background projections.
The coefficients ca, cb already include the angular Young losses. -/
theorem combined {t y H L A B ca cb m : ℝ}
    (ht : 0 < t) (hu : t ≤ 1) (hy : y ^ 2 ≤ 1)
    (hh : H = (1.13 + L - 0.14 * t ^ 2) * t ^ 2)
    (ha : 8 * A ≤ (1.13 + L) * t ^ 2 - 0.298 * t ^ 4 * y ^ 2)
    (hal : 0.10 * t ^ 2 ≤ A) (hb : 8 * B ≤ L * t ^ 2) (hb0 : 0 ≤ B)
    (hca : 0.166 * (1 - y ^ 2) * t ^ 4 ≤ ca) (hcb : cb ≤ 0.262 * t ^ 2)
    (hm : 0 ≤ m) (hm' : m ≤ 3.362) (a b : ℝ) :
    0 ≤ (H+B-8*A+ca)*a^2+(H+A-8*B-cb)*b^2 + t^3*m/5*y*a*b := by
  have h1 : (0.298*y^2-0.14+0.166*(1-y^2))*t^4 ≤ H+B-8*A+ca := by
    linarith only [hh, ha, hca, hb0]
  have h2 : (0.99+0.10-0.262)*t^2 ≤ H+A-8*B-cb := by
    have h3 : t^2 ≤ 1 := by nlinarith
    linarith only [hh, hal, hb, hcb, mul_le_mul_of_nonneg_right h3 (sq_nonneg t)]
  linarith only [finish hm hm' hy (t^2*a) (t*b),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg a), mul_le_mul_of_nonneg_right h2 (sq_nonneg b)]

end RotationAngularGap
