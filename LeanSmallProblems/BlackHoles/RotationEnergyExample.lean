module
public import LeanSmallProblems.BlackHoles.RotationEnergyFrame
public import LeanSmallProblems.BlackHoles.RotationEnergyOrders
public import LeanSmallProblems.BlackHoles.RotationPotential

/-! # A conditional pointwise truncation estimate for an independent charge step
The coefficient of order n+1 in the Jacobi input includes the factor R^(n+1).
The output u consists of unscaled coefficients, e.g. of the scalar field.
The geometric and source hypotheses are discussed in notes/rotation-energy.md. -/
@[expose] public section
noncomputable section
namespace RotationEnergyExample
open RotationPotential RotationBarrier RotationEnergyOrders RotationEnergyRadius

def R : ℝ := 1 / 1587520

theorem constants : R = radius (1 / 2) 1 4 ∧
    (1 / 10000000 / R) ^ 9 * cap 4 < 2 / 100000000000 := by
  norm_num [R, radius, cap]

variable {m e f : ℕ → Fn} {c : ℕ → ℝ}

structure Input (m e f : ℕ → Fn) (c : ℕ → ℝ) where
  pos : ∀ n, 0 ≤ c n
  eqs : ∀ n, Jacobi (m n) (e n) (f n)
  forces : ∀ n, Cover (f n) (c n)
  orders : Orders c (1 / 2) 1 4 R

theorem controls (h : Input m e f c) :
    (Summable c ∧ ∑' n, c n ≤ 1 / 3280) ∧
    ∀ n, (∀ z ∈ box, Real.sqrt (m n z) ≤ c n * z.1) ∧ Cover (e n) (c n ^ 2) := by
  have hh := convergence (by norm_num) (by norm_num) (by norm_num)
    constants.1.le h.pos h.orders
  exact ⟨by norm_num [cap] at hh; exact hh, fun n => response (h.eqs n) (h.pos n) (h.forces n)⟩

theorem eighth (h : Input m e f c) {z : Point} (hz : z ∈ box)
    {u : ℕ → ℝ} (hu : ∀ n, R ^ (n + 1) * |u n| ≤ Real.sqrt (m n z))
    {t : ℝ} (ht : |t| ≤ 1 / 10000000) :
    Summable (fun n => |t ^ (n + 1) * u n|) ∧
    |(∑' n, t ^ (n + 1) * u n) - ∑ n ∈ Finset.range 8, t ^ (n + 1) * u n| ≤
      2 / 100000000000 * z.1 := by
  have hr : 0 < R := by norm_num [R]
  have hx : 0 ≤ z.1 := hz.1.1
  have hp (n : ℕ) : R ^ (n + 1) * ‖u n‖ ≤ z.1 * c n := by
    rw [Real.norm_eq_abs, mul_comm z.1]
    exact (hu n).trans (((controls h).2 n).1 z hz)
  obtain ⟨hs, he⟩ := series (by norm_num) (by norm_num) (by norm_num) constants.1.le
    h.pos (recursion h.pos (by norm_num) h.orders) hr (ht.trans (by norm_num [R])) hx hp
  refine ⟨by simpa only [smul_eq_mul, Real.norm_eq_abs] using hs, ?_⟩
  have ha := he 8
  simp only [smul_eq_mul, Real.norm_eq_abs] at ha
  refine ha.trans ?_
  have hb := pow_le_pow_left₀ (show 0 ≤ |t| / R by positivity)
    (div_le_div_of_nonneg_right ht hr.le) 9
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hb (show 0 ≤ cap 4 by norm_num [cap])).trans constants.2.le) hx

end RotationEnergyExample
