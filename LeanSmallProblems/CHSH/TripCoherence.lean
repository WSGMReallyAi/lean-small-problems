module
public import LeanSmallProblems.CHSH.TripBalance

/-! # Controlling the mixed Gram kernel with two local residuals -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

namespace Game

theorem balance_bound (L : Law μ n) {t : ℝ} (ht : 0 < t) (ξ : H) {w : H}
    (hw : ⟪w, w⟫ = 1) (i j : I) :
    |G.balance t w i j| ≤ ‖G.both w i‖ + (2 * t + 1)*‖G.both w j‖ +
      3 * G.rGap t w ξ i + 3 * G.rGap t w ξ j := by
  have h := G.pair i j
  have hb := norm_actor h.hb hw
  have hc := norm_actor h.hc hw
  have ha := norm_actor h.ha hw
  have hd := G.vecGap_bound t w ξ i
  obtain ⟨e1, e2⟩ := abs_le.mp (unit_dot hc (G.left_res L t w ξ i))
  obtain ⟨e3, e4⟩ := abs_le.mp (unit_dot hb (G.right_res L ht w ξ j))
  obtain ⟨e5, e6⟩ := abs_le.mp (unit_dot ha (G.left_res L t w ξ j))
  obtain ⟨e7, e8⟩ := abs_le.mp (unit_dot ha (G.right_res L ht w ξ j))
  obtain ⟨e9, e10⟩ := abs_le.mp (unit_dot (norm_actor (G.pair j j).hb hw) hd)
  obtain ⟨e11, e12⟩ := abs_le.mp (unit_dot hc hd)
  rw [G.mixed_identity t ξ hw, real_inner_comm (G.C j w) (G.dB t w ξ i),
    real_inner_comm (G.B j w) (G.vecGap t w ξ i),
    real_inner_comm (G.C j w) (G.vecGap t w ξ i)]
  unfold dB dC
  rw [abs_le]
  constructor <;> linarith only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

def kernel (w : H) (i j : I) := (G.mix w i j + G.mix w j i) / 2

theorem near_diag (L : Law μ n) {t : ℝ} (ht : 0 < t) (ξ : H) {w : H}
    (hw : ⟪w, w⟫ = 1) (i j : I) :
    |G.kernel w i j - ⟪n i, n j⟫ * ((G.mix w i i + G.mix w j j) / 2)| ≤
      ‖G.both w i‖+‖G.both w j‖ +
      3 / (2 * (t + 1)) * (G.rGap t w ξ i + G.rGap t w ξ j) := by
  obtain ⟨h1, h2⟩ := abs_le.mp (G.balance_bound L ht ξ hw i j)
  obtain ⟨h3, h4⟩ := abs_le.mp (G.balance_bound L ht ξ hw j i)
  have hi := G.local_forced L hw i j
  have hj := G.local_forced L hw j i
  unfold balance at h1 h2 h3 h4
  rw [real_inner_comm (n i) (n j)] at h3 h4 hj
  have pos : 0 < t + 1 := by positivity
  have up {x y : ℝ} (h : |x| ≤ y) : |(t + 1) * x| ≤ (t + 1) * y := by
    rw [abs_mul, abs_of_pos pos]
    exact mul_le_mul_of_nonneg_left h pos.le
  obtain ⟨u1, u2⟩ := abs_le.mp (up hi)
  obtain ⟨v1, v2⟩ := abs_le.mp (up hj)
  unfold kernel
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [h1, h2, h3, h4, u1, u2, v1, v2]

def rho (t : ℝ) (ξ : H) := (t ^ 2 + 1 - ⟪ξ, ξ⟫) / (2 * t)

theorem near (L : Law μ n) {t : ℝ} (ht : 0 < t) {w ξ : H}
    (hw : ⟪w, w⟫ = 1) (hξ : ‖ξ‖ ≤ t + 1) (i j : I) :
    |G.kernel w i j - rho t ξ * ⟪n i, n j⟫| ≤
      ‖G.both w i‖+‖G.both w j‖ +
      (t + 1) / t * (G.rGap t w ξ i + G.rGap t w ξ j) := by
  have hj (k : I) :
      |⟪n i, n j⟫ * (G.mix w k k - rho t ξ)| ≤ (t + 1) / t * G.rGap t w ξ k := by
    have h : |⟪n i, n j⟫| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs, sq, one_pow]
      simpa only [L.unit, mul_one] using real_inner_mul_inner_self_le (n i) (n j)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (G.diag L ht hw hξ k)
  obtain ⟨hi1, hi2⟩ := abs_le.mp (hj i)
  obtain ⟨hj1, hj2⟩ := abs_le.mp (hj j)
  obtain ⟨h1, h2⟩ := abs_le.mp (G.near_diag L ht ξ hw i j)
  have scale : 3 / (2 * (t + 1)) ≤ (t + 1) / t / 2 := by
    field_simp
    nlinarith [sq_nonneg (t - 1)]
  have h := mul_le_mul_of_nonneg_right scale
    (add_nonneg (G.rGap_pos t w ξ i) (G.rGap_pos t w ξ j))
  rw [abs_le]
  constructor <;> linarith only [hi1, hi2, hj1, hj2, h1, h2, h]

end Game

end CHSH.Trip.W
