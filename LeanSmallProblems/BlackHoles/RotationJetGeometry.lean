module
public import LeanSmallProblems.BlackHoles.RotationFixedWave

/-! # Sheared leaves, regular inner horizons and growth along one trajectory -/
@[expose] public section
noncomputable section
namespace RotationJetGeometry

theorem shear {p r u D k h : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hk : k = (p / r ^ 2 + D / 4) / u ^ 2) (hh : h = p / (r * u)) :
    -k - h ^ 2 - 2 / u * (-p / (r ^ 2 * u)) =
    -p * (p - 1) / (r ^ 2 * u ^ 2) - D / (4 * u ^ 2) := by
  rw [hk,hh]
  field_simp
  ring

theorem leaf_difference (F c d g m M : ℝ) :
    (F + c * (1 - m) + d * g) - (F + c * (1 - m) + M * g) = (d - M) * g := by
  ring

theorem contact {F c d g m M : ℝ} (hd : d ≤ M) (hg : 0 ≤ g) :
    F + c * (1 - m) + d * g ≤ F + c * (1 - m) + M * g :=
  add_le_add_right (mul_le_mul_of_nonneg_right hd hg) _

theorem cylinder {q h B d : ℝ} (hh : 0 < h) (hq : 0 < q) (hs : q ≤ h / 2)
    (he : |q * (q - h) * d| ≤ q * B) : |d| ≤ 2 * B / h := by
  rw [abs_mul,abs_mul,abs_of_pos hq,abs_of_neg (by linarith : q - h < 0)] at he
  have ha := le_of_mul_le_mul_left (show q * (-(q - h) * |d|) ≤ q * B by linarith) hq
  rw [le_div_iff₀ hh]
  nlinarith [abs_nonneg d]

theorem error_barrier {rate L C K A : ℝ}
    (hc : C ≤ (2 * rate - L) * K) :
    L * (K * A ^ 2) + C * A ^ 2 ≤ 2 * rate * (K * A ^ 2) := by
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg A)]

theorem escape {E : Type*} [NormedAddCommGroup E] {u v : E} {a A K : ℝ}
    (ha : a * A ≤ ‖v‖) (he : ‖u - v‖ ≤ K * A ^ 2)
    (hs : K * A ≤ a / 2) (hp : 0 ≤ A) : a * A / 2 ≤ ‖u‖ := by
  linarith [norm_sub_norm_le v u, norm_sub_rev v u, mul_le_mul_of_nonneg_right hs hp]

end RotationJetGeometry
