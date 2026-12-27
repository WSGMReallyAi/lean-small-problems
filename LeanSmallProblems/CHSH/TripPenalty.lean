module
public import LeanSmallProblems.CHSH.TripAverage

/-! # A strict penalty for both the frame variance and the matched overlap -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

def fee (t h : ℝ) := 9 / 2 * rate t * h

theorem accounting {t m n s c z h r f d : ℝ} (ht : 0 < t)
    (he : r ≤ f / 12 + 2 / (3 * t) * d + 6 * rate t * h)
    (hf : 3 * f ≤ 16 * z)
    (hc : c - m - n + 3 / 2 - z = 3 / 4 * r)
    (hd : 3 * (t ^ 2 * m + n - 2 * t * z) - s = 9 / 4 * d) :
    a t * b t * s + (t * b t + a t) ^ 2 * c + 9 / 4 * t ^ 2 * d + 6 * t ^ 3 * z ≤
      bound t (fee t h) m n := by
  have hu : 3 / 4 * (t * b t + a t) ^ 2 * r ≤
      (t * b t + a t) ^ 2 * (z / 3 + fee t h) + (9 / 4 * a t * b t - 9 / 4 * t ^ 2) * d := by
    have hf' : r ≤ 4 / 9 * z + 2 / (3 * t) * d + 6 * rate t * h := by linarith only [hf, he]
    refine le_trans (mul_le_mul_of_nonneg_left hf'
      (by positivity : 0 ≤ 3 / 4 * (t * b t + a t) ^ 2))
      (le_of_eq ?_)
    unfold fee a b
    field_simp
    ring
  have e1 := congrArg (fun x => (t * b t + a t) ^ 2 * x) hc
  have e2 := congrArg (fun x => a t * b t * x) hd
  unfold bound
  unfold a b at hu e1 e2 ⊢
  linarith only [hu, e1, e2]

namespace Game

theorem joint_nn (L : Law μ n) {w : H} (hw : ⟪w, w⟫ = 1) :
    0 ≤ G.z μ w := by
  have h : 0 ≤ G.jointSq μ w := E_nn L fun _ => sq_nonneg _
  linarith only [h, G.joint_bound L hw]

theorem gap_nn (L : Law μ n) (t : ℝ) (w ξ : H) :
    0 ≤ G.gapSq μ t w ξ := E_nn L fun _ => sq_nonneg _

theorem penalty (L : Law μ n) {t : ℝ} (ht : 0 < t) {w : H} (hw : ⟪w, w⟫ = 1) :
    ⟪add (G.M μ) (G.N μ) (a t) (b t) w,
      add (G.M μ) (G.N μ) (t ^ 2 * b t) (a t) w⟫ +
       9 / 4 * t ^ 2 * G.gapSq μ t w (G.average μ t w) + 6 * t ^ 3 * G.z μ w ≤
      bound t (fee t (hSq μ n)) ⟪w, G.M μ w⟫ ⟪w, G.N μ w⟫ := by
  have e := accounting ht (G.energy L ht hw (G.average_norm L ht hw)) (G.joint_bound L hw)
    (G.pair_account L hw) (G.gap_account L t hw)
  simp only [add_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (G.M μ w) (G.N μ w)] at e ⊢
  linarith only [e]

theorem mixed (L : Law μ n) {t : ℝ} (ht : 0 < t) {w : H} (hw : ⟪w, w⟫ = 1) :
    ⟪add (G.M μ) (G.N μ) (a t) (b t) w,
      add (G.M μ) (G.N μ) (t ^ 2 * b t) (a t) w⟫ ≤
      bound t (fee t (hSq μ n)) ⟪w, G.M μ w⟫ ⟪w, G.N μ w⟫ := by
  have z := G.joint_nn L hw
  have d := G.gap_nn L t w (G.average μ t w)
  exact le_trans (le_add_of_nonneg_right (by positivity))
    (le_trans (le_add_of_nonneg_right (by positivity)) (G.penalty L ht hw))

end Game

end CHSH.Trip.W
