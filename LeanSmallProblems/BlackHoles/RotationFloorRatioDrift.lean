module
public import LeanSmallProblems.BlackHoles.RotationFloorPressureLimit

/-! # Drift between a local ratio of drops and its limiting value
Here u is the hyperbolic tangent of the magnitude of the logarithmic coupling.
The drift yields a strictly positive penalty per level away from the tuned charge.
-/
@[expose] public section
noncomputable section
namespace RotationFloorRatioDrift
open Real

def L (s b u : ℝ) := (s - u) / (b - u)
def H (s b u : ℝ) := (1 - b * u) / (1 - s * u)
def R (s b u : ℝ) := L s b u * H s b u

variable {s b u v : ℝ}

theorem gain (hu : u < b) (hs : s * u < 1) :
    R s b u - 1 = (s - b) * (1 - u ^ 2) / ((b - u) * (1 - s * u)) := by
  unfold R L H
  have a := sub_pos.mpr hu
  have c := sub_pos.mpr hs
  field_simp
  ring

theorem leftDiff (hu : u < b) (hv : v < b) :
    L s b v - L s b u = (s - b) * (v - u) / ((b - v) * (b - u)) := by
  have a := sub_pos.mpr hu
  have c := sub_pos.mpr hv
  unfold L
  field_simp
  ring

theorem rightDiff (hu : s * u < 1) (hv : s * v < 1) :
    H s b v - H s b u = (s - b) * (v - u) / ((1 - s * v) * (1 - s * u)) := by
  have a := sub_pos.mpr hu
  have c := sub_pos.mpr hv
  unfold H
  rw [div_sub_div _ _ c.ne' a.ne']
  congr 1
  ring

theorem drift (hu : 0 ≤ u) (uv : u ≤ v) (vb : v < b)
    (bs : b ≤ s) (s1 : s ≤ 1) :
    (s - b) * (v - u) ≤ R s b v - R s b u := by
  have ub := uv.trans_lt vb
  have b1 := bs.trans s1
  have su : s * u < 1 := by nlinarith
  have sv : s * v < 1 := by nlinarith
  have p := mul_nonneg (sub_nonneg.mpr bs) (sub_nonneg.mpr uv)
  have lp : 0 ≤ L s b u := div_nonneg (by linarith) (by linarith)
  have ht : 1 ≤ H s b v := by
    unfold H
    rw [le_div_iff₀ (sub_pos.mpr sv)]
    nlinarith
  have j : H s b u ≤ H s b v := by
    apply sub_nonneg.mp
    rw [rightDiff su sv]
    exact div_nonneg p (mul_nonneg (by linarith) (by linarith))
  have k : (s - b) * (v - u) ≤ L s b v - L s b u := by
    rw [leftDiff ub vb, le_div_iff₀ (mul_pos (sub_pos.mpr vb) (sub_pos.mpr ub))]
    have d : (b - v) * (b - u) ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ b - v) (by linarith : 0 ≤ 1 - (b - u))]
    exact mul_le_of_le_one_right p d
  unfold R
  linarith only [mul_le_mul_of_nonneg_right ht (p.trans k),
    mul_le_mul_of_nonneg_left j lp, k]

theorem slower {x y : ℝ} (px : 0 < x) (xy : x ≤ y) (uy : y ≤ 4) :
    (y - x) / 16 ≤ 1 / √x - 1 / √y := by
  have sx := sqrt_pos.mpr px
  have sy := sqrt_pos.mpr (px.trans_le xy)
  have sy2 : √y ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have ord := sqrt_le_sqrt xy
  have prod : √x * √y ≤ 4 := by nlinarith
  have gap : y - x ≤ 4 * (√y - √x) := by
    nlinarith [sq_sqrt px.le, sq_sqrt (px.le.trans xy)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left prod (sub_nonneg.mpr xy), gap]

end RotationFloorRatioDrift
