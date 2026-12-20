module
public import LeanSmallProblems.BlackHoles.RotationScalar
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Radial projection and an angular energy certificate for finite spin -/
@[expose] public section
noncomputable section
namespace RotationMassBounds
open scoped RealInnerProductSpace
open RotationScalar

def shape (r u : ℝ) := (r ^ 2 - u) / (r ^ 2 + u) ^ 2

variable {r u a y : ℝ}

theorem angular (a y : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s => s * shape r (a ^ 2 * s ^ 2))
      (polynomial a r y / sigma a r y ^ 3) y := by
  have h := ((hasDerivAt_id' y).pow 2).const_mul (a ^ 2)
  have hn : r ^ 2 + a ^ 2 * y ^ 2 ≠ 0 := (sigma_pos a y hr).ne'
  have he := (hasDerivAt_id' y).mul ((h.const_sub (r ^ 2)).div
    ((h.const_add (r ^ 2)).pow 2) (pow_ne_zero 2 hn))
  convert he using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.div_apply, sigma, polynomial]
  field_simp
  ring

theorem radial (a P : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t => P / (P ^ 2 + a ^ 2) - t / (t ^ 2 + a ^ 2))
      (shape r (a ^ 2)) r := by
  have h := (hasDerivAt_id' r).div (((hasDerivAt_id' r).pow 2).add_const (a ^ 2))
    (by dsimp; positivity)
  convert h.const_sub (P / (P ^ 2 + a ^ 2)) using 1
  simp only [Pi.pow_apply, shape]
  ring

theorem shape_diff (hr : 0 < r) (hu : 0 ≤ u) :
    HasDerivAt (shape r) ((u - 3 * r ^ 2) / (r ^ 2 + u) ^ 3) u := by
  have hn : r ^ 2 + u ≠ 0 := by positivity
  have h := ((hasDerivAt_id' u).const_sub (r ^ 2)).div
    (((hasDerivAt_id' u).const_add (r ^ 2)).pow 2) (pow_ne_zero 2 hn)
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem slope (hr : 0 < r) (hu : 0 ≤ u) :
    ‖(u - 3 * r ^ 2) / (r ^ 2 + u) ^ 3‖ ≤ 3 / r ^ 4 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (r ^ 2 + u) ^ 3)]
  have ha : |u - 3 * r ^ 2| ≤ 3 * (r ^ 2 + u) := abs_le.mpr (by constructor <;> nlinarith)
  calc
    _ ≤ 3 * (r ^ 2 + u) / (r ^ 2 + u) ^ 3 := by gcongr
    _ = 3 / (r ^ 2 + u) ^ 2 := by field_simp
    _ ≤ 3 / (r ^ 2) ^ 2 := by gcongr; linarith
    _ = 3 / r ^ 4 := by ring

theorem gap (a : ℝ) (hr : 0 < r) (hy : y ^ 2 ≤ 1) :
    |shape r (a ^ 2 * y ^ 2) - shape r (a ^ 2)| ≤
      3 / r ^ 4 * (a ^ 2 * (1 - y ^ 2)) := by
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := shape r) (f' := fun u => (u - 3 * r ^ 2) / (r ^ 2 + u) ^ 3)
    (fun u hu => (shape_diff hr hu).hasDerivWithinAt) (fun u hu => slope hr hu)
    (show a ^ 2 * y ^ 2 ∈ Set.Ici (0 : ℝ) from mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (show a ^ 2 ∈ Set.Ici (0 : ℝ) from sq_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (shape r (a ^ 2)),
    abs_of_nonneg (by nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg a)] :
      0 ≤ a ^ 2 - a ^ 2 * y ^ 2), ← mul_one_sub] at h
  exact h

theorem cost (a : ℝ) (hr : 0 < r) (hy : y ^ 2 < 1) :
    (2 * y * (shape r (a ^ 2 * y ^ 2) - shape r (a ^ 2))) ^ 2 / (1 - y ^ 2) ≤
    36 * a ^ 4 / r ^ 8 * (y ^ 2 * (1 - y ^ 2)) := by
  have h := gap a hr hy.le
  rw [mul_pow, ← sq_abs (shape r _ - shape r _)]
  calc
    _ ≤ (2 * y) ^ 2 * (3 / r ^ 4 * (a ^ 2 * (1 - y ^ 2))) ^ 2 / (1 - y ^ 2) := by
      have := sub_pos.mpr hy
      gcongr
    _ = _ := by
      have := sub_pos.mpr hy
      field_simp
      ring

theorem certificate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p v w : H} (ho : ⟪p, v⟫ = 0) (he : ⟪w, v⟫ = ‖v‖ ^ 2) :
    ‖p‖ ^ 2 ≤ ‖p + v‖ ^ 2 ∧ ‖p + v‖ ^ 2 ≤ ‖p‖ ^ 2 + ‖w‖ ^ 2 := by
  have hd := sq_nonneg ‖w - v‖
  rw [norm_sub_sq_real, he] at hd
  rw [norm_add_sq_real, ho]
  constructor <;> nlinarith [sq_nonneg ‖v‖]

end RotationMassBounds
