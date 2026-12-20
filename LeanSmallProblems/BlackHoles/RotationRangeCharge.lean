module
public import LeanSmallProblems.BlackHoles.RotationSplitBalance

/-! # Two Cartan directions at fixed total squared charge -/
@[expose] public section
noncomputable section
namespace RotationRangeCharge
open RotationSplitBalance

theorem defect (q p r t : ℝ) :
    (q ^ 2 + p ^ 2 + r ^ 2 + t ^ 2) ^ 2 -
    ((q ^ 2 - p ^ 2 + r ^ 2 - t ^ 2) ^ 2 + (2 * q * p + 2 * r * t) ^ 2) =
    4 * (q * t - p * r) ^ 2 := by ring

theorem disk {w x y : ℝ} (hw : 0 ≤ w) :
    (∃ q p r t : ℝ, q ^ 2 + p ^ 2 + r ^ 2 + t ^ 2 = w ∧
      q ^ 2 - p ^ 2 + r ^ 2 - t ^ 2 = x ∧ 2 * q * p + 2 * r * t = y) ↔
      x ^ 2 + y ^ 2 ≤ w ^ 2 := by
  constructor
  · rintro ⟨q,p,r,t,rfl,rfl,rfl⟩
    exact sub_nonneg.mp (by rw [defect]; positivity)
  intro h
  have ha : 0 ≤ (w+x)/2 := by nlinarith [sq_nonneg y]
  rcases ha.eq_or_lt with e|e
  · have hx : x = -w := by linarith
    have hy : y = 0 := by nlinarith
    exact ⟨0, √w, 0, 0, by simp [Real.sq_sqrt hw, hx, hy]⟩
  let q := √((w+x)/2)
  have hq : 0 < q := Real.sqrt_pos.mpr e
  have hq2 : q ^ 2 = (w+x)/2 := Real.sq_sqrt ha
  let p := y/(2*q)
  have hp : 2*q*p = y := by unfold p; field_simp
  have hp2 : p ^ 2 ≤ (w-x)/2 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4*q^2 by positivity)
    calc
      4*q^2*p^2 = (2*q*p)^2 := by ring
      _ ≤ 4*q^2*((w-x)/2) := by rw [hp, hq2]; nlinarith
  let t := √((w-x)/2-p^2)
  have ht : t ^ 2 = (w-x)/2-p^2 := Real.sq_sqrt (sub_nonneg.mpr hp2)
  exact ⟨q,p,0,t,by linarith,by linarith,by linarith⟩

theorem many {ι J : Type*} [Fintype ι] (a : J → ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∃ q p r t : ι → ℝ, (∀ i, q i ^ 2 + p i ^ 2 + r i ^ 2 + t i ^ 2 = w i) ∧
      ∀ j, moment (a j) (fun i => q i ^ 2 - p i ^ 2 + r i ^ 2 - t i ^ 2) = 0 ∧
        moment (a j) (fun i => 2 * q i * p i + 2 * r i * t i) = 0) ↔
    (∃ x y : ι → ℝ, (∀ i, x i ^ 2 + y i ^ 2 ≤ w i ^ 2) ∧
       ∀ j, moment (a j) x = 0 ∧ moment (a j) y = 0) := by
  constructor
  · rintro ⟨q,p,r,t,h,g⟩
    exact ⟨_,_,fun i => (disk (hw i)).mp ⟨q i,p i,r i,t i,h i,rfl,rfl⟩,g⟩
  · rintro ⟨x,y,h,g⟩
    choose q p r t ht using fun i => (disk (hw i)).mpr (h i)
    have hx : (fun i => q i ^ 2 - p i ^ 2 + r i ^ 2 - t i ^ 2) = x := funext fun i => (ht i).2.1
    have hy : (fun i => 2 * q i * p i + 2 * r i * t i) = y := funext fun i => (ht i).2.2
    exact ⟨q,p,r,t,fun i => (ht i).1,by rw [hx,hy]; exact g⟩

end RotationRangeCharge
