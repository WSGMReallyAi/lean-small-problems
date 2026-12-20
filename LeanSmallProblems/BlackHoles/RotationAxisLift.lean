module
public import LeanSmallProblems.BlackHoles.RotationRodBalance

/-! # Reinstating all individual charges after an equal-coupling reduction -/
@[expose] public section
noncomputable section
namespace RotationAxisLift
open Real

variable {ι : Type*} [Fintype ι]

theorem direction (Q : ι → ℝ) (hp : 0 < ∑ i, Q i ^ 2) :
    ∃ (q : ℝ) (v : ι → ℝ), 0 < q ∧ (∑ i, v i ^ 2) = 1 ∧ ∀ i, v i * q = Q i := by
  let q := √(∑ i, Q i ^ 2)
  have h : 0 < q := Real.sqrt_pos.mpr hp
  refine ⟨q, fun i => Q i / q, h, ?_, fun i => div_mul_cancel₀ _ h.ne'⟩
  simp only [div_pow, ← Finset.sum_div]
  unfold q
  rw [Real.sq_sqrt hp.le, div_self hp.ne']

/-- Bilinear identities cover electromagnetic stress, scalar sources and twist. -/
theorem contraction (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) (a b : ℝ) :
    ∑ i, (v i * a) * (v i * b) = a * b := by
  calc
    _ = ∑ i, v i ^ 2 * (a * b) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.sum_mul, hv, one_mul]

omit [Fintype ι] in
theorem split_charge (v Q : ι → ℝ) (q : ℝ) (hv : ∀ i, v i * q = Q i)
    (north south : ℝ) (trace : north - south = 2 * q) (i : ι) :
    v i * north - v i * south = 2 * Q i := by
  rw [← mul_sub, trace, ← hv i]
  ring

/-- The scalar source, tested against any fixed covector, is the
weighted mean even if the original rows have large orthogonal parts. -/
theorem scalar_source (v a : ι → ℝ) (z f g : ℝ) :
    ∑ i, a i * Real.exp (-z) * ((v i * f) * (v i * g)) =
      (∑ i, v i ^ 2 * a i) * Real.exp (-z) * (f * g) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Checking the projection on a spanning family suffices for every scalar in the span. -/
theorem all_scalars (row effective : ι → ℝ) :
    (∀ i, row i = effective i) ↔
    ∀ c : ι → ℝ, (∑ i, c i * row i) = ∑ i, c i * effective i := by
  classical
  constructor
  · intro h c
    rw [show row = effective from funext h]
  · intro h i
    simpa using h (fun j => if i = j then 1 else 0)

end RotationAxisLift
