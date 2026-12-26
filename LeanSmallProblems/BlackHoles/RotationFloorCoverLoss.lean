module
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

/-! # The high-loss set of a finite interval cover
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorCoverLoss
open Set Real Finset

open MeasureTheory Metric

/-- A compact subset of the uncentered maximal-function level set admits
such a finite cover. The loss measure need not be absolutely continuous. -/
theorem weak {ι : Type*} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (s : Finset ι) (x r : ι → ℝ) {a R : ℝ} (pa : 0 ≤ a)
    (pr : ∀ i ∈ s, 0 ≤ r i) (ur : ∀ i ∈ s, r i ≤ R)
    (loss : ∀ i ∈ s, a * (2 * r i) ≤ μ.real (ball (x i) (r i))) :
    a * volume.real (⋃ i ∈ s, ball (x i) (r i)) ≤ 4 * μ.real Set.univ := by
  classical
  obtain ⟨t, sub, dis, cover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      (↑s : Set ι) x r R ur 4 (by norm_num)
  let u := (s.finite_toSet.subset sub).toFinset
  have coe : (↑u : Set ι) = t := Set.Finite.coe_toFinset _
  have hd : (↑u : Set ι).PairwiseDisjoint (fun i => ball (x i) (r i)) := coe.symm ▸ dis
  let large := fun i => ball (x i) (4 * r i)
  have inc : (⋃ i ∈ s, ball (x i) (r i)) ⊆ ⋃ i ∈ u, large i := by
    refine iUnion₂_subset fun i hi => ?_
    obtain ⟨j, hj, h⟩ := cover i hi
    have hju : j ∈ u := show j ∈ (↑u : Set ι) by rwa [coe]
    exact fun z hz => mem_iUnion₂.mpr ⟨j, hju, h hz⟩
  have fin : volume (⋃ i ∈ u, large i) < ⊤ :=
    measure_biUnion_lt_top u.finite_toSet (fun _ _ => measure_ball_lt_top)
  have bd := (measureReal_mono inc fin.ne).trans (measureReal_biUnion_finset_le u large)
  apply le_trans (mul_le_mul_of_nonneg_left bd pa)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ u, 4 * μ.real (ball (x i) (r i)) := by
      refine sum_le_sum fun i hi => ?_
      have hs : i ∈ s := sub (by rw [← coe]; exact hi)
      unfold large
      rw [Real.volume_real_ball (by linarith [pr i hs] : 0 ≤ 4 * r i)]
      linarith [loss i hs]
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)]
      exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (by norm_num)

end RotationFloorCoverLoss
