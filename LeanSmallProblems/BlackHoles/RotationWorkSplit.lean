module
public import LeanSmallProblems.BlackHoles.RotationImbalanceMass
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # A stationary branch detected by the electrostatic work fractions

The Maxwell reciprocity identity supplies the derivative of the difference
of two normalized potentials. Only those data, not uniqueness of a metric,
are needed to distinguish the two labelled solutions.
-/
@[expose] public section
noncomputable section
namespace RotationWorkSplit
open Filter Topology

theorem split {f g : ℝ → ℝ} {a b v s P l : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hf₀ : f 0 = v) (hg₀ : g 0 = v) (hv : 0 < v)
    (hs : 0 < s) (hP : 0 < P) (hl : l ≠ 0)
    (hpair : a - b = s * l / P) :
    HasDerivAt (fun t => f t / (f t + g t)) (s * l / (4 * v * P)) 0 ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < f t ∧ 0 < g t ∧
      f t / (f t + g t) ≠ 1 / 2 ∧ f t / (f t + g t) ≠ g t / (f t + g t) := by
  have hn : (f + g) 0 ≠ 0 := by rw [Pi.add_apply, hf₀, hg₀]; positivity
  have hd := hf.div (hf.add hg) hn
  have hr : HasDerivAt (fun t => f t / (f t + g t)) (s * l / (4 * v * P)) 0 := by
    convert hd using 1
    rw [Pi.add_apply, hf₀, hg₀, show s * l = (a - b) * P from
      ((eq_div_iff hP.ne').mp hpair).symm]
    field_simp
    ring
  refine ⟨hr, ?_⟩
  have hdf : a - b ≠ 0 := by rw [hpair]; exact div_ne_zero (mul_ne_zero hs.ne' hl) hP.ne'
  have hf' := hf.continuousAt.eventually (lt_mem_nhds (show 0 < f 0 by rwa [hf₀]))
  have hg' := hg.continuousAt.eventually (lt_mem_nhds (show 0 < g 0 by rwa [hg₀]))
  filter_upwards [hf'.filter_mono nhdsWithin_le_nhds, hg'.filter_mono nhdsWithin_le_nhds,
    (hf.sub hg).eventually_ne (c := 0) hdf] with t ht hu he
  change 0 < f t at ht
  change 0 < g t at hu
  change f t - g t ≠ 0 at he
  refine ⟨ht, hu, ?_, ?_⟩
  · intro h
    rw [div_eq_div_iff (by positivity) (by norm_num)] at h
    apply he
    linarith
  · exact fun h => he (sub_eq_zero.mpr ((div_left_inj₀ (by positivity)).mp h))

end RotationWorkSplit
