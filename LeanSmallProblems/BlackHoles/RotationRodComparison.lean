module
public import LeanSmallProblems.BlackHoles.RotationAxisPotential
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Moving one endpoint of a horizon interval -/
@[expose] public section
noncomputable section
namespace RotationRodComparison
open Real MeasureTheory Filter Topology

/-- Energy at the original scale after pulling an enlarged configuration back. -/
theorem pullback {s D P T : ℝ} (hs : 1 ≤ s) (hd : 0 ≤ D) (hp : 0 ≤ P) :
    D / s + s * P + s ^ 3 * T ≤ s ^ 3 * (D + P + T) := by
  have h : 0 < s := by linarith
  have h3 : s ≤ s ^ 3 := by nlinarith [mul_nonneg h.le (show 0 ≤ s ^ 2 - 1 by nlinarith)]
  have h1 := div_le_self hd hs
  linarith [mul_le_mul_of_nonneg_right h3 hp,
    mul_le_mul_of_nonneg_right (hs.trans h3) hd]

theorem loss_bound {m b h t : ℝ} (hm : 0 ≤ m) (hh : 0 < h) (ht : 0 < t)
    (hb : m ≤ (1 + t / h) ^ 3 * b) : (m - b) / t ≤ 3 * m / h := by
  have hx : 0 < t / h := by positivity
  have H : (1 - 3 * (t / h)) * (1 + t / h) ^ 3 ≤ 1 := by
    rw [show (1 - 3 * (t / h)) * (1 + t / h) ^ 3 =
      1 - (t / h) ^ 2 * (6 + 8 * (t / h) + 3 * (t / h) ^ 2) by ring]
    exact sub_le_self _ (by positivity)
  have H' : m * (1 - 3 * (t / h)) ≤ b := by
    apply le_of_mul_le_mul_right _ (show 0 < (1 + t / h) ^ 3 by positivity)
    rw [mul_assoc, mul_comm b]
    exact (mul_le_of_le_one_right hm H).trans hb
  rw [div_le_iff₀ ht]
  linarith [show 3 * m / h * t = 3 * m * (t / h) by ring]

def distEnd (ρ a : ℝ) := √(ρ ^ 2 + a ^ 2)
def rodLog (ρ a : ℝ) := log (distEnd ρ a + a)

theorem rod_deriv {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) :
    HasDerivAt (rodLog ρ) (1 / distEnd ρ a) a := by
  have hs : 0 < ρ ^ 2 + a ^ 2 := by positivity
  have hg : 0 < √(ρ ^ 2 + a ^ 2) + a := by
    have H := Real.sqrt_lt_sqrt (sq_nonneg a) (show a ^ 2 < ρ ^ 2 + a ^ 2 by nlinarith)
    rw [Real.sqrt_sq_eq_abs] at H
    linarith [neg_le_abs a]
  have hd := (((((hasDerivAt_id' a).pow 2).const_add (ρ ^ 2)).sqrt hs.ne').add
    (hasDerivAt_id' a)).log hg.ne'
  unfold rodLog distEnd
  convert hd using 1
  have h0 := Real.sqrt_pos.2 hs
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

def saved (ρ a P T t : ℝ) :=
  let d := rodLog ρ a - rodLog ρ (a + t)
  P * (1 - exp d) + T * (1 - exp (2 * d))

theorem saved_nonneg {ρ P T t : ℝ} (a : ℝ) (hρ : 0 < ρ)
    (hp : 0 ≤ P) (ht : 0 ≤ T) (h : 0 ≤ t) : 0 ≤ saved ρ a P T t := by
  have H : Monotone (rodLog ρ) := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (rod_deriv hρ x).differentiableAt
    intro x
    rw [(rod_deriv hρ x).deriv]
    unfold distEnd
    positivity
  have h1 := sub_nonpos.mpr (H (le_add_of_nonneg_right (a := a) h))
  exact add_nonneg (mul_nonneg hp (sub_nonneg.mpr (exp_le_one_iff.mpr h1)))
    (mul_nonneg ht (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))))

theorem saved_slope {ρ : ℝ} (hρ : 0 < ρ) (a P T : ℝ) :
    Tendsto (fun t => saved ρ a P T t / t) (𝓝[≠] (0 : ℝ))
      (𝓝 ((P + 2 * T) / distEnd ρ a)) := by
  have hd := ((by simpa using rod_deriv hρ a :
    HasDerivAt (rodLog ρ) (1 / distEnd ρ a) (a + 0)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add a)).const_sub (rodLog ρ a)
  have H : HasDerivAt (saved ρ a P T) ((P + 2 * T) / distEnd ρ a) 0 := by
    convert ((hd.exp.const_sub 1).const_mul P).add
      ((((hd.const_mul 2).exp).const_sub 1).const_mul T) using 1
    · funext t
      rfl
    simp only [Function.comp_apply,add_zero,sub_self,mul_zero,Real.exp_zero]
    ring
  have hz : saved ρ a P T 0 = 0 := by simp [saved]
  simpa only [hz, zero_add, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
    using H.tendsto_slope_zero

/-- Fatou on the right-hand filter. The comparison assumptions refer only
to finite extensions. There is no integrability assumption on the limit. -/
theorem endpoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ a P T : Ω → ℝ) (hρ : ∀ x, 0 < ρ x)
    {m h : ℝ} (hm : 0 ≤ m) (hh : 0 < h)
    (meas : ∀ t, AEMeasurable
      (fun x => ENNReal.ofReal (saved (ρ x) (a x) (P x) (T x) t / t)) μ)
    (compare : ∀ t > (0 : ℝ), ∃ b : ℝ, m ≤ (1 + t / h) ^ 3 * b ∧
      (∫⁻ x, ENNReal.ofReal (saved (ρ x) (a x) (P x) (T x) t / t) ∂μ) ≤
        ENNReal.ofReal ((m - b) / t)) :
    (∫⁻ x, ENNReal.ofReal ((P x + 2 * T x) / distEnd (ρ x) (a x)) ∂μ) ≤
      ENNReal.ofReal (3 * m / h) := by
  let f := fun t x => ENNReal.ofReal (saved (ρ x) (a x) (P x) (T x) t / t)
  have H := lintegral_liminf_le' (u := 𝓝[>] (0 : ℝ)) (μ := μ) (f := f) meas
  have he (x : Ω) : liminf (fun t => f t x) (𝓝[>] (0 : ℝ)) =
      ENNReal.ofReal ((P x + 2 * T x) / distEnd (ρ x) (a x)) :=
    (ENNReal.tendsto_ofReal ((saved_slope (hρ x) (a x) (P x) (T x)).mono_left
      (nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht)))).liminf_eq
  simp_rw [he] at H
  refine H.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (limsup_le_of_le ?_ ?_))
  · isBoundedDefault
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨b,hb,hc⟩ := compare t ht
  exact hc.trans (ENNReal.ofReal_le_ofReal (loss_bound hm hh ht hb))

end RotationRodComparison
