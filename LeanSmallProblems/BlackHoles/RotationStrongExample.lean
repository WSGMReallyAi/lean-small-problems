module
public import LeanSmallProblems.BlackHoles.RotationAbsorb
public import LeanSmallProblems.BlackHoles.RotationStrength
public import LeanSmallProblems.BlackHoles.RotationEnergyExample

/-! # A nonzero-spin example with singular value two -/
@[expose] public section
noncomputable section
namespace RotationStrongExample
open RotationAbsorb RotationStrength RotationBarrier RotationPotential
open RotationEnergyOrders RotationEnergyRadius RotationResponse

theorem far {R P Sig K B q : ℝ} (hp : 0 < P) (hr : P ≤ R)
    (hz : R ^ 2 ≤ Sig) (hd : 4 * R * B ≤ (R - P) * K ^ 2)
    (hv : 0 < K ^ 2 - B) :
    q ^ 2 * (K ^ 2 + B) / (Sig * (K ^ 2 - B)) ≤ (5 / 3) * q ^ 2 / R ^ 2 := by
  have hR := hp.trans_le hr
  have hZ : 0 < Sig := lt_of_lt_of_le (by positivity) hz
  have h1 : 4 * B ≤ K ^ 2 := by
    apply le_of_mul_le_mul_left _ hR
    linarith [mul_nonneg hp.le (sq_nonneg K)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (K ^ 2 + B) * R ^ 2 ≤ 5 / 3 * (Sig * (K ^ 2 - B)) := by
    linarith [mul_le_mul_of_nonneg_right hz hv.le, mul_le_mul_of_nonneg_right h1 (sq_nonneg R)]
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg q)]

theorem cover {h k a d : ℝ} (hh : 0 < h) (hk : 0 < k) (ha : 0 ≤ a)
    (hd : a / (h * (h + k)) ≤ d) {V : Fn}
    (hv : ∀ z ∈ box, 0 < z.1 → V z ≤ a / (h / z.1 + k) ^ 2) : Cover V d := by
  let g : Field :=
    { f := fun z => barrier h k (a / 2) z.1
      dx := fun z => slope h k (a / 2) z.1
      dy := fun _ => 0
      A := fun z => -(2 * (a / 2)) / (h + k * z.1) ^ 2
      B := fun _ => 0
      cont := fun z hz => ((barrier_deriv hh hk (a / 2) hz.1.1).continuousAt.comp
        continuous_fst.continuousAt).continuousWithinAt
      infinity := fun y _ => by simp [barrier, div_self hh.ne']
      dr := fun _ hx _ _ => barrier_deriv hh hk _ hx.1.le
      da := fun x _ y _ => hasDerivAt_const y (barrier h k (a / 2) x)
      fr := fun _ hx _ _ => barrier_flux hh hk _ hx.1.le
      fa := fun _ _ y _ => by simpa using hasDerivAt_const y (0 : ℝ) }
  refine ⟨g, fun z hz => ?_, fun z hz hx => (hv z hz hx).trans_eq ?_⟩
  · have hx := hz.1.1
    have hp : 1 ≤ (h + k * z.1) / h := by
      rw [le_div_iff₀ hh]
      linarith [mul_nonneg hk.le hx]
    simp only [g, barrier]
    refine ⟨mul_nonneg (by positivity) (Real.log_nonneg hp), ?_⟩
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hp))
      (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_right hd hx using 1
    field_simp
    ring
  · simp only [Field.lap, g, add_zero]
    field_simp

theorem parameters {h k : ℝ} (hh : 0 < h) (he : h ^ 2 = 11 / 25) (hk : k = 1 - h / 2) :
    4 * 3 * (1 / 2 : ℝ) ^ 2 / ((h + k) * (h + k + 2 * Real.sqrt h * Real.sqrt k)) ≤ 7 / 8 ∧
    (5 / 4 : ℝ) / (h * (h + k)) ≤ 3 / 2 := by
  have h1 : 0.663 < h := by nlinarith
  have h2 : h < 0.664 := by nlinarith
  have h3 : 0.668 < k := by linarith
  have hk' : 0 < k := by linarith
  have hu : 0.81 < Real.sqrt h := by nlinarith [Real.sq_sqrt hh.le, Real.sqrt_nonneg h]
  have hv : 0.81 < Real.sqrt k := by nlinarith [Real.sq_sqrt hk'.le, Real.sqrt_nonneg k]
  have hw : 0.65 < Real.sqrt h * Real.sqrt k := by nlinarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have ht := mul_lt_mul_of_pos_left hw (show 0 < h + k by positivity)
    nlinarith [sq_nonneg (h + k - 1.331)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

def R : ℝ := 1 / 21553496640

theorem constants :
    (1 + 3 / 2 / (1 - 7 / 8)) * (3 / 2 : ℝ) ^ 2 * 4 ^ 2 = 468 ∧
    R = radius (1 / 2) 1 468 := by norm_num [R, radius]

theorem controls {m e f : ℕ → Fn} {V : Fn} {c : ℕ → ℝ}
    (hv : ∀ z ∈ box, 0 < z.1 → 0 ≤ V z ∧ V z ≤ 7 / 8 * ((1 + z.1) / 4))
    (hc : Cover V (3 / 2)) (hp : ∀ n, 0 ≤ c n)
    (hj : ∀ n, Jacobi (m n) (e n) (source (m n) (f n) V))
    (hf : ∀ n, Cover (f n) (c n / 13)) (ho : Orders c (1 / 2) 1 468 R) :
    (Summable c ∧ ∑' n, c n ≤ cap 468) ∧
    ∀ n, (∀ z ∈ box, Real.sqrt (m n z) ≤ c n * z.1) ∧ Cover (e n) (c n ^ 2) := by
  refine ⟨convergence (by norm_num) (by norm_num) (by norm_num) constants.2.le hp ho, fun n => ?_⟩
  have h := response_bound (hj n) (div_nonneg (hp n) (by norm_num)) (hf n)
    (by norm_num) (by norm_num) hv (by norm_num) hc
  dsimp only at h
  rwa [show (1 + 3 / 2 / (1 - 7 / 8)) * (c n / 13) = c n by ring] at h

end RotationStrongExample
