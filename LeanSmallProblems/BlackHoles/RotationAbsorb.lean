module
public import LeanSmallProblems.BlackHoles.RotationPotential
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Absorbing the adverse curvature without losing the asymptotic weight
First compare with √x. Then put the bounded solution back in the source
and use the original x-weighted energy estimate. -/
@[expose] public section
noncomputable section
namespace RotationAbsorb
open RotationBarrier RotationPotential Set

theorem root_flux {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (1 - t) * (1 / (2 * Real.sqrt t)))
      (-(1 + x) / (4 * x * Real.sqrt x)) x := by
  have hp := Real.sqrt_pos.mpr hx
  convert ((hasDerivAt_id' x).const_sub 1).mul
    ((hasDerivAt_const x (1 : ℝ)).div
      ((Real.hasDerivAt_sqrt hx.ne').const_mul 2) (by positivity)) using 1
  simp only [Pi.div_apply]
  field_simp
  simp only [Real.sq_sqrt hx.le]
  ring

def root : Field where
  f z := Real.sqrt z.1
  dx z := 1 / (2 * Real.sqrt z.1)
  dy _ := 0
  A z := -(1 + z.1) / (4 * z.1 * Real.sqrt z.1)
  B _ := 0
  cont := (Real.continuous_sqrt.comp continuous_fst).continuousOn
  infinity _ _ := Real.sqrt_zero
  dr _ hx _ _ := Real.hasDerivAt_sqrt hx.1.ne'
  da x _ y _ := hasDerivAt_const y (Real.sqrt x)
  fr _ hx _ _ := root_flux hx.1
  fa _ _ y _ := by simpa using hasDerivAt_const y (0 : ℝ)

theorem root_lap (z : Point) (hx : 0 < z.1) :
    root.lap z = -((1 + z.1) / 4) * Real.sqrt z.1 := by
  simp only [Field.lap, root, add_zero]
  have hp := Real.sqrt_pos.mpr hx
  field_simp
  rw [Real.sq_sqrt hx.le]

variable {k η d : ℝ} {m e f V : Fn}

def source (m f V : Fn) (z : Point) := f z + V z * Real.sqrt (m z)

def weak (m : Fn) (b : ℝ) :=
  0 ≤ b ∧ ∀ z ∈ box, Real.sqrt (m z) ≤ b * Real.sqrt z.1

theorem improve (j : Jacobi m e (source m f V)) (hk : 0 ≤ k) (hf : Cover f k)
    (hη : 0 ≤ η) (hv : ∀ z ∈ box, 0 < z.1 → 0 ≤ V z ∧ V z ≤ η * ((1 + z.1) / 4))
    {b : ℝ} (hb : weak m b) : weak m (k + η * b) := by
  obtain ⟨g, hg, hl⟩ := hf
  have h0 := hb.1
  refine ⟨by positivity, fun z hz => ?_⟩
  let G := lin 1 g (η * b) root
  have hG (y : Point) (hy : y ∈ box) (hx : 0 < y.1) : source m f V y ≤ -G.lap y := by
    obtain ⟨h1,h2⟩ := hv y hy hx
    have h3 := mul_le_mul h2 (hb.2 y hy) (Real.sqrt_nonneg _) (h1.trans h2)
    unfold source G
    rw [lap_lin, root_lap y hx]
    linarith [hl y hy hx]
  have hle : Real.sqrt (m z) ≤ G.f z := by
    by_contra! hh
    let ε := (Real.sqrt (m z) - G.f z) / 2
    obtain ⟨w, hw, hw'⟩ := j.kato ε (by unfold ε; linarith)
    have hl' := compare w G (fun y hy hx => by linarith [hw' y hy hx, hG y hy hx]) z hz
    rw [hw z hz] at hl'
    have ht := Real.sqrt_le_sqrt (show m z ≤ m z + ε ^ 2 by linarith [sq_nonneg ε])
    unfold ε at hl' ht
    linarith
  have hx : z.1 ≤ Real.sqrt z.1 := by
    nlinarith [Real.sq_sqrt hz.1.1, hz.1.2, Real.sqrt_nonneg z.1]
  refine hle.trans ?_
  simp only [G, lin, root]
  linarith [(hg z hz).2, mul_le_mul_of_nonneg_left hx hk]

theorem absorb (hk : 0 ≤ k) (hη : η < 1) (hb : ∃ b, weak m b)
    (step : ∀ b, weak m b → weak m (k + η * b)) : weak m (k / (1 - η)) := by
  let S := {b | weak m b}
  have hs : S.Nonempty := hb
  have h0 : 0 ≤ sInf S := le_csInf hs fun _ h => h.1
  have low : BddBelow S := ⟨0, fun _ h => h.1⟩
  have hw : weak m (sInf S) := by
    refine ⟨h0, fun z hz => ?_⟩
    rcases (Real.sqrt_nonneg z.1).eq_or_lt with he|hp
    · obtain ⟨b, h⟩ := hb
      simpa only [← he, mul_zero] using h.2 z hz
    exact (div_le_iff₀ hp).mp (le_csInf hs fun _ h => (div_le_iff₀ hp).mpr (h.2 z hz))
  have h1 := csInf_le low (show k + η * sInf S ∈ S from step _ hw)
  have hp : 0 < 1 - η := by linarith
  have hu : sInf S ≤ k / (1 - η) := (le_div_iff₀ hp).mpr (by linarith)
  exact ⟨div_nonneg hk hp.le, fun z hz =>
    (hw.2 z hz).trans (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _))⟩

theorem initial (j : Jacobi m e (source m f V)) (hk : 0 ≤ k) (hf : Cover f k)
    (hv : ∀ z ∈ box, 0 < z.1 → 0 ≤ V z) (hd : 0 ≤ d) (hc : Cover V d) :
    ∃ b, weak m b := by
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p, _, hm⟩ := hbox.exists_isMaxOn
    ⟨(1, 1), by norm_num [box]⟩ (j.half.cont.const_mul 2).sqrt
  let b := Real.sqrt (2 * j.half.f p)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have h1 := hf.mix hc (show (0 : ℝ) ≤ 1 by norm_num) hb
  have h2 : Cover (source m f V) (1 * k + b * d) := by
    apply h1.mono
    intro z hz hx
    have hm' : Real.sqrt (2 * j.half.f z) ≤ b := hm hz
    rw [j.value z hz, show 2 * (m z / 2) = m z by ring] at hm'
    unfold source
    linarith [mul_le_mul_of_nonneg_left hm' (hv z hz hx)]
  have hp : 0 ≤ 1 * k + b * d := by positivity
  refine ⟨_, hp, fun z hz => ((response j hp h2).1 z hz).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hp
  nlinarith [Real.sq_sqrt hz.1.1, hz.1.2, Real.sqrt_nonneg z.1]

theorem response_bound (j : Jacobi m e (source m f V)) (hk : 0 ≤ k) (hf : Cover f k)
    (hη : 0 ≤ η) (hu : η < 1) (hv : ∀ z ∈ box, 0 < z.1 → 0 ≤ V z ∧ V z ≤ η * ((1 + z.1) / 4))
    (hd : 0 ≤ d) (hc : Cover V d) :
    let K := (1 + d / (1 - η)) * k
    (∀ z ∈ box, Real.sqrt (m z) ≤ K * z.1) ∧ Cover e (K ^ 2) := by
  have hb := initial j hk hf (fun z hz hx => (hv z hz hx).1) hd hc
  have h := absorb hk hu hb (fun _ => improve j hk hf hη hv)
  have hp := sub_pos.mpr hu
  have hK : 0 ≤ (1 + d / (1 - η)) * k := by positivity
  apply response j hK
  have h1 := hf.mix hc (show (0 : ℝ) ≤ 1 by norm_num) h.1
  rw [show 1 * k + k / (1 - η) * d = (1 + d / (1 - η)) * k by ring] at h1
  apply h1.mono
  intro z hz hx
  have hl := (h.2 z hz).trans (mul_le_of_le_one_right h.1
    (Real.sqrt_le_one.mpr hz.1.2))
  unfold source
  linarith [mul_le_mul_of_nonneg_left hl (hv z hz hx).1]

theorem zero_kernel (j : Jacobi m e (source m (fun _ => 0) V))
    (hη : 0 ≤ η) (hu : η < 1)
    (hv : ∀ z ∈ box, 0 < z.1 → 0 ≤ V z ∧ V z ≤ η * ((1 + z.1) / 4))
    (hd : 0 ≤ d) (hc : Cover V d) (z : Point) (hz : z ∈ box) : m z = 0 := by
  have hf : Cover (fun _ => 0) 0 := by
    refine ⟨lin 0 root 0 root, fun _ _ => by simp [lin], fun _ _ _ => ?_⟩
    rw [lap_lin]
    simp
  have hh := (response_bound j le_rfl hf hη hu hv hd hc).1 z hz
  simp only [mul_zero, zero_mul] at hh
  exact (Real.sqrt_eq_zero (j.pos z hz)).mp (le_antisymm hh (Real.sqrt_nonneg _))

end RotationAbsorb
