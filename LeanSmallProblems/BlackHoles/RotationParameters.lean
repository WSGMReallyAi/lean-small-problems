module
public import LeanSmallProblems.BlackHoles.RotationBridge

/-! # Varying the entire coupling matrix along a compact family
The enlarged residual returns the coupling parameters unchanged.
Its derivative is triangular. -/
@[expose] public section
noncomputable section
namespace RotationParameters
open RotationBridge RotationCoupling NormedSpace Set

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def augmented (F : P × X → Y) (z : P × X) : P × Y := (z.1, F z)

theorem lift (F : P × X → Y) (p : P) (x : X) (ha : AnalyticAt ℝ F (p, x))
    (hr : Regular (fun z => F (p, z)) x) : Regular (augmented F) (p, x) := by
  obtain ⟨_, L, hL⟩ := hr
  let A := fderiv ℝ F (p, x)
  let C := A.comp (ContinuousLinearMap.inl ℝ P X)
  let T := (ContinuousLinearEquiv.refl ℝ P).skewProd L C
  have hi : HasFDerivAt (fun z => (p, z)) (ContinuousLinearMap.inr ℝ P X) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hd : L.toContinuousLinearMap = A.comp (ContinuousLinearMap.inr ℝ P X) :=
    hL.trans (ha.differentiableAt.hasFDerivAt.comp x hi).fderiv
  refine ⟨analyticAt_fst.prod ha, T, ?_⟩
  have he := (ContinuousLinearMap.fst ℝ P X).hasFDerivAt.prodMk ha.differentiableAt.hasFDerivAt
  refine Eq.trans ?_ he.fderiv.symm
  apply ContinuousLinearMap.ext
  intro z
  refine Prod.ext rfl ?_
  change L.toContinuousLinearMap z.2 + C z.1 = A z
  rw [hd]
  change A (0, z.2) + A (z.1, 0) = A z
  rw [← map_add]
  simp

theorem family [CompleteSpace P] [CompleteSpace X] {F : P × X → Y} {K : Set (P × X)}
    (hk : IsCompact K) (hi : InjOn (augmented F) K)
    (ha : ∀ z ∈ K, AnalyticAt ℝ F z)
    (hr : ∀ z ∈ K, Regular (fun x => F (z.1, x)) z.2) : Tube (augmented F) K :=
  glue hk hi (fun z hz => lift F z.1 z.2 (ha z hz) (hr z hz))

section Matrix
variable {A ι κ : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Fintype ι] [Fintype κ]

abbrev Coupling (ι κ : Type*) := ι → κ → ℝ

def vary (D : Data X A ι κ) (w : Coupling ι κ × X) : Output A ι κ :=
  eqs { D with a := w.1 } w.2

@[local fun_prop] private theorem analytic_exp {f : Coupling ι κ × X → A}
    {z : Coupling ι κ × X} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun x => exp (f x)) z := (exp_analytic (𝕂 := ℝ) _).comp hf

attribute [local fun_prop] ContinuousLinearMap.analyticAt analyticAt_snd analyticAt_fst

@[local fun_prop] private theorem entry (i : ι) (j : κ) (z : Coupling ι κ × X) :
    AnalyticAt ℝ (fun t : Coupling ι κ × X => t.1 i j) z := by
  let L : Coupling ι κ →L[ℝ] (κ → ℝ) := ContinuousLinearMap.proj i
  let M : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact (M.analyticAt _).comp ((L.analyticAt _).comp analyticAt_fst)

variable (D : Data X A ι κ)

theorem analytic (z : Coupling ι κ × X) : AnalyticAt ℝ (vary D) z := by
  unfold vary eqs
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ((AnalyticAt.pi ?_).prod
    ((AnalyticAt.pi ?_).prod ((AnalyticAt.pi ?_).prod ?_))))
  · exact (D.par.analyticAt _).comp analyticAt_snd
  · simp only [xEq, el, mag, energy, elec, magn, charge, spin, hTwist, nTwist, logJet]
    fun_prop
  · intro k
    simp only [uEq, el, mag, energy, elec, magn, charge, logJet]
    fun_prop
  · intro i
    simp only [cEq, maxwell, logJet, elec, magn, charge, spin, hTwist, nTwist]
    fun_prop
  · intro i
    simp only [bEq, maxwell, logJet, elec, magn, charge, spin, hTwist, nTwist]
    fun_prop
  · simp only [dEq, hTwist, nTwist, elec, charge, spin]
    fun_prop

theorem coupling_tube [CompleteSpace X] {K : Set (Coupling ι κ × X)}
    (hk : IsCompact K) (hi : InjOn (augmented (vary D)) K)
    (hr : ∀ z ∈ K, Regular (eqs { D with a := z.1 }) z.2) :
    Tube (augmented (vary D)) K :=
  family hk hi (fun z _ => analytic D z) hr

end Matrix
end RotationParameters
