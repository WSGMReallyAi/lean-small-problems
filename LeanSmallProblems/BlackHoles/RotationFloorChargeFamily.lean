module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Simultaneous first variations for a family of charges

The first variation of the energy at the whitened matrix is the trace pairing
against the magnetic moment minus the electric moment.  A charge family may
be infinite even though its moment span is finite dimensional.  The results
below are linear algebra only.  See notes/rotation-pressure.md for the smooth
local inversion and the radial problem.
-/

@[expose] public section
noncomputable section
namespace RotationFloorChargeFamily

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Independent first variations are exactly what is needed to prescribe
all components of a finite list independently, at the differential level. -/
theorem readingsSurjective {ι : Type*} [Finite ι] (ℓ : ι → E →ₗ[ℝ] ℝ) :
    Function.Surjective (LinearMap.pi ℓ) ↔ LinearIndependent ℝ ℓ := by
  let toFn := LinearMap.ltoFun ℝ E ℝ ℝ
  have inj : Function.Injective toFn := by
    intro f g h
    exact LinearMap.ext (congrFun h)
  have aux : Submodule.span ℝ (Set.range (LinearMap.pi ℓ)) = ⊤ ↔
      LinearIndependent ℝ (toFn ∘ ℓ) :=
    span_flip_eq_top_iff_linearIndependent (f := toFn ∘ ℓ)
  rw [← LinearMap.range_eq_top]
  change Submodule.span ℝ (↑(LinearMap.range (LinearMap.pi ℓ)) : Set (ι → ℝ)) = ⊤ ↔
    _ at aux
  rw [Submodule.span_eq] at aux
  exact aux.trans ⟨LinearIndependent.of_comp toFn,
    fun h => h.map' toFn (LinearMap.ker_eq_bot.mpr inj)⟩

/-- A single linear choice of perturbation works for every target list. -/
theorem readingsSection {ι : Type*} [Finite ι] {ℓ : ι → E →ₗ[ℝ] ℝ}
    (ind : LinearIndependent ℝ ℓ) :
    ∃ s : (ι → ℝ) →ₗ[ℝ] E, ∀ y i, ℓ i (s y) = y i := by
  obtain ⟨s, hs⟩ := (LinearMap.pi ℓ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((readingsSurjective ℓ).mpr ind))
  exact ⟨s, fun y i => congrFun (LinearMap.congr_fun hs y) i⟩

/-- On the span of pairs of moments, subtract the electric component
from the magnetic component. -/
def difference (L : Submodule ℝ (E × E)) : L →ₗ[ℝ] E :=
  ((LinearMap.snd ℝ E E) - (LinearMap.fst ℝ E E)).comp L.subtype

@[simp] theorem difference_apply {L : Submodule ℝ (E × E)} (x : L) :
    difference L x = x.val.2 - x.val.1 := rfl

/-- A prescribed functional on the span can be obtained by pairing the
difference with a covector exactly when it vanishes on the diagonal. -/
theorem readingFeasible (L : Submodule ℝ (E × E)) (y : Module.Dual ℝ L) :
    (∃ f : Module.Dual ℝ E, ∀ x : L, f (x.val.2 - x.val.1) = y x) ↔
    ∀ x : L, x.val.2 = x.val.1 → y x = 0 := by
  have h : y ∈ LinearMap.range (difference L).dualMap ↔
      ∀ x : L, x.val.2 = x.val.1 → y x = 0 := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    simp only [LinearMap.mem_ker, difference_apply, sub_eq_zero]
  exact (show _ ↔ y ∈ LinearMap.range (difference L).dualMap from
    ⟨fun ⟨f, hf⟩ => ⟨f, LinearMap.ext hf⟩,
     fun ⟨f, hf⟩ => ⟨f, LinearMap.congr_fun hf⟩⟩).trans h

/-- No diagonal direction in the span is equivalent to joint surjectivity. -/
theorem jointSurjective (L : Submodule ℝ (E × E)) :
    Function.Surjective (difference L).dualMap ↔
    ∀ a : E, (a, a) ∈ L → a = 0 := by
  rw [LinearMap.dualMap_surjective_iff, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  constructor
  · intro h a ha
    exact congrArg (fun x : L => x.val.1) (h ⟨(a, a), ha⟩ (sub_self a))
  · intro h x hx
    have eq := sub_eq_zero.mp ((difference_apply x).symm.trans hx)
    have z := h x.val.1 (by nth_rw 2 [← eq]; exact x.property)
    exact Subtype.ext (Prod.ext z (eq.trans z))

/-- When a nondegenerate pairing identifies moment matrices with linear
forms, the finite test can use the moment differences themselves. -/
theorem finiteDifferences {ι : Type*} [Finite ι] (A B : ι → E)
    (pair : E →ₗ[ℝ] Module.Dual ℝ E) (hinj : Function.Injective pair) :
    Function.Surjective (LinearMap.pi (fun i => pair (B i - A i))) ↔
    LinearIndependent ℝ (fun i => B i - A i) := by
  rw [readingsSurjective]
  exact ⟨LinearIndependent.of_comp pair,
    fun h => h.map' pair (LinearMap.ker_eq_bot.mpr hinj)⟩

/-- With a surjective pairing, the simultaneous lift can be chosen linearly
on the entire dual of the span. No finite list of charges is needed. -/
theorem jointSection (L : Submodule ℝ (E × E))
    (pair : E →ₗ[ℝ] Module.Dual ℝ E) (onto : Function.Surjective pair)
    (diag : ∀ a : E, (a, a) ∈ L → a = 0) :
    ∃ s : Module.Dual ℝ L →ₗ[ℝ] E,
      ∀ y (x : L), pair (s y) (x.val.2 - x.val.1) = y x := by
  have h := ((jointSurjective L).mpr diag).comp onto
  obtain ⟨s, hs⟩ := ((difference L).dualMap.comp pair).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  exact ⟨s, fun y x => LinearMap.congr_fun (LinearMap.congr_fun hs y) x⟩

/-- For a common normalized variation, only one target functional is
prescribed. Its exact first-order test is weaker than joint surjectivity. -/
theorem commonVariation (L : Submodule ℝ (E × E)) (tr : Module.Dual ℝ E) :
    (∃ f : Module.Dual ℝ E, ∀ x : L,
      f (x.val.2 - x.val.1) = tr x.val.1 + tr x.val.2) ↔
    ∀ a : E, (a, a) ∈ L → tr a = 0 := by
  let y : Module.Dual ℝ L := (tr.comp (LinearMap.fst ℝ E E) +
    tr.comp (LinearMap.snd ℝ E E)).comp L.subtype
  apply (readingFeasible L y).trans
  constructor
  · intro h a ha
    have e : tr a + tr a = 0 := h ⟨(a, a), ha⟩ rfl
    rwa [← two_mul, mul_eq_zero, or_iff_right two_ne_zero] at e
  · intro h x hx
    have z := h x.val.1 (by nth_rw 2 [← hx]; exact x.property)
    change tr x.val.1 + tr x.val.2 = 0
    rw [hx, z, add_zero]

/-- A common exact decrease is impossible in the presence of any witness
in the moment span whose positive base reading cannot decrease. In the
matrix problem a nonzero positive semidefinite diagonal pair is such a
witness, by the matrix inequality G + G⁻¹ ≥ 2 I. -/
theorem commonObstruction {ι : Type*} (m : ι → E × E)
    (base energy : Module.Dual ℝ (E × E)) {u : ℝ}
    (shared : ∀ i, energy (m i) = u * base (m i))
    {x : E × E} (mem : x ∈ Submodule.span ℝ (Set.range m))
    (pos : 0 < base x) (floor : base x ≤ energy x) :
    1 ≤ u := by
  have eq : Set.EqOn energy (u • base) (Set.range m) := by
    rintro _ ⟨i, rfl⟩
    exact shared i
  have atX : energy x = u * base x :=
    LinearMap.eqOn_span (f := energy) (g := u • base) eq mem
  exact (mul_le_mul_iff_left₀ pos).mp (by rw [one_mul, ← atX]; exact floor)

end RotationFloorChargeFamily
