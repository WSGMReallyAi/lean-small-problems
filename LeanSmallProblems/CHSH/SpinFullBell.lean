module

public import LeanSmallProblems.CHSH.SpinExtension

/-! # A commuting Bell pair on an arbitrary real direction space

Use the same finite-subspace ultrafilter for the left and right actions.
The index set depends only on the directions, never on labels or owners.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter SeparationQuotient
namespace CHSH.Quantum.Limit
open Spin

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev sectionSpan (i : Finset E) := Submodule.span ℝ (i : Set E)

private abbrev EmptyData (E : Type*) (K : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] :=
  Partial (id : Empty → Empty) (fun _ => (0 : E)) (fun _ => 0) (fun _ _ => False) K

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private def part (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] Op K) (w : K) (hw : ⟪w, w⟫ = 1) (ha : Rank.Clifford A) :
    EmptyData E K :=
  start V (fun _ => V.zero_mem)
    ⟨A, fun j => j.elim, w, hw, ha, fun j => j.elim,
      fun j => j.elim, fun j => j.elim⟩
    (funext fun j => j.elim) (fun j => j.elim)

private lemma hitPart (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] Op K) (w : K) (hw : ⟪w, w⟫ = 1) (ha : Rank.Clifford A)
    (x : E) (hx : x ∈ V) : (part V A w hw ha).R x = 0 :=
  sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr hx).symm

theorem fullBell (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K),
      Nonempty (Bell E K) := by
  classical
  let fd (i : Finset E) : FiniteDimensional ℝ (sectionSpan i) :=
    FiniteDimensional.span_of_finite ℝ i.finite_toSet
  have ex (i : Finset E) : ∃ (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H), Nonempty (Bell (sectionSpan i) H) := by
    obtain ⟨H, g, sp, _, b⟩ := hasBell (sectionSpan i)
    exact ⟨H, g, sp, b⟩
  choose H g sp bell using ex
  let s := fun i => Classical.choice (bell i)
  let p := fun i => part (sectionSpan i) (s i).A (s i).w (s i).unit (s i).ha
  let q := fun i => part (sectionSpan i) (s i).C (s i).w (s i).unit (s i).hc
  let U := Ultrafilter.of (atTop : Filter (Finset E))
  have hit (x : E) : ∀ᶠ i in (U : Filter (Finset E)), x ∈ sectionSpan i := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ({x} : Finset E)] with i hi
    exact Submodule.subset_span (hi (Finset.mem_singleton_self _))
  have hp (x : E) : ∀ᶠ i in (U : Filter (Finset E)), (p i).R x = 0 :=
    (hit x).mono fun i hi => hitPart _ (s i).A (s i).w (s i).unit (s i).ha x hi
  have hq (x : E) : ∀ᶠ i in (U : Filter (Finset E)), (q i).R x = 0 :=
    (hit x).mono fun i hi => hitPart _ (s i).C (s i).w (s i).unit (s i).hc x hi
  refine ⟨Space U H, inferInstance, inferInstance,
    ⟨spin p hp, spin q hq, mk (vec p U), (strategy p hp).ha, (strategy q hq).ha,
      ?_, (strategy p hp).unit, ?_, ?_⟩⟩
  · intro x y v
    obtain ⟨z, rfl⟩ := surjective_mk v
    simp only [spin, LinearMap.coe_mk, AddHom.coe_mk, Family.op_mk]
    exact eventual (Eventually.of_forall fun i => (s i).ac
      ((sectionSpan i).orthogonalProjectionOnto x)
      ((sectionSpan i).orthogonalProjectionOnto y) (z.val i))
  · intro x
    simp only [spin, LinearMap.coe_mk, AddHom.coe_mk, Family.op_mk]
    exact eventual (Eventually.of_forall fun i =>
      (s i).same ((sectionSpan i).orthogonalProjectionOnto x))
  · intro x
    simp only [spin, LinearMap.coe_mk, AddHom.coe_mk, Family.op_mk]
    exact tendsto_nhds_unique ((inner_lim _ _).congr (fun i =>
      (s i).mean ((sectionSpan i).orthogonalProjectionOnto x))) tendsto_const_nhds

end CHSH.Quantum.Limit
