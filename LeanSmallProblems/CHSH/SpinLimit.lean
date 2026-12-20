module

public import LeanSmallProblems.CHSH.SpinClassification
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Inner product limits of varying real strategy spaces

Only eventual boundedness along the ultrafilter matters. The quotient
uses the null space of the limiting form. Symmetric operators descend
by testing their matrix elements on arbitrary representatives.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter SeparationQuotient
namespace CHSH.Quantum.Limit

variable {ι : Type*} (U : Ultrafilter ι) (H : ι → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

def bounded : Submodule ℝ ((i : ι) → H i) where
  carrier := {x | ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), ‖x i‖ ≤ C}
  zero_mem' := ⟨0, Eventually.of_forall fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    filter_upwards [ha, hb] with i hi hj
    exact (norm_add_le _ _).trans (add_le_add hi hj)
  smul_mem' := by
    rintro r x ⟨a, ha⟩
    refine ⟨‖r‖ * a, ?_⟩
    filter_upwards [ha] with i hi
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left hi (norm_nonneg r)

abbrev Seq := ↥(bounded U H)

variable {U H}

lemma scalar_limit {f : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in (U : Filter ι), |f i| ≤ C) :
    Tendsto f (U : Filter ι) (𝓝 (limUnder (U : Filter ι) f)) := by
  have hm : Set.Icc (-C) C ∈ U.map f := by
    rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
    exact h.mono fun i hi => abs_le.mp hi
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) hm
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x, hx⟩

def ip (x y : Seq U H) : ℝ :=
  limUnder (U : Filter ι) (fun i => ⟪x.val i, y.val i⟫)

lemma tend (x y : Seq U H) :
    Tendsto (fun i => ⟪x.val i, y.val i⟫) (U : Filter ι) (𝓝 (ip x y)) := by
  obtain ⟨a, ha⟩ := x.property
  obtain ⟨b, hb⟩ := y.property
  apply scalar_limit (C := a * b)
  filter_upwards [ha, hb] with i hi hj
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi))

variable (U H)

@[instance_reducible] def core : PreInnerProductSpace.Core ℝ (Seq U H) where
  inner := ip
  conj_inner_symm := by
    intro x y
    change ip y x = ip x y
    exact tendsto_nhds_unique ((tend y x).congr' (Eventually.of_forall
      fun i => real_inner_comm _ _)) (tend x y)
  re_inner_nonneg := fun x => ge_of_tendsto (tend x x)
    (Eventually.of_forall fun _ => real_inner_self_nonneg)
  add_left := fun x y z => tendsto_nhds_unique (tend (x + y) z)
    (((tend x z).add (tend y z)).congr' (Eventually.of_forall fun i =>
      (inner_add_left (𝕜 := ℝ) (x.val i) (y.val i) (z.val i)).symm))
  smul_left := fun x y r => tendsto_nhds_unique (tend (r • x) y)
    (((tend x y).const_mul r).congr' (Eventually.of_forall fun i =>
      (real_inner_smul_left _ _ _).symm))

scoped instance seqNorm : SeminormedAddCommGroup (Seq U H) :=
  letI := core U H
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

scoped instance seqIP : InnerProductSpace ℝ (Seq U H) := InnerProductSpace.ofCore (core U H)

scoped instance (priority := high) seqTopology : TopologicalSpace (Seq U H) :=
  (seqNorm U H).toUniformSpace.toTopologicalSpace

scoped instance (priority := high) seqUniform : UniformSpace (Seq U H) :=
  (seqNorm U H).toUniformSpace

abbrev Space := SeparationQuotient (Seq U H)

variable {U H}

lemma inner_lim (x y : Seq U H) :
    Tendsto (fun i => ⟪x.val i, y.val i⟫) (U : Filter ι) (𝓝 ⟪mk x, mk y⟫) :=
  tend x y

lemma eventual {x y : Seq U H} (h : ∀ᶠ i in (U : Filter ι), x.val i = y.val i) :
    mk x = mk y := by
  apply ext_inner_left ℝ
  intro z
  obtain ⟨v, rfl⟩ := surjective_mk z
  exact tendsto_nhds_unique ((inner_lim v x).congr'
    (h.mono fun i e => congrArg (inner ℝ (v.val i)) e)) (inner_lim v y)

structure Family (U : Ultrafilter ι) (H : ι → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] where
  T : ∀ i, Op (H i)
  sym : ∀ i, (T i).IsSymmetric
  maps : ∀ x : Seq U H, (fun i => T i (x.val i)) ∈ bounded U H

namespace Family
local notation "πq" => SeparationQuotient.mk

def act (T : Family U H) (x : Seq U H) : Seq U H := ⟨_, T.maps x⟩

lemma exchange (T : Family U H) (x y : Seq U H) :
    ⟪πq (T.act x), πq y⟫ = ⟪πq x, πq (T.act y)⟫ :=
  tendsto_nhds_unique ((inner_lim (T.act x) y).congr'
    (Eventually.of_forall fun i => T.sym i (x.val i) (y.val i))) (inner_lim x (T.act y))

def descend (T : Family U H) (v : Space U H) := πq (T.act (surjective_mk v).choose)

lemma descend_mk (T : Family U H) (x : Seq U H) : T.descend (πq x) = πq (T.act x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z, rfl⟩ := surjective_mk y
  rw [descend, exchange, exchange, (surjective_mk (πq x)).choose_spec]

def op (T : Family U H) : Op (Space U H) where
  toFun := T.descend
  map_add' := by
    intro v w
    obtain ⟨x, rfl⟩ := surjective_mk v
    obtain ⟨y, rfl⟩ := surjective_mk w
    rw [← mk_add, descend_mk, descend_mk, descend_mk, ← mk_add]
    exact eventual (Eventually.of_forall fun i => map_add (T.T i) (x.val i) (y.val i))
  map_smul' := by
    intro r v
    obtain ⟨x, rfl⟩ := surjective_mk v
    rw [RingHom.id_apply, ← mk_smul, descend_mk, descend_mk, ← mk_smul]
    exact eventual (Eventually.of_forall fun i => map_smul (T.T i) r (x.val i))

lemma op_mk (T : Family U H) (x : Seq U H) : T.op (πq x) = πq (T.act x) := T.descend_mk x

lemma symmetric (T : Family U H) : T.op.IsSymmetric := by
  intro v w
  obtain ⟨x, rfl⟩ := surjective_mk v
  obtain ⟨y, rfl⟩ := surjective_mk w
  rw [op_mk, op_mk, exchange]

end Family
end CHSH.Quantum.Limit
