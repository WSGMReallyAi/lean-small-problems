module

public import LeanSmallProblems.CHSH.SpinPartial

/-! # Extension to the entire direction space by a limit of partial strategies -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter SeparationQuotient
namespace CHSH.Quantum.Limit
open Spin

universe u
variable {J I : Type*} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {o : J → I} {n : J → E} {t : J → ℝ} {b : J → ℝ → Prop}
    {ι : Type*} {U : Ultrafilter ι}
    {H : ι → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

variable (s : ∀ i, Partial o n t b (H i))
    (hit : ∀ x, ∀ᶠ i in (U : Filter ι), (s i).R x = 0)

def alice (x : E) (hit : ∀ x, ∀ᶠ i in (U : Filter ι), (s i).R x = 0) : Family U H where
  T i := (s i).A x
  sym i := (s i).sym x
  maps := by
    rintro v
    obtain ⟨C, hc⟩ := v.property
    refine ⟨‖x‖ * |C|, ?_⟩
    filter_upwards [hc, hit x] with i hv he
    have a := (s i).anti x x (v.val i)
    rw [he, inner_zero_left, sub_zero, mul_smul, ← two_smul ℝ] at a
    have e := smul_right_injective (H i) (by norm_num : (2:ℝ) ≠ 0) a
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← real_inner_self_eq_norm_sq, (s i).sym x, e, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hv.trans (le_abs_self _)) 2) (sq_nonneg _)

def reply (U : Ultrafilter ι) (j : J) : Family U H where
  T i := (s i).B j
  sym i := ((s i).hb j).symm
  maps := by
    intro v
    obtain ⟨C, hc⟩ := v.property
    refine ⟨C, ?_⟩
    filter_upwards [hc] with i hv
    have h := ((s i).hb j).bound (v.val i)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (le_of_sq_le_sq h (norm_nonneg _)).trans hv

include hit in
lemma reach (x y : E) :
    ∀ᶠ i in (U : Filter ι), ⟪(s i).R x, (s i).R y⟫ = 0 :=
  (hit x).mono fun i hi => by rw [hi, inner_zero_left]

def spin (hit : ∀ x, ∀ᶠ i in (U : Filter ι), (s i).R x = 0) :
    E →ₗ[ℝ] Op (Space U H) where
  toFun x := (alice s x hit).op
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := surjective_mk z
    rw [LinearMap.add_apply, Family.op_mk, Family.op_mk, Family.op_mk, ← mk_add]
    exact eventual (Eventually.of_forall fun i => by
      change (s i).A (x+y) (v.val i) = (s i).A x (v.val i) + (s i).A y (v.val i)
      rw [map_add, LinearMap.add_apply])
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := surjective_mk z
    rw [RingHom.id_apply, LinearMap.smul_apply, Family.op_mk, Family.op_mk, ← mk_smul]
    exact eventual (Eventually.of_forall fun i => by
      change (s i).A (a • x) (v.val i) = a • (s i).A x (v.val i)
      rw [map_smul, LinearMap.smul_apply])

def vec (U : Ultrafilter ι) : Seq U H :=
  ⟨fun i => (s i).w, 1, Eventually.of_forall fun i => by
    have h := (s i).unit
    rw [real_inner_self_eq_norm_sq] at h
    exact le_of_sq_le_sq (by rw [h, one_pow]) zero_le_one⟩

def strategy (hit : ∀ x, ∀ᶠ i in (U : Filter ι), (s i).R x = 0) : Strategy E (Space U H) o where
  A := spin s hit
  B j := (reply s U j).op
  w := mk (vec s U)
  unit := tendsto_nhds_unique ((inner_lim (vec s U) (vec s U)).congr
    (fun i => (s i).unit)) tendsto_const_nhds
  ha := by
    refine ⟨fun x => (alice s x hit).symmetric, ?_⟩
    intro x y z
    obtain ⟨v, rfl⟩ := surjective_mk z
    simp only [spin, LinearMap.coe_mk, AddHom.coe_mk, Family.op_mk, ← mk_add, ← mk_smul]
    apply eventual
    filter_upwards [reach s hit x y] with i he
    have h := (s i).anti x y (v.val i)
    rw [he, sub_zero] at h
    exact h
  hb := by
    intro j
    refine ⟨(reply s U j).symmetric, fun z => ?_⟩
    obtain ⟨v, rfl⟩ := surjective_mk z
    rw [Family.op_mk]
    exact le_of_tendsto_of_tendsto (inner_lim _ _) (inner_lim v v)
      (Eventually.of_forall fun i => ((s i).hb j).bound (v.val i))
  ab := by
    intro j x z
    obtain ⟨v, rfl⟩ := surjective_mk z
    simp only [spin, LinearMap.coe_mk, AddHom.coe_mk, Family.op_mk]
    exact eventual (Eventually.of_forall fun i => (s i).ab j x (v.val i))
  bc := by
    intro j k h z
    obtain ⟨v, rfl⟩ := surjective_mk z
    simp only [Family.op_mk]
    exact eventual (Eventually.of_forall fun i => (s i).bc j k h (v.val i))

include hit in
lemma values : (strategy s hit).table n = t := by
  ext j
  simp only [Strategy.table, strategy, spin, LinearMap.coe_mk, AddHom.coe_mk, Family.op_mk]
  exact tendsto_nhds_unique ((inner_lim _ _).congr (fun i => (s i).val j)) tendsto_const_nhds

include hit in
lemma preserve (j : J) (c : ℝ) (h : b j c) (v : Space U H) :
    (strategy s hit).B j v = c • v := by
  obtain ⟨x, rfl⟩ := surjective_mk v
  change (reply s U j).op (mk x) = _
  rw [Family.op_mk, ← mk_smul]
  exact eventual (Eventually.of_forall fun i => (s i).scal j c h (x.val i))

theorem extend {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (p : Partial o n t b K) :
    ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℝ L)
      (r : Strategy E L o), r.table n = t ∧ ∀ j c, b j c → ∀ x, r.B j x = c • x := by
  classical
  choose H g sp s hs using p.approximate
  let U := Ultrafilter.of (atTop : Filter (Finset E))
  have hit (x : E) : ∀ᶠ i in (U : Filter (Finset E)), (s i).R x = 0 := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ({x} : Finset E)] with i hi
    exact hs i x (hi (Finset.mem_singleton_self _))
  exact ⟨Space U H, inferInstance, inferInstance, strategy s hit, values s hit, preserve s hit⟩

end CHSH.Quantum.Limit
