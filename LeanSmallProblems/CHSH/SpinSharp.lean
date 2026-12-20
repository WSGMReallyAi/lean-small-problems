module

public import LeanSmallProblems.CHSH.SpinAudit

/-! # Sharpness of the all-scalar bound for a finite-dimensional span -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Spin

universe u v i
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J I : Type*} {n : J → E} {o : J → I} {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Copy every scalar response to both receivers. Whichever branch the
vector characterization selects, a whole copy must be passive. -/
theorem Strategy.scalar_center [FiniteDimensional ℝ E] (s : Strategy E H o)
    (unit : ∀ j, ⟪n j, n j⟫ = 1) (sc : ∀ j, Scalar (s.B j)) :
    ∃ r : E, ‖r‖ ≤ 1 ∧ ∀ j, |s.table n j| ≤ |⟪n j, r⟫| := by
  let q : Strategy E H (Prod.fst : Bool × J → Bool) :=
    ⟨s.A, fun j => s.B j.2, s.w, s.unit, s.ha, fun j => s.hb j.2,
      fun j => s.ab j.2, fun j k _ => (sc j.2).comm (s.B k.2)⟩
  have single : q.single := ⟨OnePoint.infty, fun j _ => sc j.2⟩
  let m := fun j : Bool × J => n j.2
  obtain ⟨k, r, hr, _, pass⟩ := (Cap.fits_iff _ m (q.table m)).mp
    (q.toFits single (fun j => unit j.2))
  refine ⟨r, hr, fun j => ?_⟩
  by_cases h : k = ↑false
  · exact pass (true, j) (fun e => Bool.false_ne_true (OnePoint.coe_injective (h.symm.trans e)))
  exact pass (false, j) h

variable [FiniteDimensional ℝ (Submodule.span ℝ (Set.range n))]

/-- The all-ones table is feasible when all labels have the same owner. -/
theorem perfect_table (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    Feasible.{u} (fun _ : J => ()) n (fun _ => 1) := by
  let V := Submodule.span ℝ (Set.range n)
  have mem (j) : n j ∈ V := Submodule.subset_span (Set.mem_range_self j)
  apply Global.extend_table V mem
  apply Single.feasible
  apply realize (n := fun j => (⟨n j, mem j⟩ : V)) (fun j => unit j)
  apply (Cap.fits_iff _ _ _).mpr
  exact ⟨↑(), 0, by simp, fun j _ => by simp, fun j h => (h rfl).elim⟩

/-- Any uniform all-scalar approximation to that table forces the
corresponding cap floor, even if it changes the state space and Alice. -/
theorem scalar_lower (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (s : Strategy E H o) (sc : ∀ j, Scalar (s.B j)) {δ : ℝ}
    (err : ∀ j, |1 - s.table n j| ≤ δ) :
    ∃ r : E, ‖r‖ ≤ 1 ∧ ∀ j, 1 - δ ≤ |⟪n j, r⟫| := by
  let V := Submodule.span ℝ (Set.range n)
  have mem (j) : n j ∈ V := Submodule.subset_span (Set.mem_range_self j)
  let m : J → V := fun j => ⟨n j, mem j⟩
  obtain ⟨r, hr, fit⟩ := (s.pull V.subtypeₗᵢ).scalar_center (n := m) (fun j => unit j) sc
  refine ⟨r.val, hr, fun j => le_trans ?_ (fit j)⟩
  change 1 - δ ≤ |s.table n j|
  have h := (le_abs_self _).trans (err j)
  exact le_trans (by linarith : 1 - δ ≤ s.table n j) (le_abs_self _)

omit [FiniteDimensional ℝ (Submodule.span ℝ (Set.range n))] in
/-- Normalize a ball witness, including the degenerate zero-floor case. -/
lemma unit_center [Nonempty J] (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {p : ℝ} {r : E} (hr : ‖r‖ ≤ 1) (fit : ∀ j, p ≤ |⟪n j, r⟫|) :
    ∃ z : E, ⟪z, z⟫ = 1 ∧ ∀ j, p ≤ |⟪z, n j⟫| := by
  by_cases h : r = 0
  · obtain ⟨j⟩ := ‹Nonempty J›
    have hp : p ≤ 0 := by simpa [h] using fit j
    exact ⟨n j, unit j, fun k => hp.trans (abs_nonneg _)⟩
  have pos := norm_pos_iff.mpr h
  refine ⟨‖r‖⁻¹ • r, Paper.inner_unit.mpr ?_, fun j => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ pos.ne']
  rw [real_inner_smul_left, abs_mul, abs_of_pos (by positivity), real_inner_comm (n j)]
  exact (fit j).trans (le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ pos).mpr hr))

/-- Exact all-scalar error threshold. The upper bound keeps Alice and
the state space for any input. The lower bound only needs the all-ones
table, which is feasible by perfect_table. -/
theorem scalar_threshold [Nonempty J] (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {δ : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    (∀ (I : Type i) (o : J → I) (K : Type (max u v)) [NormedAddCommGroup K]
        [InnerProductSpace ℝ K] (s : Strategy E K o),
      ∃ q : Strategy E K o, q.A = s.A ∧ (∀ j, Scalar (q.B j)) ∧
        ∀ j, |s.table n j - q.table n j| ≤ δ) ↔
    ∃ z : E, ⟪z, z⟫ = 1 ∧ ∀ j, 1 - δ ≤ |⟪z, n j⟫| := by
  constructor
  · intro h
    let o : J → ULift.{i} Unit := fun _ => ⟨()⟩
    have h₁ := Paper.relabel (o' := o) (Paper.feasible_iff.mpr (perfect_table unit))
      id (fun _ _ => iff_of_true rfl rfl)
    obtain ⟨K, g, sp, s, eq⟩ := Paper.feasible_iff.mp (Paper.raiseSpace.{u, u, v} h₁)
    obtain ⟨q, _, sc, err⟩ := h (ULift.{i} Unit) o K s
    change s.table n = fun _ => 1 at eq
    rw [eq] at err
    obtain ⟨r, hr, fit⟩ := scalar_lower unit q sc err
    exact unit_center unit hr fit
  · rintro ⟨z, hz, fit⟩ _ _ _ _ _ s
    obtain ⟨q, eq, sc, _, err⟩ := s.scalar_approx unit hz (sub_nonneg.mpr hi)
      (sub_le_self _ lo) fit
    exact ⟨q, eq, sc, by simpa only [sub_sub_cancel] using err⟩

end CHSH.Quantum.Spin
