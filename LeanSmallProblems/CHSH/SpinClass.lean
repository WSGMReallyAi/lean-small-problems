module

public import LeanSmallProblems.CHSH.SpinMix
public import LeanSmallProblems.CHSH.TensorGap

/-!
# A two-receiver test for universal compression in at most three dimensions

Duplicating the family and interchanging two active owners forces a cap
in every finite dimension. The converse in dimension at most three uses
the weighted operator bound, compactness, and the explicit Bell realization.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open OnePoint Module
namespace CHSH.Quantum.Spin
universe u

variable {J I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Covered (n : J → E) : Prop :=
  ∃ z : E, ‖z‖ ≤ 1 ∧ ∀ j, 1 / 2 ≤ ⟪n j, z⟫ ^ 2

def Doubled (n : J → E) : Prop :=
  ∀ t : Bool × J → ℝ, Feasible.{0} Prod.fst (fun p => n p.2) t →
    Single Prod.fst (fun p => n p.2) t

variable [FiniteDimensional ℝ E] {o : J → I} {n : J → E} {t : J → ℝ}

theorem force_cap (unit : ∀ j, ⟪n j, n j⟫ = 1) (h : Doubled n) : Covered n := by
  obtain ⟨x, p, hx, hp, hp', low, opt⟩ := best n
  suffices 1 / 2 ≤ p ^ 2 by
    refine ⟨x, hx, fun j => this.trans ?_⟩
    simpa only [sq_abs] using pow_le_pow_left₀ hp (low j) 2
  by_contra! lo
  obtain ⟨a, b, ha, ha', hb, hb', eq, hi⟩ := improve hp lo
  let r := a • x
  have norm : ‖r‖ ≤ a := by
    rw [show r = a • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha hx
  have lower (j : J) : a * p ≤ |⟪n j, r⟫| := by
    unfold r
    rw [real_inner_smul_right, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (low j) ha
  let w := fun k : Bool => fun j : Bool × J => if j.1 = k then b else a * p
  have ok (k : Bool) : Feasible.{0} Prod.fst (fun j : Bool × J => n j.2) (w k) := by
    apply Single.feasible
    apply realize (fun j => unit j.2)
    apply (Cap.fits_iff _ _ _).mpr
    refine ⟨↑k, r, norm.trans ha', fun j e => ?_, fun j ne => ?_⟩
    · have lhs := pow_le_pow_left₀ (mul_nonneg ha hp) (lower j.2) 2
      rw [sq_abs] at lhs
      rw [show w k j = b from ite_eq_left (OnePoint.coe_injective e).symm]
      linarith only [eq, lhs, pow_le_pow_left₀ (norm_nonneg _) norm 2]
    rw [show w k j = a * p from ite_eq_right (fun g => ne (congrArg OnePoint.some g.symm)),
      abs_of_nonneg (mul_nonneg ha hp)]
    exact lower _
  have mid := h _ (midpoint (ok true) (ok false))
  obtain ⟨k, y, hy, _, pass⟩ := (Cap.fits_iff _ _ _).mp
    ((single_iff (fun j : Bool × J => unit j.2)).mp mid)
  have other : ∃ i : Bool, k ≠ ↑i := by
    by_cases g : k = ↑true
    · exact ⟨false, by simp [g]⟩
    exact ⟨true, g⟩
  obtain ⟨i, ne⟩ := other
  have ub := mul_le_of_le_one_right ha hp'
  have le := opt y ((b + a * p) / 2) hy (by positivity) (by linarith) (fun j => by
    have l := pass (i, j) ne
    have e : w true (i, j) + w false (i, j) = b + a * p := by
      simp only [w]
      split <;> simp_all [add_comm]
    simp only [e] at l
    exact (le_abs_self _).trans l)
  linarith

omit [FiniteDimensional ℝ E] in
def pad : E →ₗᵢ[ℝ] Next E where
  toFun x := WithLp.toLp 2 (0, x)
  map_add' := by intros; apply extSum <;> simp
  map_smul' := by intros; apply extSum <;> simp
  norm_map' := fun x => WithLp.norm_toLp_snd 2 ℝ E x

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [FiniteDimensional ℝ E] in
def Strategy.pull (s : Strategy V H o) (f : E →ₗᵢ[ℝ] V) : Strategy E H o where
  A := s.A.comp f.toLinearMap
  B := s.B
  w := s.w
  unit := s.unit
  ha := ⟨fun x => s.ha.sym _, fun x y v => by
    rw [← f.inner_map_map]; exact s.ha.anti (f x) (f y) v⟩
  hb := s.hb
  ab := fun j x => s.ab j (f x)
  bc := s.bc

omit [FiniteDimensional ℝ E] in
lemma Single.pull (f : E →ₗᵢ[ℝ] V) (h : Single o (fun j => f (n j)) t) : Single o n t := by
  obtain ⟨K, g, sp, fd, s, sm, v⟩ := h
  exact ⟨K, g, sp, fd, s.pull f, sm, v⟩

omit [FiniteDimensional ℝ E] in
def Strategy.pad (s : Strategy E H o) : Strategy (Next E) (D H) o where
  A := extend s.A
  B := fun j => lift (s.B j)
  w := (√2)⁻¹ • pair s.w s.w
  unit := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num), dot, fst, snd, s.unit]
    norm_num
  ha := extend_clifford s.ha
  hb := fun j => lift_obs (s.hb j)
  ab := by
    intro j x v
    apply extD <;> simp [extend_apply, lift_apply, s.ab j x.snd _]
  bc := fun i j h => lift_commute (s.bc i j h)

omit [FiniteDimensional ℝ E] in
lemma Feasible.pad (h : Feasible.{u} o n t) :
    Feasible.{u} o (fun j => Spin.pad (n j)) t := by
  obtain ⟨K, g, sp, s, rfl⟩ := h
  refine ⟨D K, inferInstance, inferInstance, s.pad, funext fun j => ?_⟩
  simp only [Strategy.table, Strategy.pad, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [dot]
  change (2:ℝ)⁻¹ * (⟪(0:ℝ) • s.w + s.A (n j) s.w, s.B j s.w⟫ +
    ⟪s.A (n j) s.w - (0:ℝ) • s.w, s.B j s.w⟫) = _
  rw [zero_smul, zero_add, sub_zero]
  ring


omit [FiniteDimensional ℝ E] in
lemma Covered.normalize [Nonempty J] (h : Covered n) :
    ∃ z : E, ‖z‖ = 1 ∧ ∀ j, 1 / 2 ≤ ⟪n j, z⟫ ^ 2 := by
  obtain ⟨x, hx, g⟩ := h
  have pos : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro e
    have bad := g (Classical.arbitrary J)
    rw [e, inner_zero_right] at bad
    norm_num at bad
  refine ⟨‖x‖⁻¹ • x, ?_, fun j => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ pos.ne']
  rw [real_inner_smul_right, mul_pow, inv_pow, le_inv_mul_iff₀ (by positivity)]
  nlinarith [g j]

lemma padded (d : ℕ) (dim : finrank ℝ E + d = 3) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (cap : Covered n) (feas : Feasible.{u} o n t) : Single o n t := by
  induction d generalizing E with
  | zero =>
    rw [add_zero] at dim
    cases isEmpty_or_nonempty J with
    | inl h => exact realize unit ⟨∞, 0, by simp, fun j => isEmptyElim j⟩
    | inr h =>
      obtain ⟨z, hz, fit⟩ := cap.normalize
      exact compress dim unit hz fit feas
  | succ d ih =>
    apply Single.pull pad
    refine ih ?_ (fun j => (pad.inner_map_map _ _).trans (unit j)) ?_ feas.pad
    · rw [dim_next]; omega
    obtain ⟨z, hz, fit⟩ := cap
    exact ⟨pad z, by rwa [pad.norm_map], fun j =>
      (fit j).trans_eq (congrArg (fun r : ℝ => r ^ 2) (pad.inner_map_map (n j) z)).symm⟩

/-- The span used by the tested directions may be smaller than the ambient space. -/
theorem compress_span (V : Submodule ℝ E) (mem : ∀ j, n j ∈ V)
    (dim : finrank ℝ V ≤ 3) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (cap : Covered n) (feas : Feasible.{u} o n t) : Single o n t := by
  let m := fun j => (⟨n j, mem j⟩ : V)
  obtain ⟨z, hz, fit⟩ := cap
  have cover : Covered m := by
    refine ⟨V.orthogonalProjectionOnto z,
      (V.norm_orthogonalProjectionOnto_apply_le z).trans hz, fun j => ?_⟩
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact fit j
  obtain ⟨L, g, sp, s, rfl⟩ := feas
  have h : Feasible.{u} o m (s.table n) :=
    ⟨L, g, sp, s.pull V.subtypeₗᵢ, rfl⟩
  have h' := padded (n := m) (3 - finrank ℝ V) (by omega) (fun j => unit j) cover h
  obtain ⟨k, x, hx, hw⟩ := (single_iff (n := m) (fun j => unit j)).mp h'
  exact realize unit ⟨k, x.val, hx, hw⟩

/-- Duplicating every axis once tests the cap exactly in the range of the
compression theorem. No bound on the number of axes is required. -/
theorem doubled_iff (V : Submodule ℝ E) (mem : ∀ j, n j ∈ V)
    (dim : finrank ℝ V ≤ 3) (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    Doubled n ↔ Covered n :=
  ⟨force_cap unit, fun h _ =>
    compress_span V (n := fun p : Bool × J => n p.2) (fun p => mem p.2) dim
      (fun p => unit p.2) (by obtain ⟨z, hz, g⟩ := h; exact ⟨z, hz, fun p => g p.2⟩)⟩

/-- An arbitrary reassignment of labels to owners, with arbitrary repetitions. -/
theorem universal {L : Type*} (V : Submodule ℝ E) (mem : ∀ j, n j ∈ V)
    (dim : finrank ℝ V ≤ 3) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (h : Doubled n) (f : L → J) (owner : L → I) (v : L → ℝ)
    (feas : Feasible.{u} owner (n ∘ f) v) : Single owner (n ∘ f) v := by
  obtain ⟨z, hz, g⟩ := force_cap unit h
  exact compress_span V (fun i => mem (f i)) dim (fun i => unit (f i))
    ⟨z, hz, fun i => g (f i)⟩ feas

set_option synthInstance.maxSize 4096 in
/-- The explicit four-axis table violates physical single-owner realizability. -/
theorem four :
    Covered Spin.n ∧ Feasible.{0} Prod.fst Spin.n (fun _ => value) ∧
      ¬ Single Prod.fst Spin.n (fun _ => value) := by
  let s : Strategy Axis State (Prod.fst : Label → Bool) :=
    ⟨A, B, psi, psi_unit, cl, B_obs, AB, BC⟩
  exact ⟨⟨center, center_unit.le, cap_center⟩,
    ⟨State, inferInstance, inferInstance, s, funext score⟩,
    fun h => exclude value_gap ((single_iff n_unit).mp h)⟩

end CHSH.Quantum.Spin
