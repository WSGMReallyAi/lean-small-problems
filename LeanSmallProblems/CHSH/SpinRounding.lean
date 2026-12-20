module

public import LeanSmallProblems.CHSH.SpinGlue

/-! # Rounding a nearly covered family to an exactly compressible one -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Round

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : J → E} {x z : E} {h r : ℝ}

lemma bend (hx : ⟪x, x⟫ = 1) (hz : ⟪z, z⟫ = 1) (pos : 0 ≤ ⟪z, x⟫)
    (hh : 0 ≤ h) (fit : q - h ≤ ⟪z, x⟫) :
    ∃ v : E, ⟪v, v⟫ = 1 ∧ 1 / 2 ≤ ⟪v, z⟫ ^ 2 ∧ ‖x - v‖ ≤ √2 * h := by
  by_cases high : q ≤ ⟪z, x⟫
  · refine ⟨x, hx, ?_, by rw [sub_self, norm_zero]; positivity⟩
    rw [real_inner_comm, ← qsq]
    exact pow_le_pow_left₀ qpos.le high _
  let t := ⟪z, x⟫
  let y := x - t • z
  let s := ‖y‖
  have yz : ⟪y, z⟫ = 0 := by
    unfold y
    rw [inner_sub_left, real_inner_smul_left, hz, real_inner_comm z x]
    simp [t]
  have sy : ⟪y, y⟫ = s ^ 2 := real_inner_self_eq_norm_sq _
  have zy : ⟪z, y⟫ = 0 := by rwa [real_inner_comm]
  have xs : x = t • z + y := (add_sub_cancel _ _).symm
  have circle : t ^ 2 + s ^ 2 = 1 := by
    rw [xs, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, hz, yz, zy, sy] at hx
    linarith
  have tq : t < q := lt_of_not_ge high
  have ts : 0 ≤ t := pos
  have sn : 0 ≤ s := norm_nonneg _
  have sq : q < s := by nlinarith [qsq, qpos]
  have sp := qpos.trans sq
  have sum : t + s ≤ 2 * q := by
    apply le_of_sq_le_sq _ (by have := qpos; positivity)
    nlinarith [sq_nonneg (s - t), qsq]
  have st : q - t ≤ h := by change q - h ≤ t at fit; linarith
  let v := q • z + (q / s) • y
  have vz : ⟪v, z⟫ = q := by
    simp only [v, inner_add_left, real_inner_smul_left, hz, yz, mul_one, mul_zero, add_zero]
  have vy : ⟪v, y⟫ = q * s := by
    unfold v
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, zy, sy]
    field_simp
    ring
  have vv : ⟪v, v⟫ = 1 := by
    conv_lhs => rhs; unfold v
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, vz, vy,
      show q / s * (q * s) = q ^ 2 by field_simp]
    linarith [qsq]
  refine ⟨v, vv, by rw [vz, qsq], ?_⟩
  have vx : ⟪v, x⟫ = t * q + q * s := by
    rw [xs, inner_add_right, real_inner_smul_right, vz, vy]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    hx, vv, real_inner_comm v x, vx, mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [qsq, pow_le_pow_left₀ (sub_nonneg.mpr tq.le) st 2,
    pow_le_pow_left₀ (sub_nonneg.mpr sq.le) (show s - q ≤ h by linarith) 2]

lemma normalize (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hx : ⟪x, x⟫ = 1) (hr : r < 1) (close : ‖x - (V.orthogonalProjectionOnto x : E)‖ ≤ r) :
    ∃ y : V, ⟪y, y⟫ = 1 ∧ ‖x - (y : E)‖ ≤ √2 * r ∧
      ∀ z : V, |⟪V.orthogonalProjectionOnto x, z⟫| ≤ |⟪y, z⟫| := by
  let p := V.orthogonalProjectionOnto x
  have le : ‖p‖ ≤ 1 :=
    (V.norm_orthogonalProjectionOnto_apply_le x).trans_eq (Paper.inner_unit.mp hx)
  have dot : ⟪(p : E), x⟫ = ‖p‖ ^ 2 :=
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left p x).symm.trans
      (real_inner_self_eq_norm_sq p)
  have res := pow_le_pow_left₀ (norm_nonneg _) close 2
  change ‖x - (p : E)‖ ^ 2 ≤ r ^ 2 at res
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    hx, real_inner_comm (p : E) x, dot, ← Submodule.coe_inner, real_inner_self_eq_norm_sq] at res
  have hr' := (norm_nonneg _).trans close
  have pos : 0 < ‖p‖ := by nlinarith [norm_nonneg p]
  let y := ‖p‖⁻¹ • p
  have u : ⟪y, y⟫ = 1 := by
    apply Paper.inner_unit.mpr
    unfold y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ pos.ne']
  refine ⟨y, u, ?_, fun z => ?_⟩
  · have yx : ⟪(y : E), x⟫ = ‖p‖ := by
      unfold y
      rw [Submodule.coe_smul_of_tower, real_inner_smul_left, dot]
      field_simp
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hx, real_inner_comm (y : E) x, yx, ← Submodule.coe_inner, u, mul_pow,
      Real.sq_sqrt (by norm_num)]
    nlinarith
  change |⟪p, z⟫| ≤ |⟪‖p‖⁻¹ • p, z⟫|
  rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr pos), le_inv_mul_iff₀ pos]
  exact mul_le_of_le_one_left (abs_nonneg _) le

lemma either_side (hx : ⟪x, x⟫ = 1) (hz : ⟪z, z⟫ = 1)
    (hh : 0 ≤ h) (fit : q - h ≤ |⟪z, x⟫|) :
    ∃ v : E, ⟪v, v⟫ = 1 ∧ 1 / 2 ≤ ⟪v, z⟫ ^ 2 ∧ ‖x - v‖ ≤ √2 * h := by
  rcases le_total 0 ⟪z, x⟫ with p | p
  · exact bend hx hz p hh (by rwa [abs_of_nonneg p] at fit)
  rw [abs_of_nonpos p, ← inner_neg_left] at fit
  simpa only [inner_neg_right, neg_sq] using
    bend hx (neg_unit hz) (by rw [inner_neg_left]; linarith) hh fit

theorem rounding (unit : ∀ i, ⟪n i, n i⟫ = 1) (hh : 0 ≤ h) (hc : Local n h)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V ≤ 3)
    (hr : 0 ≤ r) (hr' : r < 1) (close : ∀ i, ‖n i - (V.orthogonalProjectionOnto (n i) : E)‖ ≤ r) :
    ∃ m : J → E, (∀ i, ‖m i‖ = 1) ∧ Paper.Region m ∧
      ∀ i, ‖n i - m i‖ ≤ √2 * (2 * r + loss h) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl empty =>
    exact ⟨n, fun i => isEmptyElim i, Paper.region_iff.mpr
      ⟨⟨V, inferInstance, dim, fun i => isEmptyElim i⟩, 0, by simp, fun i => isEmptyElim i⟩,
      fun i => isEmptyElim i⟩
  | inr ne =>
    obtain ⟨z, hz, fit⟩ := glue V unit hh hc dim close
    choose y u d inc using fun i => normalize V (unit i) hr' (close i)
    have lo (i) : q - (loss h + r) ≤ |⟪y i, z⟫| := by
      rw [← sub_sub]
      exact (fit i).trans (inc i z)
    obtain ⟨w, hw, good⟩ := Spin.unit_center u hz lo
    have pos : 0 ≤ loss h + r := by unfold loss τ; have := qpos; positivity
    choose m um cap dist using fun i => either_side (u i) hw pos (good i)
    refine ⟨fun i => (m i : E), fun i => Paper.inner_unit.mp (um i), Paper.region_iff.mpr
      ⟨⟨V, inferInstance, dim, fun i => (m i).property⟩, (w : E),
        (Paper.inner_unit.mp hw).le, cap⟩, fun i => ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ (y i : E) _).trans
      ((add_le_add (d i) (dist i)).trans_eq (by ring))

end CHSH.Quantum.Round
