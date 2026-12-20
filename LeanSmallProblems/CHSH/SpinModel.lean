module

public import LeanSmallProblems.CHSH.SpinResponse

/-! # From a single branch to a physical commuting strategy, and back -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open OnePoint InnerProductSpace
namespace CHSH.Quantum.Spin
universe u

variable {J I E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Strategy (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (o : J → I) where
  A : E →ₗ[ℝ] Op H
  B : J → Op H
  w : H
  unit : ⟪w, w⟫ = 1
  ha : Rank.Clifford A
  hb : ∀ j, Observable (B j)
  ab : ∀ j x, Function.Commute (A x) (B j)
  bc : ∀ i j, o i ≠ o j → Function.Commute (B i) (B j)

variable {o : J → I}

def Strategy.table (s : Strategy E H o) (n : J → E) (j : J) :=
  ⟪s.A (n j) s.w, s.B j s.w⟫

def Scalar (T : Op H) := ∃ c : ℝ, |c| ≤ 1 ∧ ∀ x, T x = c • x

def Strategy.single (s : Strategy E H o) :=
  ∃ k : OnePoint I, ∀ j, k ≠ ↑(o j) → Scalar (s.B j)

def Feasible (o : J → I) (n : J → E) (t : J → ℝ) :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (s : Strategy E H o), s.table n = t

def Single (o : J → I) (n : J → E) (t : J → ℝ) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : FiniteDimensional ℝ H) (s : Strategy E H o), s.single ∧ s.table n = t

lemma Scalar.comm {T : Op H} (e : Scalar T) (U : Op H) : Function.Commute T U := by
  obtain ⟨c, _, f⟩ := e
  intro x
  rw [f, f, map_smul]

lemma scalar_response (w x : H) {t : ℝ} (h : |t| ≤ |⟪x, w⟫|) :
    ∃ T : Op H, Scalar T ∧ Observable T ∧ ⟪x, T w⟫ = t := by
  have aux : ∃ c : ℝ, |c| ≤ 1 ∧ c * ⟪x, w⟫ = t := by
    by_cases e : ⟪x, w⟫ = 0
    · rw [e, abs_zero] at h
      exact ⟨0, by simp, by simp [abs_nonpos_iff.mp h]⟩
    exact ⟨t / ⟪x, w⟫, by rw [abs_div, div_le_iff₀ (abs_pos.mpr e), one_mul]; exact h,
      div_mul_cancel₀ _ e⟩
  obtain ⟨c, hc, eq⟩ := aux
  refine ⟨c • LinearMap.id, ⟨c, hc, fun _ => rfl⟩, ⟨fun u v => ?_, fun v => ?_⟩, ?_⟩
  · simp [real_inner_smul_left, real_inner_smul_right]
  · change ⟪c • v, c • v⟫ ≤ _
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
    have b := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs, one_pow] at b
    exact mul_le_of_le_one_left real_inner_self_nonneg b
  change ⟪x, c • w⟫ = _
  rwa [real_inner_smul_right]

variable {n : J → E} {t : J → ℝ}

/-- A Bell pair on any direction space implements the entire branch. -/
theorem Bell.realize (s : Bell E H) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (fit : Cap.Fits o n (fun j => t j ^ 2)) :
    ∃ q : Strategy E H o, q.single ∧ q.table n = t := by
  obtain ⟨k, r, hr, act, pass⟩ := (Cap.fits_iff o n t).mp fit
  have p : ⟪r, r⟫ ≤ 1 := by rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg r]
  obtain ⟨a, b, h, e⟩ := params p
  let w := s.state r a b
  have ex (j : J) : ∃ T : Op H, Observable T ∧ (∀ v, Function.Commute (s.A v) T) ∧
      (k ≠ ↑(o j) → Scalar T) ∧ ⟪s.A (n j) w, T w⟫ = t j := by
    by_cases hj : k = ↑(o j)
    · have bound : t j ^ 2 ≤ ⟪Bell.corr r (n j) a b, Bell.corr r (n j) a b⟫ := by
        rw [Bell.corr_norm _ _ (unit j) h e]
        linarith [act j hj]
      obtain ⟨v, hv, val⟩ := respond _ bound
      exact ⟨s.C v, cliff_obs s.hc hv, fun u => s.ac u v, fun ne => (ne hj).elim,
        (s.active_value _ _ _ _ _).trans val⟩
    have bound : |t j| ≤ |⟪s.A (n j) w, w⟫| := by
      unfold w
      rw [s.scalar_value r _ h]
      exact pass j hj
    obtain ⟨T, ht, ht', val⟩ := scalar_response _ _ bound
    exact ⟨T, ht', fun u => (ht.comm _).symm, fun _ => ht, val⟩
  choose B hb ab scal val using ex
  have bc (i j : J) (ne : o i ≠ o j) : Function.Commute (B i) (B j) := by
    by_cases hi : k = ↑(o i)
    · exact ((scal j (fun hj => ne (OnePoint.coe_injective (hi.symm.trans hj)))).comm _).symm
    exact (scal i hi).comm _
  exact ⟨⟨s.A, B, w, s.norm_state r e, s.ha, hb, ab, bc⟩,
    ⟨k, scal⟩, funext val⟩

theorem realize [FiniteDimensional ℝ E] (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (fit : Cap.Fits o n (fun j => t j ^ 2)) : Single o n t := by
  obtain ⟨K, g, sp, fd, ⟨s⟩⟩ := hasBell E
  obtain ⟨q, one, eq⟩ := s.realize unit fit
  exact ⟨K, g, sp, fd, q, one, eq⟩

lemma residual (v x y : H) (hv : ⟪v, v⟫ = 1) (hy : ⟪y, y⟫ ≤ 1)
    (orth : ⟪x, y⟫ = 0) (hx : ⟪v, x⟫ = ⟪x, x⟫) :
    ⟪v, y⟫ ^ 2 + ⟪x, x⟫ ≤ 1 := by
  have h := real_inner_mul_inner_self_le (v - x) y
  rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm v x, hx, hv, orth] at h
  have g := real_inner_self_nonneg (x := v - x)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v x, hx, hv] at g
  nlinarith only [h, mul_le_mul_of_nonneg_left hy g]

theorem Strategy.toFits [FiniteDimensional ℝ E] (s : Strategy E H o)
    (small : s.single) (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    Cap.Fits o n (fun j => s.table n j ^ 2) := by
  obtain ⟨k, hk⟩ := small
  let f : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪s.w, s.A x s.w⟫
      map_add' := by intros; simp [inner_add_right]
      map_smul' := by intros; simp [real_inner_smul_right] }
  let r := (toDual ℝ E).symm f.toContinuousLinearMap
  have mean (x : E) : ⟪s.w, s.A x s.w⟫ = ⟪r, x⟫ := by
    exact (toDual_symm_apply (x := x) (y := f.toContinuousLinearMap)).symm
  have gram (x : E) : ⟪s.A x s.w, s.A x s.w⟫ = ⟪x, x⟫ := by
    rw [s.ha.data.diag s.w, s.unit, mul_one]
  have bound : ‖r‖ ≤ 1 := by
    have h := real_inner_mul_inner_self_le s.w (s.A r s.w)
    rw [mean, gram, s.unit, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg r, sq_nonneg (‖r‖ ^ 2 - 1)]
  apply (Cap.fits_iff o n (s.table n)).mpr
  refine ⟨k, r, bound, fun j _ => ?_, fun j hj => ?_⟩
  · let u := r - ⟪n j, r⟫ • n j
    have perp : ⟪u, n j⟫ = 0 := by
      rw [show u = _ from rfl, inner_sub_left, real_inner_smul_left, unit, real_inner_comm r]
      ring
    have same : ⟪r, u⟫ = ⟪u, u⟫ := by
      conv => rhs; lhs; unfold u
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm u (n j), perp]
      ring
    have idobs : Observable (LinearMap.id : Op H) :=
      ⟨fun _ _ => rfl, fun _ => le_rfl⟩
    have orth : ⟪s.A u s.w, s.A (n j) (s.B j s.w)⟫ = 0 := by
      have h := s.ha.cross idobs (s.hb j) (fun _ _ => rfl) (s.ab j)
        (fun _ => rfl) s.w u (n j)
      rw [perp, zero_mul] at h
      exact h
    have le : ⟪s.A (n j) (s.B j s.w), s.A (n j) (s.B j s.w)⟫ ≤ 1 := by
      rw [s.ha.data.diag (s.B j s.w), unit, one_mul]
      exact ((s.hb j).bound _).trans_eq s.unit
    have h := residual _ _ _ s.unit le orth (by rw [mean, same, gram])
    rw [← s.ha.sym (n j) s.w, gram, real_inner_self_eq_norm_sq] at h
    change _ + ‖r‖ ^ 2 - _ ≤ _
    unfold table
    have e : ‖u‖ ^ 2 = _ := Balance.perp _ _ (unit j)
    linarith
  obtain ⟨c, hc, h⟩ := hk j hj
  unfold table
  rw [h, real_inner_smul_right, real_inner_comm s.w, mean, real_inner_comm (n j), abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hc

theorem single_iff [FiniteDimensional ℝ E] (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    Single o n t ↔ Cap.Fits o n (fun j => t j ^ 2) := by
  refine ⟨?_, realize unit⟩
  rintro ⟨K, g, sp, fd, s, sm, rfl⟩
  exact s.toFits sm unit

lemma Single.feasible (h : Single o n t) : Feasible.{0} o n t := by
  obtain ⟨K, g, sp, fd, s, _, e⟩ := h
  exact ⟨K, g, sp, s, e⟩

theorem compress [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3)
    (unit : ∀ j, ⟪n j, n j⟫ = 1) {z : E} (hz : ‖z‖ = 1)
    (fit : ∀ j, 1 / 2 ≤ ⟪n j, z⟫ ^ 2) (h : Feasible.{u} o n t) : Single o n t := by
  obtain ⟨K, g, sp, s, rfl⟩ := h
  apply realize unit
  exact (Cap.fits_iff o n _).mpr
    (Cap.compress o n dim unit hz fit s.ha s.B s.hb s.ab s.bc s.w s.unit)

end CHSH.Quantum.Spin
