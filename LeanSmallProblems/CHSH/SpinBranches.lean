module

public import LeanSmallProblems.CHSH.SpinFilter

/-! # Simultaneous saturation on one side and a transition bonus on the other -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Spin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : Bell E H)
  {u v p q e h k : E}

def state (e : E) := two (s.state (radius e) c₀ c₁) (s.state (-radius e) c₀ c₁)

lemma norm_state (he : ⟪e, e⟫ = 1) : ⟪state s e, state s e⟫ = 1 := by
  have m : c₀ ^ 2 + c₁ ^ 2 * ⟪-radius e, -radius e⟫ = 1 := by
    rw [inner_neg_left, inner_neg_right, neg_neg, norm_radius he]
  rw [state, two_dot, s.norm_state _ (norm_radius he), s.norm_state _ m]
  norm_num

def bonus (e h k p : E) := (12 / 25 * ⟪e, h⟫ * ⟪p, k⟫) ^ 2

lemma charlie (he : ⟪e, e⟫ = 1) (ek : ⟪e, k⟫ = 0)
    (sk : Skew (twist s (filterAxis e h) k)) (p : E) :
    ∃ S : Op (D H), Observable S ∧
      (∀ U : Op H, Function.Commute U (twist s (filterAxis e h) k) →
        Function.Commute (lift U) S) ∧
      ⟪lift (s.A p) (state s e), S (state s e)⟫ ^ 2 =
        16 / 25 * ⟪p, e⟫ ^ 2 + bonus e h k p := by
  obtain ⟨S, obs, com, eq⟩ := best_dial sk (s.ha.sym p) (left s p _ _)
    (s.state (radius e) c₀ c₁) (s.state (-radius e) c₀ c₁)
  have rk : ⟪radius e, k⟫ = 0 := by rw [radius, real_inner_smul_left, ek, mul_zero]
  refine ⟨S, obs, com, ?_⟩
  rw [state, eq, s.scalar_value _ _ coeff.1, s.scalar_value _ _ coeff.1,
    opposite s sk rk _ coeff.1]
  simp only [bonus, radius, filterAxis, inner_neg_right, real_inner_smul_right,
    real_inner_smul_left, inner_sub_right, he]
  ring

lemma bob (he : ⟪e, e⟫ = 1) (ek : ⟪e, k⟫ = 0)
    (hu : ⟪u, u⟫ = 1) (uh : ⟪u, h⟫ = 0) (uk : ⟪u, k⟫ = 0) :
    ∃ S : Op H, Observable S ∧ (∀ x, Function.Commute (s.A x) S) ∧
      Function.Commute S (twist s (filterAxis e h) k) ∧
      ⟪lift (s.A u) (state s e), lift S (state s e)⟫ ^ 2 =
        9 / 25 + 16 / 25 * ⟪u, e⟫ ^ 2 := by
  let x := axis e u
  have norm : ⟪x, x⟫ = 9 / 25 + 16 / 25 * ⟪u, e⟫ ^ 2 := by
    unfold x axis
    rw [Bell.corr_norm _ _ hu coeff.1 (norm_radius he), ← real_inner_self_eq_norm_sq]
    simp only [radius, real_inner_smul_right, real_inner_smul_left, he]
    ring
  have pos : 0 < ‖x‖ := by
    rw [real_inner_self_eq_norm_sq] at norm
    nlinarith [norm_nonneg x, sq_nonneg ⟪u, e⟫]
  let z := ‖x‖⁻¹ • x
  have unit : ⟪z, z⟫ = 1 := by
    apply Paper.inner_unit.mpr
    rw [show z = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
      inv_mul_cancel₀ pos.ne']
  have val : ⟪axis e u, z⟫ = ‖x‖ := by
    change ⟪x, ‖x‖⁻¹ • x⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨s.C z, cliff_obs s.hc unit.le, fun y => s.ac y z, right s ?_ ?_, ?_⟩
  · unfold z x
    rw [real_inner_smul_left, axis_left he uh, mul_zero]
  · unfold z x
    rw [real_inner_smul_left, axis_right ek uk, mul_zero]
  rw [state, two_lift, two_lift, two_dot, s.active_value, s.active_value, axis_neg]
  change ((⟪axis e u, z⟫ + ⟪axis e u, z⟫) / 2) ^ 2 = _
  rw [val, show (‖x‖ + ‖x‖) / 2 = ‖x‖ by ring, ← real_inner_self_eq_norm_sq, norm]

include s in
theorem table (he : ⟪e, e⟫ = 1) (hh : ⟪h, h⟫ = 1) (kk : ⟪k, k⟫ = 1)
    (ek : ⟪e, k⟫ = 0) (hk : ⟪h, k⟫ = 0)
    (hu : ⟪u, u⟫ = 1) (uh : ⟪u, h⟫ = 0) (uk : ⟪u, k⟫ = 0)
    (hv : ⟪v, v⟫ = 1) (vh : ⟪v, h⟫ = 0) (vk : ⟪v, k⟫ = 0) (p q : E) :
    ∃ t, Spin.Feasible.{0} Prod.fst (Tilt.four u v p q) t ∧
      t (true, true) ^ 2 = 9 / 25 + 16 / 25 * ⟪u, e⟫ ^ 2 ∧
      t (true, false) ^ 2 = 9 / 25 + 16 / 25 * ⟪v, e⟫ ^ 2 ∧
      t (false, true) ^ 2 = 16 / 25 * ⟪p, e⟫ ^ 2 + bonus e h k p ∧
      t (false, false) ^ 2 = 16 / 25 * ⟪q, e⟫ ^ 2 + bonus e h k q := by
  have sk := twist_skew s (filter_norm he hh)
    (show ⟪filterAxis e h, k⟫ = 0 by
      rw [filterAxis, inner_sub_left, real_inner_smul_left, ek, hk]; ring) kk
  obtain ⟨U, ou, au, tu, ru⟩ := bob s he ek hu uh uk
  obtain ⟨V, ov, av, tv, rv⟩ := bob s he ek hv vh vk
  obtain ⟨P, op, cp, rp⟩ := charlie s he ek sk p
  obtain ⟨Q, oq, cq, rq⟩ := charlie s he ek sk q
  let B := Tilt.four (lift U) (lift V) P Q
  have obs (j) : Observable (B j) := by
    unfold B Tilt.four
    split_ifs
    · exact lift_obs ou
    · exact lift_obs ov
    · exact op
    · exact oq
  have ab (j) (x : E) : Function.Commute (lift (s.A x)) (B j) := by
    unfold B Tilt.four
    split_ifs
    · exact lift_commute (au x)
    · exact lift_commute (av x)
    · exact cp _ (left s x _ _)
    · exact cq _ (left s x _ _)
  have bc (i j : Label) (ne : i.1 ≠ j.1) : Function.Commute (B i) (B j) := by
    have cross (i j : Label) (a : i.1 = true) (b : j.1 = false) :
        Function.Commute (B i) (B j) := by
      simp only [B, Tilt.four, a, b, ite_true, Bool.false_eq_true, ite_false]
      split_ifs
      · exact cp _ tu
      · exact cq _ tu
      · exact cp _ tv
      · exact cq _ tv
    by_cases h : i.1 = true
    · exact cross i j h (by simp_all)
    exact (cross j i (by simp_all) (by simpa using h)).symm
  let model : Strategy E (D H) (Prod.fst : Label → Bool) :=
    ⟨up s.A, B, state s e, norm_state s he, up_clifford s.ha, obs, ab, bc⟩
  exact ⟨_, ⟨D H, inferInstance, inferInstance, model, rfl⟩, ru, rv, rp, rq⟩

end CHSH.Quantum.Coherent
