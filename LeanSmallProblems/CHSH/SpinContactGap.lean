module

public import LeanSmallProblems.CHSH.SpinBiased

/-! # Contact in the larger cap with an explicit lower weight -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Bias
open Contact

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma first_gap {u v x : V} (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    (hx : ‖x‖ = 1) : (1 - ⟪u, v⟫ ^ 2) / 64 ≤ 1 - energy₁ u v x := by
  have xx : ⟪x, x⟫ = 1 := Paper.inner_unit.mpr hx
  have a := real_inner_mul_inner_self_le u x
  rw [hu, xx] at a
  have total : ⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2 ≤ 1 + |⟪u, v⟫| := by
    by_cases h : 1 < ⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2
    · let y := ⟪u, x⟫ • u + ⟪v, x⟫ • v
      have cs := real_inner_mul_inner_self_le y x
      simp only [y, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm u v, hu, hv, xx] at cs
      have term : 2 * ⟪u, x⟫ * ⟪v, x⟫ * ⟪u, v⟫ ≤
          (⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2) * |⟪u, v⟫| := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (⟪u, x⟫ + ⟪v, x⟫)],
          by nlinarith [sq_nonneg (⟪u, x⟫ - ⟪v, x⟫)]⟩
      apply le_of_mul_le_mul_left _ (lt_trans zero_lt_one h)
      linarith only [cs, term]
    linarith [abs_nonneg ⟪u, v⟫]
  unfold energy₁
  have h := sq_nonneg (1 - |⟪u, v⟫|)
  rw [sub_sq, sq_abs] at h
  linarith only [h, total, a]

lemma scale₁ (u v x : V) (s : ℝ) : energy₁ u v (s • x) = s ^ 2 * energy₁ u v x := by
  simp only [energy₁, real_inner_smul_right]
  ring

lemma contact {u v p q e : V} {β : ℝ} (hb : 0 ≤ β)
    (hm : ∀ x, energy₁ u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    (he : ‖e‖ = 1) (hit : energy₁ u v e + β * energy p q e = 1) :
    frame₁ u v ⟪u, e⟫ ⟪v, e⟫ + β • frame p q e = e := by
  let y := frame₁ u v ⟪u, e⟫ ⟪v, e⟫ + β • frame p q e
  have hy : ⟪y, y⟫ = 31 * ⟪u, e⟫ / 32 * ⟪u, y⟫ + ⟪v, e⟫ / 32 * ⟪v, y⟫ +
      β * (⟪p, e⟫ / 2 * ⟪p, y⟫ + ⟪q, e⟫ / 2 * ⟪q, y⟫) := by
    conv => lhs; arg 2; unfold y frame₁ frame
    simp only [inner_add_left, real_inner_smul_left]
  have he' : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hye : ⟪y, e⟫ = 1 := by
    simp only [y, frame₁, frame, inner_add_left, real_inner_smul_left]
    unfold energy energy₁ at hit
    linarith
  have h := hm (e + y)
  have h0 : 0 ≤ energy₁ u v (y - e) + β * energy p q (y - e) := by unfold energy energy₁; positivity
  simp only [energy, energy₁, ← real_inner_self_eq_norm_sq, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_comm y e, hye, he'] at h h0 hit
  have hyy : ⟪y, y⟫ ≤ 1 := by linarith only [hy, h, h0, hit]
  change y = e
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply le_antisymm _ real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, he', real_inner_comm y e, hye]
  linarith

theorem weights [FiniteDimensional ℝ V] {u v p q z : V}
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (hp : ⟪p, p⟫ = 1) (hq : ⟪q, q⟫ = 1)
    (huv : ⟪u, v⟫ ^ 2 < 1) (hpq : ⟪p, q⟫ ^ 2 < 1)
    (hz : ‖z‖ = 1) (hcap : 1 ≤ energy₁ u v z + energy p q z) :
    ∃ (β : ℝ) (e : V), 0 < β ∧ β ≤ 1 ∧ (1 - ⟪u, v⟫ ^ 2) / 64 ≤ β ∧ ‖e‖ = 1 ∧
      0 < energy₁ u v e ∧ 0 < energy p q e ∧
      (∀ x, energy₁ u v x + β * energy p q x ≤ ‖x‖ ^ 2) ∧
      frame₁ u v ⟪u, e⟫ ⟪v, e⟫ + β • frame p q e = e := by
  let := FiniteDimensional.proper_real V
  let S := Metric.sphere (0 : V) 1
  let f := fun x => energy p q x / (1 - energy₁ u v x)
  have unit (x : V) : x ∈ S ↔ ‖x‖ = 1 := by simp [S]
  have pos (x : V) (hx : x ∈ S) : 0 < 1 - energy₁ u v x :=
    lt_of_lt_of_le (by linarith : 0 < (1 - ⟪u, v⟫ ^ 2) / 64) (first_gap hu hv ((unit x).mp hx))
  have cont (a b : V) : Continuous (energy a b) := by unfold energy; fun_prop
  have cf : ContinuousOn f S :=
    (cont p q).continuousOn.div
      (continuous_const.sub (show Continuous (energy₁ u v) by
        unfold energy₁; fun_prop)).continuousOn
      (fun x hx => (pos x hx).ne')
  have zs := (unit z).mpr hz
  obtain ⟨e, es, mx⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn ⟨z, zs⟩ cf
  have he := (unit e).mp es
  have h1 : 1 ≤ f e := le_trans ((le_div_iff₀ (pos z zs)).mpr (by linarith)) (mx zs)
  have hf : 0 < f e := by linarith
  let β := (f e)⁻¹
  have hb : 0 < β := inv_pos.mpr hf
  have hb' : β ≤ 1 := inv_le_one_of_one_le₀ h1
  have hhit : energy₁ u v e + β * energy p q e = 1 := by
    have k : f e * (1 - energy₁ u v e) = energy p q e := div_mul_cancel₀ _ (pos e es).ne'
    have l : β * f e = 1 := inv_mul_cancel₀ hf.ne'
    linarith only [congrArg (fun x => β * x) k, l, congrArg (fun x => x * energy₁ u v e) l]
  have hm (x : V) : energy₁ u v x + β * energy p q x ≤ ‖x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx, energy, energy₁]
    have hx' := norm_pos_iff.mpr hx
    let y := ‖x‖⁻¹ • x
    have ys : y ∈ S := (unit y).mpr (by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hx').le,
        inv_mul_cancel₀ hx'.ne'])
    have h := (div_le_iff₀ (pos y ys)).mp (mx ys)
    have g : β * energy p q y ≤ 1 - energy₁ u v y := by
      rw [show β = (f e)⁻¹ from rfl, inv_mul_le_iff₀ hf]
      exact h
    have k : energy₁ u v y + β * energy p q y ≤ 1 := by linarith
    unfold y at k
    rw [scale₁, scale, inv_pow] at k
    field_simp at k
    linarith
  have e1 := first_gap hu hv he
  have e2 := strict hp hq hpq he
  refine ⟨β, e, hb, hb', ?_, he, ?_, ?_, hm, Bias.contact hb.le hm he hhit⟩
  · linarith [mul_lt_mul_of_pos_left e2 hb]
  · linarith [mul_lt_mul_of_pos_left e2 hb]
  · exact pos_of_mul_pos_right (by linarith : 0 < β * energy p q e) hb.le

end CHSH.Quantum.Bias
