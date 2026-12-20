module

public import LeanSmallProblems.CHSH.Balance
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Weights for a four-axis certificate
The maximizer of B(x) / (1 - A(x)) on the sphere gives a supporting quadratic
form. No diagonalization or choice of signs for its eigenvector is needed.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Contact

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def energy (u v x : V) : ℝ := (⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2) / 2

def frame (u v x : V) : V := (⟪u, x⟫ / 2) • u + (⟪v, x⟫ / 2) • v

lemma strict {u v x : V} (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    (sep : ⟪u, v⟫ ^ 2 < 1) (hx : ‖x‖ = 1) : energy u v x < 1 := by
  have h : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have ub := real_inner_mul_inner_self_le u x
  have vb := real_inner_mul_inner_self_le v x
  rw [hu, h] at ub
  rw [hv, h] at vb
  by_contra! he
  unfold energy at he
  have a : ⟪u, x⟫ ^ 2 = 1 := by linarith
  have b : ⟪v, x⟫ ^ 2 = 1 := by linarith
  have eq : v = ⟪v, x⟫ • x := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v x, h, hv]
    linarith
  rw [eq, real_inner_smul_right, mul_pow, a, b, one_mul] at sep
  exact lt_irrefl _ sep

lemma scale (u v x : V) (s : ℝ) : energy u v (s • x) = s ^ 2 * energy u v x := by
  simp only [energy, real_inner_smul_right]
  ring

lemma contact {u v p q e : V} {β : ℝ} (hb : 0 ≤ β)
    (hm : ∀ x, energy u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    (he : ‖e‖ = 1) (hit : energy u v e + β * energy p q e = 1) :
    frame u v e + β • frame p q e = e := by
  let y := frame u v e + β • frame p q e
  have hy : ⟪y, y⟫ = ⟪u, e⟫ / 2 * ⟪u, y⟫ + ⟪v, e⟫ / 2 * ⟪v, y⟫ +
      β * (⟪p, e⟫ / 2 * ⟪p, y⟫ + ⟪q, e⟫ / 2 * ⟪q, y⟫) := by
    conv => lhs; arg 2; unfold y frame
    simp only [inner_add_left, real_inner_smul_left]
  have he' : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hye : ⟪y, e⟫ = 1 := by
    simp only [y, frame, inner_add_left, real_inner_smul_left]
    unfold energy at hit
    linarith
  have h := hm (e + y)
  have h0 : 0 ≤ energy u v (y - e) + β * energy p q (y - e) := by unfold energy; positivity
  simp only [energy, ← real_inner_self_eq_norm_sq, inner_sub_right, inner_add_left,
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
    (hz : ‖z‖ = 1) (hcap : 1 ≤ energy u v z + energy p q z) :
    ∃ (β : ℝ) (e : V), 0 < β ∧ β ≤ 1 ∧ ‖e‖ = 1 ∧
      0 < energy u v e ∧ 0 < energy p q e ∧
      (∀ x, energy u v x + β * energy p q x ≤ ‖x‖ ^ 2) ∧
      frame u v e + β • frame p q e = e := by
  let := FiniteDimensional.proper_real V
  let S := Metric.sphere (0 : V) 1
  let f := fun x => energy p q x / (1 - energy u v x)
  have unit (x : V) : x ∈ S ↔ ‖x‖ = 1 := by simp [S]
  have pos (x : V) (hx : x ∈ S) : 0 < 1 - energy u v x :=
    sub_pos.mpr (strict hu hv huv ((unit x).mp hx))
  have cont (a b : V) : Continuous (energy a b) := by unfold energy; fun_prop
  have cf : ContinuousOn f S :=
    (cont p q).continuousOn.div (continuous_const.sub (cont u v)).continuousOn
      (fun x hx => (pos x hx).ne')
  have zs := (unit z).mpr hz
  obtain ⟨e, es, mx⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn ⟨z, zs⟩ cf
  have he := (unit e).mp es
  have h1 : 1 ≤ f e := le_trans ((le_div_iff₀ (pos z zs)).mpr (by linarith)) (mx zs)
  have hf : 0 < f e := by linarith
  let β := (f e)⁻¹
  have hb : 0 < β := inv_pos.mpr hf
  have hb' : β ≤ 1 := inv_le_one_of_one_le₀ h1
  have hhit : energy u v e + β * energy p q e = 1 := by
    have k : f e * (1 - energy u v e) = energy p q e := div_mul_cancel₀ _ (pos e es).ne'
    have l : β * f e = 1 := inv_mul_cancel₀ hf.ne'
    linarith only [congrArg (fun x => β * x) k, l, congrArg (fun x => x * energy u v e) l]
  have hm (x : V) : energy u v x + β * energy p q x ≤ ‖x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx, energy]
    have hx' := norm_pos_iff.mpr hx
    let y := ‖x‖⁻¹ • x
    have ys : y ∈ S := (unit y).mpr (by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hx').le,
        inv_mul_cancel₀ hx'.ne'])
    have h := (div_le_iff₀ (pos y ys)).mp (mx ys)
    have g : β * energy p q y ≤ 1 - energy u v y := by
      rw [show β = (f e)⁻¹ from rfl, inv_mul_le_iff₀ hf]
      exact h
    have k : energy u v y + β * energy p q y ≤ 1 := by linarith
    unfold y at k
    rw [scale, scale, inv_pow] at k
    field_simp at k
    linarith
  have e1 := strict hu hv huv he
  have e2 := strict hp hq hpq he
  refine ⟨β, e, hb, hb', he, ?_, ?_, hm, contact hb.le hm he hhit⟩
  · linarith [mul_lt_mul_of_pos_left e2 hb]
  · exact pos_of_mul_pos_right (by linarith : 0 < β * energy p q e) hb.le

end CHSH.Quantum.Contact
