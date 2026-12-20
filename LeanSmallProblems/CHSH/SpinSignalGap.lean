module

public import LeanSmallProblems.CHSH.SpinArea

/-! # A direct lower bound linear in the four-axis Gram determinant -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Spin Tilt Bias Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v p q e : E} {β δ r : ℝ}

lemma gain [FiniteDimensional ℝ E]
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (hp : ⟪p, p⟫ = 1) (hq : ⟪q, q⟫ = 1)
    (he : ⟪e, e⟫ = 1) (hd : 0 ≤ δ) (pass : PassAt u v p q δ)
    (hb : 0 < β) (hb' : β ≤ 1)
    (fr : ∀ x, energy₁ u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    (contact : energy₁ u v e + β * energy p q e = 1)
    {w : E} (which : w = p ∨ w = q) (sep : 0 < 1 - ⟪u, v⟫ ^ 2) :
    β * gram4 u v e w ≤ 35 * (1 - ⟪u, v⟫ ^ 2) * δ := by
  by_cases big : 0 < gram4 u v e w
  · obtain ⟨h, k, hh, kk, ek, hk, uh, uk, vh, vk, eq⟩ := area hu hv big
    obtain ⟨K, g, sp, _, ⟨s⟩⟩ := Spin.hasBell E
    obtain ⟨t, feasible, tu, tv, tp, tq⟩ :=
      table s he hh kk ek hk hu uh uk hv vh vk p q
    have axes (j) : ⟪Tilt.four u v p q j, Tilt.four u v p q j⟫ = 1 := by
      unfold Tilt.four
      split_ifs <;> assumption
    obtain ⟨H, a, b, S, val⟩ := feasible
    have bound : ∀ j, |t j| ≤ 1 := val ▸ S.abs_entry axes
    have test := soft_limit axes hb hb' hd fr bound (pass t ⟨H, a, b, S, val⟩)
    rw [tu, tv, tp, tq] at test
    unfold energy₁ energy at contact
    have both : β * (bonus e h k p + bonus e h k q) ≤ 8 * δ := by
      linarith only [test, contact]
    have one : β * bonus e h k w ≤ 8 * δ := by
      apply le_trans _ both
      apply mul_le_mul_of_nonneg_left _ hb.le
      rcases which with rfl | rfl
      · exact le_add_of_nonneg_right (sq_nonneg _)
      exact le_add_of_nonneg_left (sq_nonneg _)
    unfold bonus at one
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left one sep.le, mul_nonneg sep.le hd]
  exact (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt big)).trans (by positivity)

lemma gain_sum [FiniteDimensional ℝ E]
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (hp : ⟪p, p⟫ = 1) (hq : ⟪q, q⟫ = 1)
    (he : ⟪e, e⟫ = 1) (hd : 0 ≤ δ) (pass : PassAt u v p q δ)
    (hb : 0 < β) (hb' : β ≤ 1)
    (fr : ∀ x, energy₁ u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    (hit : frame₁ u v ⟪u, e⟫ ⟪v, e⟫ + β • Contact.frame p q e = e)
    (sep : 0 < 1 - ⟪u, v⟫ ^ 2) :
    β ^ 2 * gram4 u v p q ≤ 8960 * δ := by
  let a := 31 * ⟪u, e⟫ / 32
  let b := ⟪v, e⟫ / 32
  let c := β * (⟪p, e⟫ / 2)
  let d := β * (⟪q, e⟫ / 2)
  have form : (a • u + b • v) + (c • p + d • q) = e := by
    simpa only [frame₁, Contact.frame, smul_add, smul_smul, a, b, c, d] using hit
  have contact : energy₁ u v e + β * energy p q e = 1 := by
    have eq := congrArg (fun x => ⟪x, e⟫) hit
    simp only [frame₁, Contact.frame, inner_add_left, real_inner_smul_left, he] at eq
    unfold energy₁ energy
    linarith only [eq]
  have first := gain hu hv hp hq he hd pass hb hb' fr contact (Or.inl rfl) sep
  have second := gain hu hv hp hq he hd pass hb hb' fr contact (Or.inr rfl) sep
  have eq₁ := Coherent.replace u v q p a b d c
  rw [add_comm (d • q), form, swap34 u v p q] at eq₁
  have eq₂ := Coherent.replace u v p q a b c d
  rw [form] at eq₂
  rw [eq₁] at first
  rw [eq₂] at second
  have lo : (1 - ⟪u, v⟫ ^ 2) / 64 ≤ β * energy p q e := by
    linarith only [contact, first_gap hu hv (Paper.inner_unit.mp he)]
  by_cases pos : 0 < gram4 u v p q
  · apply le_of_mul_le_mul_left _ sep
    have mul := mul_le_mul_of_nonneg_right lo (show 0 ≤ β ^ 2 * gram4 u v p q by positivity)
    unfold d at first
    unfold c at second
    unfold energy at mul
    linarith only [mul, first, second]
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt pos)).trans (by positivity)

theorem four_gap [FiniteDimensional ℝ E]
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (hp : ⟪p, p⟫ = 1) (hq : ⟪q, q⟫ = 1)
    (hr : 0 < r) (sep : r ^ 2 ≤ 1 - ⟪u, v⟫ ^ 2)
    (sep' : ⟪p, q⟫ ^ 2 < 1) (cross : 1 / 16 ≤ ⟪u, p⟫ ^ 2)
    (vol : r ^ 6 ≤ gram4 u v p q) (hd : 0 ≤ δ)
    (pass : PassAt u v p q δ) : r ^ 10 ≤ 36700160 * δ := by
  have cover : 1 ≤ energy₁ u v u + energy p q u := by
    rw [energy₁, energy, hu, real_inner_comm u p]
    linarith only [cross, sq_nonneg ⟪v, u⟫, sq_nonneg ⟪q, u⟫]
  obtain ⟨β, e, hb, hb', gap, he, _, _, fr, hit⟩ :=
    Bias.weights hu hv hp hq (by nlinarith) sep' (Paper.inner_unit.mp hu) cover
  have g := gain_sum hu hv hp hq (Paper.inner_unit.mpr he) hd pass hb hb' fr hit
    ((pow_pos hr 2).trans_le sep)
  have low := pow_le_pow_left₀ (by positivity : 0 ≤ r ^ 2 / 64)
    (show r ^ 2 / 64 ≤ β by linarith only [sep, gap]) 2
  linarith only [g, mul_le_mul low vol (by positivity) (sq_nonneg β)]

end CHSH.Quantum.Coherent
