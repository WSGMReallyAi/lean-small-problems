module

public import LeanSmallProblems.CHSH.SpinContactGap
public import LeanSmallProblems.CHSH.SpinGram

/-! # Quantitative four-axis obstruction from separation and volume -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Bias
open Tilt Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v p q a b c d : E} {α β m k r δ : ℝ}

lemma first_rotation (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    (x y : ℝ) (hk : 0 < k) (len : k ^ 2 = 31 * α)
    (e : 31 * x ^ 2 + y ^ 2 = 32 * α) :
    let a := frame₁ u v x y
    let c := frame₁ u v (-y / k) (31 * x / k)
    ⟪a, a⟫ + α * ⟪c, c⟫ = α := by
  simp only [frame₁, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u v, hu, hv]
  rw [show α = k ^ 2 / 31 by linarith only [len]]
  field_simp
  linarith only [len, e]

lemma det_rotation (u v p q : E) (x y z w : ℝ) (hk : 0 < k)
    (len : k ^ 2 = 31 * α) (e : 31 * x ^ 2 + y ^ 2 = 32 * α)
    (em : m = β * (z ^ 2 + w ^ 2) / 2) :
    let a := frame₁ u v x y
    let b := β • col p q z w
    let c := frame₁ u v (-y / k) (31 * x / k)
    let d := β • col p q (-w) z
    gram4 (a + b) c (a - b) d = 31 / 1024 * α * β ^ 2 * m ^ 2 * gram4 u v p q := by
  intro a b c d
  have step : gram4 (a + b) c (a - b) d = 4 * gram4 a c b d := by
    have h := change_pair a b c d 1 1 1 (-1)
    rw [one_smul, one_smul, neg_one_smul, ← sub_eq_add_neg] at h
    rw [swap23, h, swap23]
    ring
  rw [step]
  unfold a b c d frame₁ col
  simp only [smul_add, smul_smul]
  rw [change_pair, change_both]
  have det₁ : (31 * x / 32 * (31 * x / k / 32) - y / 32 * (31 * (-y / k) / 32)) ^ 2 =
      31 / 1024 * α := by
    have f : 31 * x / 32 * (31 * x / k / 32) - y / 32 * (31 * (-y / k) / 32) =
        k / 32 := by
      field_simp
      linarith only [len, e]
    rw [f, div_pow, len]
    ring
  rw [det₁, em]
  ring

lemma geometry (he : ⟪a + b, a + b⟫ = 1) (ea : ⟪a, a + b⟫ = α)
    (bal : ⟪a, a⟫ + α * ⟪c, c⟫ = α) (ha : 0 < α) (sum : α + m = 1)
    (vol : 0 < volumeSq (a + b) c (a - b) d) :
    let R := 1 - ⟪a - b, a - b⟫
    0 < R ∧ R ≤ 4 * α * m ∧ 2 * (1 + ⟪a + b, a - b⟫) * ⟪c, c⟫ = R := by
  intro R
  have cc : 0 < ⟪c, c⟫ := by
    by_contra! le
    have eq := (inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm le real_inner_self_nonneg)
    simp [eq, volumeSq, gram3] at vol
  have cs := real_inner_mul_inner_self_le a (a + b)
  rw [ea, he] at cs
  unfold R
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_comm a b] at he ea ⊢
  refine ⟨by linarith only [he, ea, bal, mul_pos ha cc], ?_, ?_⟩
  · nlinarith only [he, ea, cs, congrArg (fun t => α * t) sum]
  linarith only [bal, congrArg (fun t => t * ⟪c, c⟫) he,
    congrArg (fun t => t * ⟪c, c⟫) ea, he, ea]

set_option maxHeartbeats 1000000 in
-- The contact coordinates occur in both the determinant and the trial form.
theorem four_gap [FiniteDimensional ℝ E]
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (hp : ⟪p, p⟫ = 1) (hq : ⟪q, q⟫ = 1)
    (hr : 0 < r) (hr' : r ≤ 1) (sep : r ^ 2 ≤ 1 - ⟪u, v⟫ ^ 2)
    (sep' : ⟪p, q⟫ ^ 2 < 1) (cross : 1 / 16 ≤ ⟪u, p⟫ ^ 2)
    (vol : r ^ 6 ≤ gram4 u v p q) (hd : 0 ≤ δ)
    (pass : PassAt u v p q δ) : r ^ 18 ≤ 2 ^ 39 * δ := by
  have cover : 1 ≤ energy₁ u v u + energy p q u := by
    rw [energy₁, energy, hu, real_inner_comm u p]
    linarith only [cross, sq_nonneg ⟪v, u⟫, sq_nonneg ⟪q, u⟫]
  obtain ⟨β, e, hb, hb', gap, he, ha, hq', fr, hit⟩ :=
    Bias.weights hu hv hp hq (by nlinarith) sep' (Paper.inner_unit.mp hu) cover
  let α := energy₁ u v e
  let m := β * energy p q e
  let k := √(31 * α)
  have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos (by norm_num) ha)
  have len : k ^ 2 = 31 * α := Real.sq_sqrt (mul_pos (by norm_num) ha).le
  have hm : 0 < m := mul_pos hb hq'
  have hm' : m ≤ β := mul_le_of_le_one_right hb.le (strict hp hq sep' he).le
  let a := frame₁ u v ⟪u, e⟫ ⟪v, e⟫
  let b := β • col p q ⟪p, e⟫ ⟪q, e⟫
  let c := frame₁ u v (-⟪v, e⟫ / k) (31 * ⟪u, e⟫ / k)
  let d := β • col p q (-⟪q, e⟫) ⟪p, e⟫
  have ab : a + b = e := hit
  have unit : ⟪a + b, a + b⟫ = 1 := by rw [ab]; exact Paper.inner_unit.mpr he
  have ea : ⟪a, a + b⟫ = α := by
    rw [ab]
    simp only [a, frame₁, α, energy₁, inner_add_left, real_inner_smul_left]
    ring
  have eb : ⟪b, a + b⟫ = m := by
    rw [ab]
    simp only [b, col, m, energy, inner_add_left, real_inner_smul_left]
    ring
  have sum : α + m = 1 := by rw [← ea, ← eb, ← inner_add_left, unit]
  have ec : ⟪a + b, c⟫ = 0 := by
    rw [ab, real_inner_comm]
    simp only [c, frame₁, inner_add_left, real_inner_smul_left]
    ring
  have ed : ⟪a + b, d⟫ = 0 := by
    rw [ab, real_inner_comm]
    simp only [d, col, inner_add_left, real_inner_smul_left]
    ring
  have l : 31 * ⟪u, e⟫ ^ 2 + ⟪v, e⟫ ^ 2 = 32 * α := by unfold α energy₁; ring
  have em : m = β * (⟪p, e⟫ ^ 2 + ⟪q, e⟫ ^ 2) / 2 := by unfold m energy; ring
  have det : volumeSq (a + b) c (a - b) d =
      31 / 1024 * α * β ^ 2 * m ^ 2 * gram4 u v p q :=
    (volume_eq unit ec ed).trans (det_rotation _ _ _ _ _ _ _ _ hk len l em)
  have hα : 0 < α := ha
  have vol' : 0 < gram4 u v p q := (pow_pos hr 6).trans_le vol
  have vp : 0 < volumeSq (a + b) c (a - b) d := by rw [det]; positivity
  obtain ⟨pos, ub, bal⟩ := geometry unit ea
    (first_rotation hu hv _ _ hk len l) ha sum vp
  have top : 31 / 16 * ⟪u, e⟫ ^ 2 + 1 / 16 * ⟪v, e⟫ ^ 2 +
      β * (⟪p, e⟫ ^ 2 + ⟪q, e⟫ ^ 2) = 2 := by linarith only [sum, l, em]
  have cost : 31 / 16 * (-⟪v, e⟫ / k) ^ 2 + 1 / 16 * (31 * ⟪u, e⟫ / k) ^ 2 = 2 := by
    field_simp
    linarith only [len, l]
  have axes (j) : ⟪Tilt.four u v p q j, Tilt.four u v p q j⟫ = 1 := by
    unfold Tilt.four
    split_ifs <;> assumption
  obtain ⟨K, g, sp, _, ⟨s⟩⟩ := Spin.hasBell E
  obtain ⟨w, hw, nw⟩ := vacuum_plus s unit
  have bound : SoftBound (s.A (a + b)) (s.A (a - b)) (s.A c) (s.A d) m δ := by
    have f := Bias.collect axes pass hd hb hb' fr s.ha _ _ _ _ _ _ (-⟪q, e⟫) ⟪p, e⟫ top cost
    dsimp only at f
    rw [neg_sq, add_comm (⟪q, e⟫ ^ 2), ← em] at f
    exact f
  apply Error.width_gap hr.le (β := β) (V := r ^ 3) (by linarith only [sep, gap]) le_rfl
  refine det_gap s.ha hw nw unit ec ed hb.le hb' hm hd pos ?_ bal
    (pow_le_one₀ (by positivity) (pow_le_one₀ hr.le hr')) vp ?_ bound
  · exact ub.trans (by nlinarith only [hm', congrArg (fun x => x * m) sum, sq_nonneg m])
  rw [det]
  have h := mul_le_mul_of_nonneg_left ub (by positivity : 0 ≤ m * (β ^ 2 * (r ^ 3) ^ 2 / 64))
  have h' := mul_le_mul_of_nonneg_left vol (by positivity : 0 ≤ α * β ^ 2 * m ^ 2)
  linarith only [h, h', show 0 ≤ α * β ^ 2 * m ^ 2 * r ^ 6 by positivity]

end CHSH.Quantum.Bias
