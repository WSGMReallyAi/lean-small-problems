module

public import LeanSmallProblems.CHSH.SpinBlade

/-! # From the perturbed quadratic form to a quantitative obstruction -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Tilt

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : E →ₗ[ℝ] Op H}

def SoftBound (P F C D : Op H) (m δ : ℝ) :=
  ∀ (v x z y : H) (t s : ℝ), 2 * Form P F C D t s v x z y ≤
    (2 + t ^ 2 + m * s ^ 2 + 4 * δ) * (⟪v, v⟫ + ⟪x, x⟫ + ⟪z, z⟫ + ⟪y, y⟫)

lemma vacuum_plus (b : Spin.Bell E H) {e : E} (he : ⟪e, e⟫ = 1) :
    ∃ v, b.A e v = v ∧ ⟪v, v⟫ = 1 := by
  refine ⟨(√2)⁻¹ • (b.w + b.A e b.w), ?_, ?_⟩
  · rw [map_smul, map_add, square b.ha, he, one_smul, add_comm]
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right, b.mean, real_inner_comm (b.A e b.w) b.w, b.mean, b.gram, he, b.unit]
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma soft_stationary {P F C D : Op H} {m δ : ℝ} (bound : SoftBound P F C D m δ)
    {v x z y : H} (hv : P v = v) (hy : P y = -y)
    (nv : ⟪v, v⟫ = 1) (ny : ⟪y, y⟫ = 1)
    (hx : x - F x = C y) (hz : z + F z = C v)
    (eq : ⟪x, C y⟫ + ⟪z, C v⟫ = 1) (t s : ℝ) :
    let h := (⟪x, x⟫ + ⟪z, z⟫) / 2
    2 * t * s * (⟪x, D v⟫ + ⟪z, D y⟫) ≤
      h * t ^ 4 + m * s ^ 2 * (1 + h * t ^ 2) + 4 * δ * (1 + h * t ^ 2) := by
  intro h
  have b := bound v (t • x) (t • z) y t s
  simp only [Form, hv, hy, map_smul, real_inner_smul_left, real_inner_smul_right,
    inner_neg_left, nv, ny, real_inner_comm x (F x), real_inner_comm z (F z)] at b
  rw [← hx, ← hz, inner_sub_right, inner_add_right] at b eq
  unfold h
  linarith only [b, congrArg (fun a => t ^ 2 * a) eq]

variable {e c f d : E}

lemma norm_trial (g : Rank.Clifford G) (ec : ⟪e, c⟫ = 0)
    (pos : 0 < 1 - ⟪f, f⟫)
    (balance : 2 * (1 + ⟪e, f⟫) * ⟪c, c⟫ = 1 - ⟪f, f⟫)
    {v y : H} (hv : G e v = v) (hy : G e y = -y)
    (nv : ⟪v, v⟫ = 1) (ny : ⟪y, y⟫ = 1) :
    let R := 1 - ⟪f, f⟫
    let x := R⁻¹ • (G c y + G f (G c y))
    let z := R⁻¹ • (G c v - G f (G c v))
    (⟪x, x⟫ + ⟪z, z⟫) / 2 * R ≤ 1 ∧ ⟪x, G c y⟫ + ⟪z, G c v⟫ = 1 := by
  have cv := cost g f ec (v := v) (s := 1) (by simpa using hv) (by norm_num)
  have cy := cost g f ec (v := y) (s := -1) (by simpa using hy) (by norm_num)
  dsimp only
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm (G f (G c y)) (G c y),
    real_inner_comm (G f (G c v)) (G c v), cv, cy, same_first g, nv, ny]
  constructor
  · field_simp
    nlinarith only [balance, mul_nonneg pos.le (real_inner_self_nonneg (x := c))]
  field_simp
  linarith only [balance]

theorem det_gap (g : Rank.Clifford G) {v : H} (hv : G e v = v) (nv : ⟪v, v⟫ = 1)
    (he : ⟪e, e⟫ = 1) (ec : ⟪e, c⟫ = 0) (ed : ⟪e, d⟫ = 0)
    {β m δ V : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1) (hm : 0 < m) (hd : 0 ≤ δ)
    (pos : 0 < 1 - ⟪f, f⟫) (ub : 1 - ⟪f, f⟫ ≤ 4 * β)
    (balance : 2 * (1 + ⟪e, f⟫) * ⟪c, c⟫ = 1 - ⟪f, f⟫)
    (size : V ^ 2 ≤ 1) (vol : 0 < volumeSq e c f d)
    (lower : m * (β ^ 2 * V ^ 2 / 64) * (1 - ⟪f, f⟫) ≤ 4 * volumeSq e c f d)
    (bound : SoftBound (G e) (G f) (G c) (G d) m δ) :
    β ^ 3 * V ^ 4 ≤ 2 ^ 21 * δ := by
  obtain ⟨y, hy, ny, hvol⟩ := mixed_volume g he ec ed hv nv vol
  let r := 1 - ⟪f, f⟫
  let x := r⁻¹ • (G c y + G f (G c y))
  let z := r⁻¹ • (G c v - G f (G c v))
  have ex : x - G f x = G c y := by
    unfold x
    rw [map_smul, map_add, square g, ← smul_sub, add_comm (G f (G c y)), add_sub_add_right_eq_sub,
      ← one_smul ℝ (G c y), smul_smul, mul_one, ← sub_smul, smul_smul,
      inv_mul_cancel₀ pos.ne', one_smul]
  have ez : z + G f z = G c v := by
    unfold z
    rw [map_smul, map_sub, square g, ← smul_add, sub_add_sub_cancel,
      ← one_smul ℝ (G c v), smul_smul, mul_one, ← sub_smul, smul_smul,
      inv_mul_cancel₀ pos.ne', one_smul]
  obtain ⟨hh, eq⟩ := norm_trial g ec pos balance hv hy nv ny
  let L := ⟪x, G d v⟫ + ⟪z, G d y⟫
  have al : r * L = ⟪y, triple (G c) (G f) (G d) v⟫ := by
    have orth := g.sym e y v
    rw [hv, hy, inner_neg_left] at orth
    have a := g.exchange y v c d
    rw [real_inner_comm (G c v) (G d y), show ⟪y, v⟫ = 0 by linarith, mul_zero] at a
    rw [tri, inner_sub_right, ← g.sym c, ← g.sym d y, ← g.sym f (G c y),
      real_inner_comm (G f (G c v)) (G d y)]
    simp only [L, x, z, real_inner_smul_left, inner_add_left, inner_sub_left, ← mul_add,
      ← mul_assoc, mul_inv_cancel₀ (show r ≠ 0 from pos.ne'), one_mul]
    linarith only [a]
  apply Error.tilt_gap hb hb' size pos ub hh hm hd (L := L) _
    (soft_stationary bound hv hy nv ny ex ez eq)
  apply le_of_mul_le_mul_right _ pos
  rw [← hvol, ← al, mul_pow] at lower
  unfold r at lower
  linarith only [lower]

end CHSH.Quantum.Tilt
