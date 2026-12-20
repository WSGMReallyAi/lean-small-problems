module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # Balanced electric and magnetic tests on at most two labels -/
@[expose] public section
noncomputable section
namespace RotationAxisWitness

def row (d z : ℝ) := d ^ 2 + 4 * z * d + 2 * z ^ 2

def response (m z : ℝ) := -2 * z + 4 * m / 3

theorem square (z m : ℝ) :
    row (response m z) z = 16 * m ^ 2 / 9 - 2 * z ^ 2 := by
  unfold row response
  ring

theorem value (x y z v h : ℝ) (hxy : x + y = 1) :
    let m := x * z + y * v
    let p := response m z
    let q := response m v
    2 * h + x * row p z + y * row q v + 2 * (x * p + y * q) ^ 2 =
      2 * (h - (x * z ^ 2 + y * v ^ 2 - 4 * m ^ 2 / 3)) := by
  dsimp only
  rw [square, square]
  rw [show y = 1 - x by linarith]
  unfold response
  ring

theorem minimize (x y z v p q : ℝ) (hxy : x + y = 1) :
    let m := x * z + y * v
    let u := p - response m z
    let w := q - response m v
    x * row p z + y * row q v + 2 * (x * p + y * q) ^ 2 =
      -2 * (x * z ^ 2 + y * v ^ 2 - 4 * m ^ 2 / 3) +
      x * u ^ 2 + y * w ^ 2 + 2 * (x * u + y * w) ^ 2 := by
  dsimp only
  rw [show y = 1 - x by linarith]
  unfold row response
  ring

theorem chord (a b z : ℝ) (ha : z ≤ a) (hb : -b ≤ z) :
    z ^ 2 ≤ a * b + (a - b) * z := by
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem envelope (a b m : ℝ) :
    a * b + (a - b) * m - 4 * m ^ 2 / 3 =
      (3 * a ^ 2 + 10 * a * b + 3 * b ^ 2) / 16 -
      4 / 3 * (m - 3 * (a - b) / 8) ^ 2 := by ring

theorem realize {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a + b) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y = 1 ∧
      x * a ^ 2 + y * b ^ 2 - 4 * (x * a - y * b) ^ 2 / 3 =
        (3 * a ^ 2 + 10 * a * b + 3 * b ^ 2) / 16 := by
  have h₁ : 0 < 3 * a + 5 * b := by linarith
  have h₂ : 0 < 5 * a + 3 * b := by linarith
  refine ⟨(3 * a + 5 * b) / (8 * (a + b)), (5 * a + 3 * b) / (8 * (a + b)),
    by positivity, by positivity, ?_, ?_⟩ <;> field_simp <;> ring

theorem projection (a b : ℝ) :
    3 * a ^ 2 + 10 * a * b + 3 * b ^ 2 = 4 * (a + b) ^ 2 - (a - b) ^ 2 := by ring

theorem gram (a b g : ℝ) :
    (4 - (a + b + 2 * g)) * (16 + a + b - 2 * g) + (a - b) ^ 2 =
      4 * ((5 - g) ^ 2 - (a + 3) * (b + 3)) := by ring

theorem high_mode (a : ℝ) : 0 ≤ (6 - 2 * a) * (2 / 5) ↔ a ≤ 3 := by
  constructor <;> intro h <;> linarith

theorem separate_conditions :
    (3 + (3 : ℝ)) * (0 + 3) ≤ (5 - 0) ^ 2 ∧
    (3 - (3 : ℝ)) * (3 - 0) < (1 + 0) ^ 2 := by norm_num

open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def cost (e h : V) := ‖h‖ ^ 2 + ⟪e, h⟫ ^ 2 / 16

theorem represent (e d : V) :
    (∀ h : V, ⟪d, h⟫ ^ 2 ≤ 4 * cost e h) ↔
      0 ≤ (4 - ‖d‖ ^ 2) * (16 + ‖e‖ ^ 2) + ⟪e, d⟫ ^ 2 := by
  let c := ⟪e, d⟫ / (16 + ‖e‖ ^ 2)
  let v := d - c • e
  have hp : 0 < 16 + ‖e‖ ^ 2 := by positivity
  have hc : c * (16 + ‖e‖ ^ 2) = ⟪e, d⟫ := div_mul_cancel₀ _ hp.ne'
  have he : ⟪e, v⟫ = 16 * c := by
    dsimp only [v]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have hd (h : V) : ⟪d, h⟫ = ⟪v, h⟫ + ⟪e, v⟫ * ⟪e, h⟫ / 16 := by
    rw [he]
    dsimp only [v]
    rw [inner_sub_left, real_inner_smul_left]
    ring
  have hv : ⟪d, v⟫ = cost e v := by
    rw [hd, real_inner_self_eq_norm_sq, cost]
    ring
  have ha : cost e v = ‖d‖ ^ 2 - c * ⟪e, d⟫ := by
    rw [← hv]
    dsimp only [v]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm e d]
  have hb : (4 - cost e v) * (16 + ‖e‖ ^ 2) =
      (4 - ‖d‖ ^ 2) * (16 + ‖e‖ ^ 2) + ⟪e, d⟫ ^ 2 := by
    rw [ha]
    linear_combination ⟪e, d⟫ * hc
  rw [← hb, mul_nonneg_iff_of_pos_right hp]
  constructor
  · intro h
    have hh := h v
    rw [hv] at hh
    nlinarith [sq_nonneg (cost e v - 4)]
  intro h u
  let t := ⟪d, u⟫ / 4
  have H : 0 ≤ cost e (u - t • v) := by unfold cost; positivity
  have eq : cost e (u - t • v) = cost e u - 2 * t * ⟪d, u⟫ + t ^ 2 * cost e v := by
    unfold cost
    rw [norm_sub_sq_real, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hd u, real_inner_comm v u]
    ring
  rw [eq] at H
  have hb' := mul_nonneg (sq_nonneg t) h
  dsimp only [t] at H hb'
  linarith

end RotationAxisWitness
