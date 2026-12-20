module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-! # Missing directions and the real flex normal form for a ternary cubic -/
@[expose] public section
namespace RotationTernary

def disc (a b : ℝ) := -(4 * a ^ 3 + 27 * b ^ 2)

def grad (a b x y z : ℝ) : ℝ × ℝ × ℝ :=
  (3 * x ^ 2 + a * z ^ 2, -2 * y * z, 2 * a * x * z + 3 * b * z ^ 2 - y ^ 2)

/-- A negative first component with both remaining components zero forces
positive discriminant. No division by a possibly zero coefficient. -/
theorem necessary {a b x y z : ℝ}
    (hx : 3 * x ^ 2 + a * z ^ 2 < 0) (hy : -2 * y * z = 0)
    (hz : 2 * a * x * z + 3 * b * z ^ 2 - y ^ 2 = 0) : 0 < disc a b := by
  have nz : z ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg x]
  have ha : a < 0 := by
    by_contra! h
    nlinarith [mul_nonneg h (sq_nonneg z), sq_nonneg x]
  have h0 : y = 0 := by
    linarith [(mul_eq_zero.mp hy).resolve_right nz]
  subst y
  have eq : (2 * a * x + 3 * b * z) * z = 0 := by linarith
  have h := (mul_eq_zero.mp eq).resolve_right nz
  have e : disc a b * z ^ 2 = -(4 * a ^ 2) * (3 * x ^ 2 + a * z ^ 2) := by
    unfold disc
    linear_combination (6 * a * x - 9 * b * z) * h
  have hp : 0 < disc a b * z ^ 2 := by
    rw [e]
    exact mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero ha.ne]) hx
  exact pos_of_mul_pos_left hp (sq_nonneg _)

theorem negative_axis (a b : ℝ) :
    (∃ x y z u : ℝ, 0 < u ∧ grad a b x y z = (-u, 0, 0)) ↔ 0 < disc a b := by
  constructor
  · rintro ⟨x, y, z, u, hu, he⟩
    simp only [grad, Prod.mk.injEq] at he
    exact necessary (x := x) (by linarith [he.1]) he.2.1 he.2.2
  intro h
  refine ⟨-3 * b, 0, 2 * a, disc a b, h, ?_⟩
  simp only [grad, disc, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem split_disc (u v w : ℝ) (hs : u + v + w = 0) :
    disc (u * v + v * w + w * u) (-(u * v * w)) = (u - v) ^ 2 * (v - w) ^ 2 * (w - u) ^ 2 := by
  rw [eq_neg_of_add_eq_zero_right hs]
  unfold disc
  ring

/-- A repeated root of the univariate polynomial gives zero discriminant. -/
theorem double_root (a b x : ℝ) (hf : x ^ 3 + a * x + b = 0) (hd : 3 * x ^ 2 + a = 0) :
    disc a b = 0 := by
  have ha : a = -3 * x ^ 2 := by linarith
  have hb : b = 2 * x ^ 3 := by rw [ha] at hf; linarith
  rw [ha, hb]
  unfold disc
  ring

/-- The cusp misses the negative x-ray, and the ray annihilates its singular line. -/
theorem cusp (x y z : ℝ) :
    0 ≤ (grad 0 0 x y z).1 ∧ (grad 0 0 x y z = (0, 0, 0) ↔ x = 0 ∧ y = 0) := by
  simp only [grad, Prod.mk.injEq]
  constructor
  · nlinarith [sq_nonneg x]
  constructor
  · rintro ⟨hx, _, hy⟩
    constructor <;> nlinarith
  rintro ⟨rfl, rfl⟩
  simp

/-- A definite quadratic factor in completed-square coordinates. -/
theorem definite {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ a * x ^ 2 + b * y ^ 2 + 3 * c * z ^ 2 ∧
    (a * x ^ 2 + b * y ^ 2 + 3 * c * z ^ 2 = 0 → z = 0) := by
  refine ⟨by positivity, ?_⟩
  intro h
  by_contra hz
  have : 0 < a * x ^ 2 + b * y ^ 2 + 3 * c * z ^ 2 := by positivity
  exact this.ne' h

end RotationTernary
