module
public import LeanSmallProblems.CHSH.Operator
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Real.Sqrt

/-! # Supporting lines of the joint quadratic range in an arbitrary inner product space -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A positive operator bounded by three. All arguments use the underlying
real inner product, also on a realified complex space. -/
structure Bounded (P : Op H) : Prop where
  symm : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫
  square : ∀ v, ⟪P v, P v⟫ ≤ 3 * ⟪v, P v⟫

namespace Bounded
variable {P : Op H} (h : Bounded P)
include h

theorem nonneg (v : H) : 0 ≤ ⟪v, P v⟫ := by
  linarith only [h.square v, show 0 ≤ ⟪P v, P v⟫ from real_inner_self_nonneg]

theorem le (v : H) : ⟪v, P v⟫ ≤ 3 * ⟪v, v⟫ := by
  have hpos : 0 ≤ ⟪(3 : ℝ) • v - P v, (3 : ℝ) • v - P v⟫ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h.symm v v] at hpos
  linarith only [h.square v, hpos]

end Bounded

def add (M N : Op H) (a b : ℝ) : Op H := a • M + b • N

theorem add_apply (M N : Op H) (a b : ℝ) (x : H) :
    add M N a b x = a • M x + b • N x := rfl

theorem score (M N : Op H) (a b : ℝ) (x : H) :
    ⟪x, add M N a b x⟫ = a * ⟪x, M x⟫ + b * ⟪x, N x⟫ := by
  rw [add_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Closing in the plane permits nonattained extrema even for noncomplete spaces. -/
def joint (M N : Op H) : Set (ℝ × ℝ) :=
  {p | ∃ v : H, ⟪v, v⟫ = 1 ∧ (⟪v, M v⟫, ⟪v, N v⟫) = p}

variable {M N : Op H}

theorem box (hM : Bounded M) (hN : Bounded N) :
    closure (joint M N) ⊆ Icc (0 : ℝ × ℝ) (3, 3) := by
  apply closure_minimal _ isClosed_Icc
  rintro p ⟨v, hv, rfl⟩
  refine ⟨⟨hM.nonneg _, hN.nonneg _⟩, ?_, ?_⟩
  · change ⟪v, M v⟫ ≤ 3
    simpa only [hv, mul_one] using hM.le v
  · change ⟪v, N v⟫ ≤ 3
    simpa only [hv, mul_one] using hN.le v

theorem compact (hM : Bounded M) (hN : Bounded N) :
    IsCompact (closure (joint M N)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (box hM hN)

theorem homogeneous {a b l : ℝ}
    (low : ∀ p ∈ closure (joint M N), l ≤ a * p.1 + b * p.2) (x : H) :
    l * ⟪x, x⟫ ≤ ⟪x, add M N a b x⟫ := by
  by_cases h : x = 0
  · simp [h]
  let v := ‖x‖⁻¹ • x
  have hv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [v, norm_smul, norm_ne_zero_iff.mpr h]
  have eq : ‖x‖ • v = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x
  have hl := low _ (subset_closure (s := joint M N) ⟨v, hv, rfl⟩)
  change l ≤ a * ⟪v, M v⟫ + b * ⟪v, N v⟫ at hl
  rw [← score] at hl
  conv_lhs => rw [real_inner_self_eq_norm_sq]
  conv_rhs => rw [← eq, map_smul, real_inner_smul_left, real_inner_smul_right]
  nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg ‖x‖)]

theorem add_symm (hM : Bounded M) (hN : Bounded N) (a b : ℝ) (x y : H) :
    ⟪add M N a b x, y⟫ = ⟪x, add M N a b y⟫ := by
  simp only [add_apply, inner_add_left, real_inner_smul_left, hM.symm, hN.symm,
    inner_add_right, real_inner_smul_right]

theorem norm_D (hM : Bounded M) (hN : Bounded N) (p q : ℝ)
    (v : H) (hv : ⟪v, v⟫ = 1) :
    ⟪add M N p q v, add M N p q v⟫ ≤ 18 * (p ^ 2 + q ^ 2) := by
  have z : 0 ≤ ⟪p • M v - q • N v, p • M v - q • N v⟫ := real_inner_self_nonneg
  have hu : ⟪M v, M v⟫ ≤ 9 := by linarith only [hM.square v, hM.le v, hv]
  have hw : ⟪N v, N v⟫ ≤ 9 := by linarith only [hN.square v, hN.le v, hv]
  simp only [add_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at z ⊢
  linarith only [z, mul_le_mul_of_nonneg_left hu (sq_nonneg p),
    mul_le_mul_of_nonneg_left hw (sq_nonneg q)]

theorem perturb {T : Op H} {l C : ℝ}
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (low : ∀ x, l * ⟪x, x⟫ ≤ ⟪x, T x⟫)
    {v w : H} (hv : ⟪v, v⟫ = 1) (high : ⟪w, T w⟫ - l * ⟪w, w⟫ ≤ C) (r : ℝ) :
    2 * r * (l * ⟪v, w⟫ - ⟪T v, w⟫) ≤ (⟪v, T v⟫ - l) + r ^ 2 * C := by
  have h := low (v + r • w)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v w, real_inner_comm (T v) w, symm v w, hv] at h
  rw [symm]
  linarith only [h, mul_le_mul_of_nonneg_left high (sq_nonneg r)]

/-- At a minimizer in the closed joint range, every continuous upper
bound on the mixed moment gives a supporting-line inequality.
The proof only needs the variation v + r D v. -/
theorem tangent (hM : Bounded M) (hN : Bounded N)
    {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    {x y : ℝ} (mem : (x, y) ∈ closure (joint M N)) (sat : a * x + b * y = l)
    (low : ∀ p ∈ closure (joint M N), l ≤ a * p.1 + b * p.2)
    (p q : ℝ) (U : ℝ × ℝ → ℝ) (hc : Continuous U)
    (upper : ∀ v : H, ⟪v, v⟫ = 1 →
      ⟪add M N a b v, add M N p q v⟫ ≤ U (⟪v, M v⟫, ⟪v, N v⟫)) :
    l * (p * x + q * y) ≤ U (x, y) := by
  let C := (3 * a + 3 * b) * (18 * (p ^ 2 + q ^ 2))
  have ineq (r : ℝ) (hr : 0 < r) :
      2 * r * (l * (p * x + q * y) - U (x, y)) ≤ r ^ 2 * C := by
    let s := {z : ℝ × ℝ | 2 * r * (l * (p * z.1 + q * z.2) - U z) ≤
      a * z.1 + b * z.2 - l + r ^ 2 * C}
    have hs : closure (joint M N) ⊆ s := by
      refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop))
      rintro z ⟨v, hv, rfl⟩
      let w := add M N p q v
      have high : ⟪w, add M N a b w⟫ - l * ⟪w, w⟫ ≤ C := by
        rw [score]
        have e : ⟪w, w⟫ ≤ 18 * (p ^ 2 + q ^ 2) := norm_D hM hN p q v hv
        dsimp only [C]
        linarith only [mul_le_mul_of_nonneg_left e
          (show 0 ≤ 3 * a + 3 * b by positivity), mul_le_mul_of_nonneg_left (hM.le w) ha,
          mul_le_mul_of_nonneg_left (hN.le w) hb,
          mul_nonneg hl (show 0 ≤ ⟪w, w⟫ from real_inner_self_nonneg)]
      have e := perturb (add_symm hM hN a b) (homogeneous low) hv high r
      dsimp only [w] at e
      rw [score, score] at e
      exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (upper v hv) _)
        (by positivity : 0 ≤ 2 * r)) e
    have e := hs mem
    change 2 * r * (l * (p * x + q * y) - U (x, y)) ≤ a * x + b * y - l + r ^ 2 * C at e
    simpa only [sat, sub_self, zero_add] using e
  by_contra! hi
  let δ := l * (p * x + q * y) - U (x, y)
  have hd : 0 < δ := sub_pos.mpr hi
  have hn : 0 ≤ C := by dsimp [C]; positivity
  let r := δ / (C + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have eq : r * (C + 1) = δ := div_mul_cancel₀ _ (by positivity)
  have hi' : 2 * r * δ ≤ r ^ 2 * C := ineq r hr
  nlinarith only [hi', congrArg (fun t => r * t) eq, mul_pos hr hd, sq_nonneg r]

end CHSH.Trip
