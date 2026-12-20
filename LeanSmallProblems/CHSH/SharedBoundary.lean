module
public import LeanSmallProblems.CHSH.SharedEdges
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Perfect faces, joint guessing and exact field comparisons -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Boundary

variable {I : Type*}

/-- Coordinates equal to one force the same face before repair. -/
theorem perfect_face {p : ℝ} (hp : p < 1) {x t : I → ℝ} (cap : ∀ i, x i ≤ 1)
    (h : ∀ i, t i ≤ (1 - p) * x i + p) (i : I) (hi : t i = 1) : x i = 1 := by
  have h1 := h i
  apply le_antisymm (cap i)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr (cap i))]

/-- Strictly increasing the repair mass gives slack off the exact face. -/
theorem open_box {p q x t : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1) (hx : x ≤ 1)
    (h : t ≤ (1 - p) * x + p) :
    x = 1 ∨ ∃ e > 0, ∀ y, x - e ≤ y → t < (1-q)*y + q := by
  rcases hx.eq_or_lt with a|a
  · exact Or.inl a
  right
  have pos : 0 < (q-p)*(1-x) := mul_pos (by linarith) (by linarith)
  refine ⟨(q-p)*(1-x)/2, by positivity, fun y hy => ?_⟩
  have hq0 : 0 ≤ q := hp.trans hpq.le
  nlinarith [mul_nonneg hq0 pos.le, mul_le_mul_of_nonneg_left hy
      (show 0 ≤ 1-q by linarith)]

/-- Scalar estimate for the simultaneous pretty good measurement, after
the one-outcome Cauchy inequalities have been supplied. -/
theorem joint_square [Fintype I] (a b c : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (cs : ∀ i, c i ^ 2 ≤ a i * b i) (cap : ∑ i, b i ≤ 1) :
    (∑ i, c i) ^ 2 ≤ ∑ i, a i := by
  have bound (i : I) : c i ≤ Real.sqrt (a i) * Real.sqrt (b i) := by
    rw [← Real.sqrt_mul (ha i), Real.le_sqrt (hc i) (mul_nonneg (ha i) (hb i))]
    exact cs i
  have v := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (b i))
  simp_rw [Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)] at v
  exact (pow_le_pow_left₀ (sum_nonneg fun i _ => hc i)
    (sum_le_sum fun i _ => bound i) 2).trans
    (v.trans (mul_le_of_le_one_right (sum_nonneg fun i _ => ha i) cap))

theorem transversal {K : Set (I → ℝ)} (down : Edges.Down K) (r z : I → ℝ)
    (pos : ∀ i, 0 < r i) (hz : z ∈ K) (sq : ∀ i, r i ^ 2 ≤ r i * z i) :
    r ∈ K := by
  refine down z hz r (fun i => (pos i).le) (fun i => ?_)
  exact le_of_mul_le_mul_left (show r i * r i ≤ r i * z i by
    rw [← pow_two]; exact sq i) (pos i)

/-- Exact reduction for rational functions in exponential generators.
The algebraic independence premise is external. -/
theorem exp_fraction {K : Type*} [Field K] [Algebra K ℝ] (t : I → ℝ)
    (ind : AlgebraicIndependent K (Real.exp ∘ t))
    (a b c d : MvPolynomial I K) (hb : b ≠ 0) (hd : d ≠ 0) :
    let ev := MvPolynomial.aeval (R := K) (Real.exp ∘ t)
    ev a / ev b = ev c / ev d ↔ a*d = c*b := by
  let ev := MvPolynomial.aeval (R := K) (Real.exp ∘ t)
  have inj : Function.Injective ev := ind
  have ne (p : MvPolynomial I K) (hp : p ≠ 0) : ev p ≠ 0 :=
    fun h => hp (inj (h.trans (map_zero ev).symm))
  change ev a / ev b = ev c / ev d ↔ _
  rw [div_eq_div_iff (ne b hb) (ne d hd), ← map_mul, ← map_mul, inj.eq_iff]


/-- The averaged signed square test on singleton guesses. This includes zero mass. -/
theorem first_order {m s : ℝ} (hm : 0 ≤ m)
    (sq : ∀ t : ℝ, 2*t*s ≤ m*(t^2+s)) : s ≤ m^2 := by
  rcases hm.eq_or_lt with h|h
  · have v := sq 1
    rw [← h] at v ⊢
    linarith
  have v := sq m
  apply le_of_mul_le_mul_left _ h
  nlinarith

/-- Any collection of containing diagonal ellipsoids is closed under
coordinatewise root mean squares. No restriction on the number of coordinates. -/
theorem rms_test {J : Type*} [Fintype I] [Fintype J] (p : J → ℝ) (q : I → ℝ)
    (x : J → I → ℝ) (r : I → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (hr : ∀ i, r i ^ 2 = ∑ j, p j * (x j i) ^ 2)
    (bound : ∀ j, ∑ i, q i * (x j i) ^ 2 ≤ 1) : ∑ i, q i * r i ^ 2 ≤ 1 := by
  simp_rw [hr, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j, p j * ∑ i, q i * (x j i) ^ 2 := by
      simp_rw [mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, p j := sum_le_sum fun j _ => mul_le_of_le_one_right (hp j) (bound j)
    _ = 1 := h1

open InnerProductSpace in
/-- Inverse step on a common GNS Hilbert space. Positive bounded forms
resolving the inner product and balanced against the partner actions yield
one commuting spectator POVM. Apply separately to every spectator setting. -/
theorem of_forms {𝕜 E J : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Fintype I]
    (B : I → E →L⋆[𝕜] E →L[𝕜] 𝕜)
    (T S : J → E →L[𝕜] E)
    (adj : ∀ j x y, inner 𝕜 (T j x) y = inner 𝕜 x (S j y))
    (sym : ∀ i x y, B i x y = star (B i y x))
    (pos : ∀ i x, 0 ≤ RCLike.re (B i x x))
    (sumB : ∀ x y, ∑ i, B i x y = inner 𝕜 x y)
    (bal : ∀ i j x y, B i (T j x) y = B i x (S j y)) :
    ∃ P : I → E →L[𝕜] E,
      (∀ i x y, inner 𝕜 (P i x) y = B i x y) ∧
      (∀ i x y, inner 𝕜 (P i x) y = inner 𝕜 x (P i y)) ∧
      (∀ i x, 0 ≤ RCLike.re (inner 𝕜 (P i x) x)) ∧
      (∀ x, ∑ i, P i x = x) ∧ (∀ i j x, P i (T j x) = T j (P i x)) := by
  let P := fun i => continuousLinearMapOfBilin (B i)
  have eval (i : I) (x y : E) : inner 𝕜 (P i x) y = B i x y :=
    continuousLinearMapOfBilin_apply _ _ _
  refine ⟨P, eval, ?_, ?_, ?_, ?_⟩
  · intro i x y
    rw [eval, sym i x y, ← eval]
    exact inner_conj_symm _ _
  · intro i x
    rw [eval]
    exact pos i x
  · intro x
    apply ext_inner_right 𝕜
    intro y
    rw [sum_inner]
    simp_rw [eval, sumB]
  · intro i j x
    apply ext_inner_right 𝕜
    intro y
    rw [adj, eval, eval, bal]
end CHSH.Quantum.Shared.Boundary
