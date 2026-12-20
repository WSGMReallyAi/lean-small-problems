module
public import LeanSmallProblems.CHSH.SharedCover
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Contractive transfer and eliminating redundant response slots

All coefficients and column budgets are preserved, even if the dimensions
of the two tables differ. The quadratic-form inequality is Gram domination.
-/
@[expose] public section
noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Shared.Reduce

variable {I J E F V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [AddCommGroup V] [Module ℝ V]

theorem factor [FiniteDimensional ℝ V] (X : V →ₗ[ℝ] E) (Y : V →ₗ[ℝ] F)
    (h : ∀ c, ‖X c‖ ≤ ‖Y c‖) :
    ∃ T : F →ₗ[ℝ] E, (∀ v, ‖T v‖ ≤ ‖v‖) ∧ ∀ c, T (Y c) = X c := by
  obtain ⟨g, hg⟩ := Y.rangeRestrict.exists_rightInverse_of_surjective Y.range_rangeRestrict
  have sec (u : Y.range) : Y (g u) = (u : F) := by
    exact congrArg Subtype.val (LinearMap.congr_fun hg u)
  let P := Y.range.orthogonalProjectionOnto
  refine ⟨X.comp (g.comp P.toLinearMap), ?_, ?_⟩
  · intro v
    change ‖X (g (P v))‖ ≤ ‖v‖
    apply (h _).trans
    rw [sec]
    exact Y.range.norm_orthogonalProjectionOnto_apply_le v
  · intro c
    have pc : P (Y c) = Y.rangeRestrict c :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (Y.rangeRestrict c)
    change X (g (P (Y c))) = X c
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero]
    refine le_antisymm ((h _).trans ?_) (norm_nonneg _)
    rw [map_sub, pc, sec]
    change ‖Y c - Y c‖ ≤ 0
    simp

variable [Fintype I]

def lin (x : I → E) : (I → ℝ) →ₗ[ℝ] E where
  toFun c := ∑ i, c i • x i
  map_add' c d := by simp [add_smul, sum_add_distrib]
  map_smul' t c := by simp [mul_smul, smul_sum]

def form (x : I → E) (c : I → ℝ) : ℝ :=
  ∑ i, ∑ j, (c i * c j) * ⟪x i, x j⟫

lemma norm_form (x : I → E) (c : I → ℝ) : ‖lin x c‖ ^ 2 = form x c := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪∑ i, c i • x i, ∑ j, c j • x j⟫ = _
  simp only [form, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm (x i) (x j)]

theorem gram_iff (x : I → E) (y : I → F) :
    (∀ c, form x c ≤ form y c) ↔
    ∃ T : F →ₗ[ℝ] E, (∀ v, ‖T v‖ ≤ ‖v‖) ∧ ∀ i, T (y i) = x i := by
  classical
  constructor
  · intro h
    have u (c : I → ℝ) : ‖lin x c‖ ≤ ‖lin y c‖ := by
      have a := h c
      rw [← norm_form, ← norm_form] at a
      nlinarith [norm_nonneg (lin y c)]
    obtain ⟨T,t,g⟩ := factor _ _ u
    refine ⟨T,t,fun i => ?_⟩
    simpa [lin, ite_smul] using g (fun j => if j = i then 1 else 0)
  · rintro ⟨T,t,g⟩ c
    rw [← norm_form, ← norm_form]
    have eq : T (lin y c) = lin x c := by simp [lin, map_sum, g]
    rw [← eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (t _) _

/-- Columns may carry both weighted responses and individual errors. -/
theorem transfer [Fintype J] (x : I → E) (y : I → F)
    (h : ∀ c, form x c ≤ form y c)
    (A : I → J → ℝ) (r : J → ℝ) (z : J → F)
    (hz : ∀ j, ‖z j‖ ≤ r j) (hy : ∀ i, y i = ∑ j, A i j • z j) :
    ∃ w : J → E, (∀ j, ‖w j‖ ≤ r j) ∧ ∀ i, x i = ∑ j, A i j • w j := by
  obtain ⟨T,t,g⟩ := (gram_iff x y).mp h
  refine ⟨fun j => T (z j), fun j => (t _).trans (hz j), fun i => ?_⟩
  rw [← g i, hy i, map_sum]
  simp only [map_smul]

/-- Zero denotes unrelated rows, and ±1 the sign of a linked pair. -/
structure Pattern (I : Type*) where
  link : I → I → ℝ
  diag : ∀ i, link i i = 1
  bound : ∀ i j, |link i j| ≤ 1
  chain : ∀ i j k, link i j ≠ 0 → link i k = link i j * link j k

def Pattern.realizes (p : Pattern I) (x : I → E) : Prop :=
  (∀ i, ‖x i‖ ≤ 1) ∧ ∀ i j, p.link i j ≠ 0 → x i = p.link i j • x j

def Pattern.refines (q p : Pattern I) : Prop :=
  ∀ i j, q.link i j ≠ 0 → p.link i j = q.link i j

omit [Fintype I] in
theorem inclusion (p q : Pattern I) (e : E) (norm : ‖e‖ = 1) :
    (∀ x : I → E, p.realizes x → q.realizes x) ↔ q.refines p := by
  constructor
  · intro h i j hij
    let x (r : I) := p.link r j • e
    have good : p.realizes x := by
      constructor
      · intro r
        simpa [x, norm_smul, norm, Real.norm_eq_abs] using p.bound r j
      · intro r t hr
        simp only [x, p.chain r t j hr, mul_smul]
    have u := (h x good).2 i j hij
    simp only [x, p.diag, one_smul] at u
    have z := congrArg (fun v : E => ‖v‖) (sub_eq_zero.mpr u)
    rw [← sub_smul, norm_smul, norm, mul_one, norm_zero, Real.norm_eq_abs,
      abs_eq_zero, sub_eq_zero] at z
    exact z
  · intro h x hx
    refine ⟨hx.1, fun i j hij => ?_⟩
    have e := h i j hij
    rw [← e]
    exact hx.2 i j (e ▸ hij)

omit [Fintype I] in
lemma exposed (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) (h : 1 ≤ ⟪x, y⟫) :
    y = x := by
  have q := norm_sub_sq_real x y
  rw [hx] at q
  have : ‖x-y‖ = 0 := by nlinarith [norm_nonneg y, norm_nonneg (x-y)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

omit [Fintype I] in
theorem rigid [Fintype J] (w : J → ℝ) (x : I → E) (v : J → I → E)
    (hw : ∀ j, 0 ≤ w j) (total : ∑ j, w j = 1)
    (unit : ∀ i, ‖x i‖ = 1) (ball : ∀ j i, ‖v j i‖ ≤ 1)
    (mix : ∀ i, x i = ∑ j, w j • v j i) {j : J} (pos : 0 < w j) :
    v j = x := by
  funext i
  have small (a : J) : ⟪x i, v a i⟫ ≤ 1 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [unit, one_mul]
    exact ball a i
  have all : ∑ a, w a * ⟪x i, v a i⟫ = 1 := by
    simp only [← real_inner_smul_right, ← inner_sum, ← mix, real_inner_self_eq_norm_sq, unit,
      one_pow]
  apply exposed _ _ (unit i) (ball j i)
  by_contra! h
  have bad : ∑ a, w a * ⟪x i, v a i⟫ < ∑ a, w a := by
    apply sum_lt_sum
    · exact fun a _ => mul_le_of_le_one_right (hw a) (small a)
    · exact ⟨j, mem_univ _, by nlinarith⟩
  linarith

end CHSH.Quantum.Shared.Reduce
