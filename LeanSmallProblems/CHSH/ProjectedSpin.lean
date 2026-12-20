module

public import LeanSmallProblems.CHSH.TraceScore

/-!
# Replacing joint spectral conditioning by one finite-dimensional projection
Only vector inner products occur in this argument. The ambient state space
is not assumed finite-dimensional, separable or complete.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open LinearMap Module
namespace CHSH.Quantum.Rank

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Cross (A : E →ₗ[ℝ] EndR H) (x y : H) : Prop :=
  ∀ n m, ⟪A n x, A m y⟫ = ⟪n, m⟫ * ⟪x, y⟫

variable {A : E →ₗ[ℝ] EndR H}

lemma Cross.symm {x y : H} (h : Cross A x y) : Cross A y x := by
  intro n m
  rw [real_inner_comm, h m n, real_inner_comm n m, real_inner_comm x y]

lemma span_right {s : Set H} {x y : H} (h : ∀ z ∈ s, Cross A x z)
    (hy : y ∈ Submodule.span ℝ s) : Cross A x y := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => intro n m; simp
  | add u v _ _ hu hv =>
    intro n m
    rw [map_add, inner_add_right, inner_add_right, hu n m, hv n m, mul_add]
  | smul r u _ hu =>
    intro n m
    rw [map_smul, real_inner_smul_right, real_inner_smul_right, hu n m, mul_left_comm]

structure SpinData (A : E →ₗ[ℝ] EndR H) : Prop where
  sym : ∀ n, (A n).IsSymmetric
  diag : ∀ x, Cross A x x

variable (A) (w : H) (L : Submodule ℝ H) [FiniteDimensional ℝ L]

def proj : E →ₗ[ℝ] H := L.starProjection.toLinearMap.comp (A.flip w)

lemma proj_mem (n : E) : proj A w L n ∈ L :=
  (L.orthogonalProjectionOnto (A n w)).property

lemma proj_eq (n : E) {x : H} (hx : x ∈ L) : ⟪x, A n w⟫ = ⟪x, proj A w L n⟫ := by
  have e := (L.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal
    (K := L) (A n w)) x hx
  rw [inner_sub_right] at e
  exact sub_eq_zero.mp e

lemma proj_sq (n : E) : ⟪proj A w L n, A n w⟫ = ⟪proj A w L n, proj A w L n⟫ :=
  proj_eq A w L n (proj_mem A w L n)

variable [FiniteDimensional ℝ E]

def captured : H :=
  let b := stdOrthonormalBasis ℝ E
  ∑ i, A (b i) (proj A w L (b i))

variable {A}

lemma captured_eq (n : E) {x : H} (hc : ∀ y ∈ L, Cross A x y) :
    ⟪A n x, captured A w L⟫ = ⟪x, proj A w L n⟫ := by
  let b := stdOrthonormalBasis ℝ E
  conv => rhs; arg 3; arg 2; rw [← b.sum_repr' n]
  simp only [captured, b, inner_sum, map_sum, map_smul, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc _ (proj_mem _ _ _ _) n _, real_inner_comm n]

lemma captured_score (ha : SpinData A) :
    ⟪captured A w L, w⟫ = test (proj A w L) LinearMap.id := by
  rw [test_eq _ _ (stdOrthonormalBasis ℝ E)]
  simp only [captured, sum_inner, ha.sym _ _ w, id_apply, proj_sq]

lemma residual_orth (ha : SpinData A) (hc : ∀ x ∈ L, ∀ y ∈ L, Cross A x y)
    (n : E) {x : H} (hx : x ∈ L) : ⟪x, A n (w - captured A w L)⟫ = 0 := by
  rw [← ha.sym, inner_sub_right, captured_eq w L n (hc x hx), ha.sym, proj_eq A w L n hx,
    sub_self]

lemma residual_budget (ha : SpinData A) (hc : ∀ x ∈ L, ∀ y ∈ L, Cross A x y)
    (hw : ⟪w, w⟫ = 1) :
    test (proj A w L) LinearMap.id + ⟪w - captured A w L, w - captured A w L⟫ = 1 := by
  let d := captured A w L
  have h : ⟪d, w - d⟫ = 0 := by
    conv => lhs; arg 2; unfold d captured
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro i _
    rw [ha.sym]
    exact residual_orth w L ha hc _ (proj_mem _ _ _ _)
  change test (proj A w L) LinearMap.id + ⟪w - d, w - d⟫ = 1
  rw [inner_sub_left, h, inner_sub_right, real_inner_comm d w, hw, sub_zero,
    ← captured_score w L ha, add_sub_cancel]

lemma active (ha : SpinData A) (hc : ∀ x ∈ L, ∀ y ∈ L, Cross A x y)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K] (hk : ∀ x ∈ K, ∀ y ∈ L, Cross A x y)
    (n : E) (hn : ⟪n, n⟫ = 1) :
    ⟪proj A w K n, proj A w K n⟫ ≤ ⟪proj A w L n, proj A w L n⟫ +
      ⟪w - captured A w L, w - captured A w L⟫ := by
  let p := proj A w K n
  let q := proj A w L n
  let d := w - captured A w L
  have h : ⟪p, q + A n d⟫ = ⟪p, p⟫ := by
    unfold d q
    rw [inner_add_right, ← ha.sym n p, inner_sub_right,
      captured_eq w L n (hk p (proj_mem _ _ _ _)), ha.sym n p, proj_sq]
    ring
  have z : ⟪q, A n d⟫ = 0 := residual_orth w L ha hc n (proj_mem _ _ _ _)
  have e : ⟪q + A n d, q + A n d⟫ = ⟪q, q⟫ + ⟪d, d⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_comm q (A n d), z,
      ha.diag d n n, hn, one_mul, add_zero, zero_add]
  have v := real_inner_self_nonneg (x := p - (q + A n d))
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm p (q + A n d), h, e] at v
  change ⟪p, p⟫ ≤ ⟪q, q⟫ + ⟪d, d⟫
  linarith

end CHSH.Quantum.Rank
