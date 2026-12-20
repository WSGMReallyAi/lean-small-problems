module

public import LeanSmallProblems.CHSH.RankReduction

/-!
# The weighted projection score as a linear functional of the effects
The map f may take values in an arbitrary real inner product space. Only the
direction space is finite-dimensional.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open LinearMap Module
namespace CHSH.Quantum.Rank

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ E]

def gram (f : E →ₗ[ℝ] H) : EndR E :=
  let b := stdOrthonormalBasis ℝ E
  ∑ i, ((innerₗ H (f (b i))).comp f).smulRight (b i)

lemma gram_eq (f : E →ₗ[ℝ] H) (x y : E) : ⟪x, gram f y⟫ = ⟪f x, f y⟫ := by
  let b := stdOrthonormalBasis ℝ E
  conv => rhs; arg 2; rw [← b.sum_repr' x]
  simp only [gram, b, LinearMap.sum_apply, inner_sum, real_inner_smul_right, map_sum, map_smul,
    sum_inner, real_inner_smul_left, LinearMap.smulRight_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm x, mul_comm]
  rfl

def test (f : E →ₗ[ℝ] H) : EndR E →ₗ[ℝ] ℝ :=
  (trace ℝ E).comp ((gram f).compRight ℝ)

lemma test_eq (f : E →ₗ[ℝ] H) (M : EndR E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    test f M = ∑ i, ⟪f (b i), f (M (b i))⟫ := by
  change trace ℝ E ((gram f).comp M) = _
  rw [trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply, gram_eq]

@[simp] lemma test_outer (f : E →ₗ[ℝ] H) (x : E) :
    test f (outer x x) = ⟪f x, f x⟫ := by
  have eq : (gram f).comp (outer x x) = (innerₗ E x).smulRight (gram f x) := by
    ext z
    simp only [LinearMap.comp_apply, outer_apply, map_smul, LinearMap.smulRight_apply]
    rfl
  change trace ℝ E ((gram f).comp (outer x x)) = _
  rw [eq, trace_smulRight]
  exact gram_eq f x x

lemma test_le {f g : E →ₗ[ℝ] H} {M : EndR E} (hm : M.IsPositive)
    {c : ℝ} (h : ∀ x, ⟪x, x⟫ = 1 → ⟪f x, f x⟫ ≤ ⟪g x, g x⟫ + c) :
    test f M ≤ test g M + c * trace ℝ E M := by
  let b := hm.1.eigenvectorBasis rfl
  rw [test_eq _ _ b, test_eq _ _ b, trace_eq_sum_inner _ b, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hu : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
  let t := hm.1.eigenvalues rfl i
  have he : M (b i) = t • b i := hm.1.apply_eigenvectorBasis rfl i
  have ht := hm.inner_nonneg_right (b i)
  rw [he, real_inner_smul_right, hu, mul_one] at ht
  simp only [he, map_smul, real_inner_smul_right, hu, mul_one]
  linarith only [mul_le_mul_of_nonneg_left (h (b i) hu) ht]

lemma test_pos (f : E →ₗ[ℝ] H) {M : EndR E} (hm : M.IsPositive) :
    0 ≤ test f M := by
  have h := test_le (f := (0 : E →ₗ[ℝ] H)) (g := f) (c := 0) hm
    (fun x _ => by simp)
  rw [test_eq 0 M (stdOrthonormalBasis ℝ E)] at h
  simpa using h

variable {I : Type*} [Fintype I]

def total (f : I → E →ₗ[ℝ] H) : (I → EndR E) →ₗ[ℝ] ℝ :=
  ∑ i, (test (f i)).comp (LinearMap.proj i)

lemma total_eq (f : I → E →ₗ[ℝ] H) (M : I → EndR E) :
    total f M = ∑ i, test (f i) (M i) := by
  simp [total, LinearMap.sum_apply]

/-- All non-active blocks are controlled without slack. -/
lemma total_le [DecidableEq I] {τ : I → ℝ} {M : I → EndR E} (hm : M ∈ slice τ)
    {f : I → E →ₗ[ℝ] H} (g : E →ₗ[ℝ] H) (k : I) {c : ℝ}
    (hc : test g LinearMap.id + c = 1)
    (h : ∀ i, test (f i) (M i) ≤ test g (M i) + if i = k then c else 0)
    : total f M ≤ 1 := by
  rw [total_eq]
  have h0 := test_pos g hm.2.2
  rw [slack, map_sub, map_sum] at h0
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)] at hs
  linarith

end CHSH.Quantum.Rank
