module

public import LeanSmallProblems.CHSH.ProjectedSpin

/-!
# A three-dimensional bound for any finite family of mutually commuting receivers
Only the crossed vector identity between different receiver subspaces is needed.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open LinearMap Module
namespace CHSH.Quantum.Rank

variable {E H I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : E →ₗ[ℝ] EndR H} (w : H)

lemma proj_max (A : E →ₗ[ℝ] EndR H) (L : Submodule ℝ H) [FiniteDimensional ℝ L]
    (n : E) {x : H} (hx : x ∈ L) (he : ⟪x, A n w⟫ = ⟪x, x⟫) :
    ⟪x, x⟫ ≤ ⟪proj A w L n, proj A w L n⟫ := by
  have h := real_inner_self_nonneg (x := x - proj A w L n)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x (proj A w L n),
    ← proj_eq A w L n hx, he] at h
  linarith

variable [FiniteDimensional ℝ E] [Fintype I]
    (U : I → Submodule ℝ H) [∀ i, FiniteDimensional ℝ (U i)]

lemma low_rank (ha : SpinData A) (hw : ⟪w, w⟫ = 1)
    (cross : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, Cross A x y)
    {τ : I → ℝ} {M : I → EndR E} (hm : M ∈ slice τ) (hτ : ∀ i, τ i ≤ 1)
    (k : I) (hk : ∀ i, i ≠ k → finrank ℝ (range (M i)) ≤ 1) :
    total (fun i => proj A w (U i)) M ≤ 1 := by
  classical
  have sel (i : I) : ∃ n : E, i ≠ k → M i = trace ℝ E (M i) • outer n n := by
    by_cases hi : i = k
    · exact ⟨0, fun ne => (ne hi).elim⟩
    rcases single (hk i hi) (hm.1 i).1 with h | ⟨n, _, h⟩
    · exact ⟨0, fun _ => by rw [h, map_zero, zero_smul]⟩
    exact ⟨n, fun _ => h⟩
  choose n hn using sel
  let p := fun i => proj A w (U i) (n i)
  let s := p '' {i | i ≠ k}
  let L := Submodule.span ℝ s
  have sf : s.Finite := (Set.toFinite _).image p
  let : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ sf
  have pm (i) : p i ∈ U i := proj_mem _ _ _ _
  have group (x : H) (hx : x ∈ L) (y : H) (hy : y ∈ L) : Cross A x y := by
    apply span_right _ hy
    rintro _ ⟨j, _, rfl⟩
    apply Cross.symm
    apply span_right _ hx
    rintro _ ⟨i, _, rfl⟩
    by_cases h : j = i
    · subst j
      exact ha.diag _
    exact cross j i h _ (pm j) _ (pm i)
  have other (x : H) (hx : x ∈ U k) (y : H) (hy : y ∈ L) : Cross A x y := by
    apply span_right _ hy
    rintro _ ⟨i, hi, rfl⟩
    exact cross k i (Ne.symm hi) _ hx _ (pm i)
  apply total_le hm (proj A w L) k (residual_budget w L ha group hw)
  intro i
  by_cases hi : i = k
  · subst i
    rw [ite_eq_left rfl]
    apply (test_le (hm.1 k) (active w L ha group (U k) other)).trans
    rw [hm.2.1]
    exact add_le_add le_rfl (mul_le_of_le_one_right real_inner_self_nonneg (hτ k))
  rw [ite_eq_right hi, add_zero]
  have px : p i ∈ L := Submodule.subset_span (show p i ∈ s from ⟨i, hi, rfl⟩)
  have bound := proj_max w A L (n i) px (proj_sq A w (U i) (n i))
  have nonneg : 0 ≤ trace ℝ E (M i) := by
    rw [trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
    exact Finset.sum_nonneg fun _ _ => (hm.1 i).inner_nonneg_right _
  rw [hn i hi, map_smul, map_smul, test_outer, test_outer]
  exact mul_le_mul_of_nonneg_left bound nonneg

theorem projection_bound (dim : finrank ℝ E = 3) (ha : SpinData A) (hw : ⟪w, w⟫ = 1)
    (cross : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, Cross A x y)
    {τ : I → ℝ} {M : I → EndR E} (hm : M ∈ slice τ) (hτ : ∀ i, τ i ≤ 1)
    (ht : ∑ i, τ i ≤ 2) :
    total (fun i => proj A w (U i)) M ≤ 1 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => simp [total_eq]
  | inr h =>
    by_contra! bad
    obtain ⟨σ, Y, hy, cap, _, uniq, gt⟩ := reduce dim _ hm hτ ht bad
    apply gt.not_ge
    by_cases e : ∃ k, 2 ≤ finrank ℝ (range (Y k))
    · obtain ⟨k, hk⟩ := e
      apply low_rank w U ha hw cross hy cap k
      intro i hi
      exact Nat.le_of_not_gt fun h => hi (uniq i k h hk)
    · push Not at e
      exact low_rank w U ha hw cross hy cap (Classical.choice h)
        (fun i _ => Nat.le_of_lt_succ (e i))

end CHSH.Quantum.Rank
