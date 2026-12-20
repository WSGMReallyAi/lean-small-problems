module

public import LeanSmallProblems.CHSH.CapSquare

/-!
# Complete family of tests for a cap

Finite sums suffice to distinguish every table outside the union of branches.
The direction signs and the weights may be chosen independently.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set OnePoint
namespace CHSH.Quantum.Cap

variable {J I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orient (n : J → E) (unit : ∀ i, ⟪n i, n i⟫ = 1)
    {z : E} (hz : ‖z‖ = 1) (fit : ∀ i, 1 / 2 ≤ ⟪n i, z⟫ ^ 2) :
    ∃ m : J → E, (∀ i x, ⟪m i, x⟫ ^ 2 = ⟪n i, x⟫ ^ 2) ∧
      ∀ i j, 0 ≤ ⟪m i, m j⟫ := by
  let m := fun i => if 0 ≤ ⟪n i, z⟫ then n i else -n i
  have eq (i) (x : E) : ⟪m i, x⟫ ^ 2 = ⟪n i, x⟫ ^ 2 := by
    unfold m
    split <;> simp
  have u (i) : ⟪m i, m i⟫ = 1 := by
    unfold m
    split <;> simp only [inner_neg_left, inner_neg_right, neg_neg, unit]
  have lo (i) : √(1/2) ≤ ⟪m i, z⟫ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨?_, (fit i).trans_eq (eq i z).symm⟩
    unfold m
    split
    · assumption
    · rw [inner_neg_left]; linarith
  refine ⟨m, eq, fun i j => ?_⟩
  have cs := real_inner_mul_inner_self_le (m i + m j) z
  rw [real_inner_self_eq_norm_sq (x := z), hz, inner_add_left, inner_add_left,
    inner_add_right, inner_add_right, real_inner_comm (m i) (m j), u, u] at cs
  have lower := pow_le_pow_left₀ (by positivity) (add_le_add (lo i) (lo j)) 2
  linarith only [cs, lower, Real.sq_sqrt (show (0:ℝ) ≤ 1 / 2 by norm_num)]

variable [DecidableEq I] (o : J → I) (n : J → E) (t : J → ℝ)

section Finite
variable [Fintype J]

def Tests : Prop :=
  ∀ μ : J → ℝ, (∀ j, 0 ≤ μ j) →
    (∀ x, ∑ j, μ j * ⟪n j, x⟫ ^ 2 ≤ ‖x‖ ^ 2) →
    (∀ i, Rank.mass o μ i ≤ 1) → ∑ j, μ j * t j ^ 2 ≤ 1

theorem necessary (h : Fits o n (fun j => t j ^ 2)) : Tests o n t := by
  classical
  obtain ⟨k, x, hx⟩ := (fits_iff o n t).mp h
  intro μ hp hm hi
  apply Balance.weighted μ hp hm _ hx
  by_cases e : ∃ i : I, k = ↑i
  · obtain ⟨i, rfl⟩ := e
    simpa only [Rank.mass, OnePoint.some_eq_iff, eq_comm] using hi i
  push Not at e
  simp [e]

omit [DecidableEq I] in
lemma normalize_bound (a : J → ℝ) {h : ℝ} (hp : 0 < h)
    (b : ∀ x : E, ‖x‖ ≤ 1 → ∑ j, a j * ⟪n j, x⟫ ^ 2 ≤ h) (x : E) :
    ∑ j, a j / h * ⟪n j, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  by_cases e : x = 0
  · simp [e]
  have pos := norm_pos_iff.mpr e
  have le := b (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ pos.ne'])
  simp only [real_inner_smul_right, mul_pow, mul_left_comm (a _) (‖x‖ ^ 2)⁻¹,
    ← Finset.mul_sum, inv_pow] at le
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_le_iff₀ hp]
  exact (inv_mul_le_iff₀ (by positivity)).mp le

theorem sufficient [FiniteDimensional ℝ E] (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {z : E} (hz : ‖z‖ = 1) (fit : ∀ i, 1 / 2 ≤ ⟪n i, z⟫ ^ 2)
    (tests : Tests o n t) : Fits o n (fun j => t j ^ 2) := by
  obtain ⟨m, eq, acute⟩ := orient n unit hz fit
  have hc := fits_convex o m acute hz (fun j => (fit j).trans_eq (eq j z).symm)
  simp only [Fits, eq] at hc
  have hn (v : J → ℝ) (hv : ∀ j, v j ≤ 0) : Fits o n v := by
    refine ⟨∞, 0, by simp, fun j => (hv j).trans ?_⟩
    simpa using flag_pos ∞ (o j)
  by_contra bad
  obtain ⟨a, h, ha, pos, le, gt⟩ := separate hc (fits_closed o n) hn bad
  have mb (x : E) (hx : ‖x‖ ≤ 1) : ∑ j, a j * ⟪n j, x⟫ ^ 2 ≤ h := by
    refine le (fun j => ⟪n j, x⟫ ^ 2) ⟨∞, x, hx, fun j => le_add_of_nonneg_right ?_⟩
    exact mul_nonneg (flag_pos _ _) (by nlinarith [norm_nonneg x])
  have per (i : I) : Rank.mass o (fun j => a j / h) i ≤ 1 := by
    have b := le (fun j => flag ↑i (o j)) ⟨↑i, 0, by simp, fun j => by simp⟩
    have eq' (j : J) : flag ↑i (o j) = if o j = i then 1 else 0 := by
      split
      · exact flag_eq (by simp [*])
      · rename_i ne
        exact flag_ne (fun e => ne (OnePoint.coe_injective e).symm)
    simp only [eq', mul_ite, mul_one, mul_zero] at b
    have e : Rank.mass o (fun j => a j / h) i = Rank.mass o a i / h := by
      simp only [Rank.mass, Finset.sum_div, ite_div, zero_div]
    rw [e, div_le_iff₀ pos, one_mul]
    exact b
  have r := tests _ (fun j => div_nonneg (ha j) pos.le) (normalize_bound n a pos mb) per
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_le_iff₀ pos, one_mul] at r
  exact gt.not_ge r

/-- Finite tests use only the span of the tested axes and the cap center. -/
theorem finite_iff (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {z : E} (hz : ‖z‖ = 1) (fit : ∀ i, 1 / 2 ≤ ⟪n i, z⟫ ^ 2) :
    Fits o n (fun j => t j ^ 2) ↔ Tests o n t := by
  refine ⟨necessary o n t, fun h => ?_⟩
  let L := Submodule.span ℝ (insert z (range n))
  let _ : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ
    ((finite_range n).insert z)
  let m : J → L := fun j => ⟨n j, Submodule.subset_span (mem_insert_of_mem _ (mem_range_self _))⟩
  let v : L := ⟨z, Submodule.subset_span (mem_insert _ _)⟩
  have test : Tests o m t := by
    intro μ hp hm per
    refine h μ hp (fun x => ?_) per
    have b := (hm (L.orthogonalProjectionOnto x)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (L.norm_orthogonalProjectionOnto_apply_le x) 2)
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at b
    exact b
  obtain ⟨k, x, hx, he⟩ := sufficient o m t unit (z := v) hz fit test
  exact ⟨k, x.val, hx, he⟩

end Finite
end CHSH.Quantum.Cap
