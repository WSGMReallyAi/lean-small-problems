module
public import LeanSmallProblems.CHSH.SharedStitch

/-! # Short tags for arbitrary spectator alphabets

A hash-dependent measurement is allowed to depend on the entire function.
The frame bound uses only pairwise collision probabilities.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared.Tag

variable {H A B S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype A] [Fintype B] [Fintype S]

section
variable [DecidableEq B]

def entry (c : ℝ) (b z : B) : ℝ := (if z = b then 1 else 0) - c

lemma row {c : ℝ} (hc : Fintype.card B * c = 1) (b d : B) :
    ∑ z, entry c b z * entry c d z = (if b = d then 1 else 0) - c := by
  unfold entry
  simp only [sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, one_mul, zero_mul,
    mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, hc]
  by_cases h : d = b
  · subst d; simp
  simp [h, Ne.symm h]


omit [Fintype A] in
lemma gram [DecidableEq A] {c : ℝ} (hc : Fintype.card B * c = 1)
    (p : S → ℝ) (f : S → A → B) (one : ∑ s, p s = 1)
    (coll : ∀ i j, i ≠ j → ∑ s, p s * (if f s i = f s j then (1 : ℝ) else 0) = c)
    (i j : A) :
    ∑ s, p s * ∑ z, entry c (f s i) z * entry c (f s j) z =
      if i = j then 1 - c else 0 := by
  simp_rw [row hc, mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul]
  by_cases h : i = j
  · subst j
    simp [one]
  · rw [coll i j h, ite_eq_right h, sub_self]

end

/-- Bessel estimate, with a general weighted orthogonal kernel. -/
theorem frame [DecidableEq A] (p : S → ℝ) (k : S → B → A → ℝ)
    (u : S → B → H) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ s, 0 ≤ p s)
    (gram : ∀ i j, ∑ s, p s * ∑ b, k s b i * k s b j = if i = j then 1 - c else 0) :
    ∑ i, ‖∑ s, p s • ∑ b, k s b i • u s b‖ ^ 2 ≤
    ∑ s, p s * ∑ b, ‖u s b‖ ^ 2 := by
  let y (i : A) := ∑ s, p s • ∑ b, k s b i • u s b
  let v (s : S) (b : B) := ∑ i, k s b i • y i
  have pair (s : S) : ∑ b, ⟪v s b, u s b⟫ = ∑ i, ⟪y i, ∑ b, k s b i • u s b⟫ := by
    simp only [v, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [sum_comm]
  have cross : ∑ s, p s * ∑ b, ⟪v s b, u s b⟫ = ∑ i, ‖y i‖ ^ 2 := by
    simp_rw [pair, mul_sum, ← real_inner_smul_right]
    rw [sum_comm]
    simp only [← inner_sum, ← real_inner_self_eq_norm_sq, y]
  have diag (i : A) : ∑ s, p s * ∑ b, k s b i * ⟪y i, v s b⟫ =
      (1-c) * ‖y i‖ ^ 2 := by
    simp only [v, inner_sum, real_inner_smul_right, mul_sum]
    conv_lhs =>
      enter [2, s]
      rw [sum_comm]
    rw [sum_comm]
    simp_rw [← mul_assoc, ← sum_mul]
    have g (j : A) : ∑ s, ∑ b, p s * k s b i * k s b j = if i = j then 1 - c else 0 := by
      simpa only [mul_sum, mul_assoc] using gram i j
    simp [g, ite_mul]
  have energy : ∑ s, p s * ∑ b, ‖v s b‖ ^ 2 = (1-c) * ∑ i, ‖y i‖ ^ 2 := by
    have a (s : S) (b : B) : ‖v s b‖ ^ 2 = ∑ i, k s b i * ⟪y i, v s b⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 1 [show v s b = ∑ i, k s b i • y i from rfl]
      simp only [sum_inner, real_inner_smul_left]
    simp_rw [a]
    conv_lhs =>
      enter [2, s, 2]
      rw [sum_comm]
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [← mul_sum]
    simp_rw [diag, mul_sum]
  have z := sum_le_sum (s := univ) fun s _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun b _ =>
      Batch.young (v s b) (u s b)) (hp s)
  simp only [← mul_sum, sum_add_distrib, mul_add] at z
  simp_rw [mul_left_comm (p _) 2, ← mul_sum, cross, energy] at z
  change ∑ i, ‖y i‖ ^ 2 ≤ _
  nlinarith [mul_nonneg hc (sum_nonneg (s := univ) fun i _ => sq_nonneg ‖y i‖)]

/-- Apply the kernel to a partition of a vector. The partition can depend
on the seed, including its values at labels other than the tested label. -/
theorem tag_bound [DecidableEq B] (p : S → ℝ) (f : S → A → B)
    (u : S → B → H) (x : H) {c : ℝ}
    (hc : Fintype.card B * c = 1) (nonneg : 0 ≤ c)
    (one : ∑ s, p s = 1) (hp : ∀ s, 0 ≤ p s)
    (coll : ∀ i j, i ≠ j → ∑ s, p s * (if f s i = f s j then (1 : ℝ) else 0) = c)
    (mass : ∀ s, ∑ b, u s b = x)
    (energy : ∀ s, ∑ b, ‖u s b‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∑ i, ‖(∑ s, p s • u s (f s i)) - c • x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have part (i : A) (s : S) :
      ∑ b, entry c (f s i) b • u s b = u s (f s i) - c • x := by
    simp only [entry, sub_smul, sum_sub_distrib, ← Finset.smul_sum, mass]
    simp [ite_smul]
  have z := frame p (fun s b i => entry c (f s i) b) u nonneg hp (gram hc p f one coll)
  simp_rw [part, smul_sub, sum_sub_distrib, ← Finset.sum_smul, one, one_smul] at z
  apply z.trans
  exact (sum_le_sum (s := univ) fun s _ =>
    mul_le_mul_of_nonneg_left (energy s) (hp s)).trans_eq (by rw [← sum_mul, one, one_mul])

/-- Split a retained vector at the input support. After a transcript
cutoff, only the low input component and the lifted tail can contribute. -/
lemma lifted_tail (bad low high : H) (split : bad = low + high) :
    ‖bad‖ ^ 2 ≤ 2 * ‖low‖ ^ 2 + 2 * ‖high‖ ^ 2 := by
  rw [split, norm_add_sq_real]
  linarith [Batch.young low high]

/-- Average transfer of a projection energy from a sampled state to the
mean state. The squared-distance input will come from relative entropy. -/
theorem transfer (D : H →ₗ[ℝ] H) (v w : H)
    (small : ∀ x, ‖D x‖ ≤ ‖x‖) {r : ℝ} (close : ‖w - v‖ ^ 2 ≤ 2 * r) :
    ‖D w‖ ^ 2 ≤ 2 * ‖D v‖ ^ 2 + 4 * r := by
  have z := lifted_tail (D w) (D v) (D (w - v)) (by rw [map_sub]; abel)
  have d := pow_le_pow_left₀ (norm_nonneg _) (small (w-v)) 2
  linarith

end CHSH.Quantum.Shared.Tag
