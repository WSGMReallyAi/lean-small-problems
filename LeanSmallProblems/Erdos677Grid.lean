module

public import LeanSmallProblems.Erdos677

/-!
# Erdős 677 插值网格的对称性

在同一组互异实节点上，考察由总次数小于节点数的多项式得到的加权矩阵。
矩阵及其转置若都能这样表示，则必对称。见 notes/erdos677-factors.md。
-/

@[expose] public section
namespace Erdos677.Grid
open Finset Polynomial

variable {k : ℕ} {t : Fin k → ℝ}

abbrev Term (k : ℕ) := {p : Fin k × Fin k // p.1.val + p.2.val < k}

noncomputable def denom (t : Fin k → ℝ) (i : Fin k) :=
  ∏ j ∈ univ.erase i, (t i - t j)

noncomputable def moment (t : Fin k → ℝ) (a : ℕ) :=
  ∑ i, (t i) ^ a / denom t i

theorem moment_eq (ht : Function.Injective t) {a : ℕ} (ha : a < k) :
    moment t a = if k - 1 = a then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (s := univ) (v := t) ht.injOn
    (P := (X : ℝ[X]) ^ a) (by rw [degree_X_pow,card_univ,Fintype.card_fin]; exact_mod_cast ha)
  simpa only [moment,denom,card_univ,Fintype.card_fin,coeff_X_pow,eval_pow,eval_X] using h.symm

noncomputable def part (t : Fin k → ℝ) (p : Term k) (i j : Fin k) :=
  t i ^ p.val.1.val * t j ^ p.val.2.val / denom t j

private lemma cross (p q : Term k) :
    (∑ i, ∑ j, part t p i j * part t q j i) =
      moment t (p.val.1.val + q.val.2.val) * moment t (q.val.1.val + p.val.2.val) := by
  unfold moment
  rw [sum_mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  unfold part
  rw [pow_add,pow_add]
  ring

private lemma off (ht : Function.Injective t) (p q : Term k) (hne : q ≠ p) :
    (∑ i, ∑ j, part t p i j * part t q j i) = 0 := by
  rw [cross]
  have hp := p.property
  have hq := q.property
  have h : p.val.1.val + q.val.2.val < k - 1 ∨ q.val.1.val + p.val.2.val < k - 1 := by
    by_contra! h
    apply hne
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  rcases h with h | h
  · rw [moment_eq ht (show p.val.1.val + q.val.2.val < k by omega),
      ite_eq_right (by omega),zero_mul]
  · rw [moment_eq ht (show q.val.1.val + p.val.2.val < k by omega),
      ite_eq_right (by omega),mul_zero]

noncomputable def kernel (t : Fin k → ℝ) (c : Term k → ℝ) (i j : Fin k) :=
  ∑ p, c p * part t p i j

/-- 迹的平方和表示。交叉项中至少一个插值矩为零。 -/
theorem trace_square (ht : Function.Injective t) (c : Term k → ℝ) :
    (∑ i, ∑ j, kernel t c i j * kernel t c j i) =
      ∑ p : Term k, (c p * moment t (p.val.1.val + p.val.2.val)) ^ 2 := by
  have pair (p q : Term k) :
      (∑ i, ∑ j, c p * part t p i j * (c q * part t q j i)) =
        c p * c q * ∑ i, ∑ j, part t p i j * part t q j i := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  unfold kernel
  simp only [sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ p, ∑ q, ∑ i, ∑ j, c p * part t p i j * (c q * part t q j i) := by
      conv_lhs =>
        arg 2; ext
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      conv_lhs =>
        arg 2; ext
        rw [sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p _
      rw [sum_eq_single p]
      · rw [pair,cross]; ring
      · intro q _ hn
        rw [pair,off ht p q hn,mul_zero]
      · simp

theorem symmetric (ht : Function.Injective t) (c d : Term k → ℝ)
    (h : ∀ i j, kernel t c j i = kernel t d i j) :
    ∀ i j, kernel t c i j = kernel t c j i := by
  have he (i j : Fin k) : kernel t (c - d) i j = kernel t c i j - kernel t c j i := by
    rw [h i j]
    simp only [kernel,Pi.sub_apply,sub_mul,sum_sub_distrib]
  have hp : 0 ≤ ∑ i, ∑ j, kernel t (c - d) i j * kernel t (c - d) j i := by
    rw [trace_square ht]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have hh : (∑ i, ∑ j, (kernel t c i j - kernel t c j i) ^ 2) ≤ 0 := by
    rw [← neg_nonneg]
    rw [← sum_neg_distrib]
    refine hp.trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [he,he]; ring
  have h0 := le_antisymm hh (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hr := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h0
  intro i j
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (hr i (mem_univ i)) j
    (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- 由行、列分解和两个插值表示，推出两个首项系数具有相同的绝对值。 -/
theorem leading (ht : Function.Injective t) {a b : ℝ}
    (M : Fin k → Fin k → ℝ) (c d : Term k → ℝ)
    (hc : ∀ i j, M i j = kernel t c i j) (hd : ∀ i j, M j i = kernel t d i j)
    (h : ∀ i j, b * (∏ q with M i q = 1, (t j - t q)) =
      a * (∏ q with M q j = 1, (t i - t q)))
    (hne : ∃ i j, M i j ≠ 1) : |a| = |b| := by
  have hs (i j : Fin k) : M i j = M j i :=
    (hc i j).trans ((symmetric ht c d (fun l r ↦ (hc r l).symm.trans (hd l r)) i j).trans
      (hc j i).symm)
  let R (i j : Fin k) := ∏ q with M i q = 1, (t j - t q)
  have he (i j : Fin k) : b * R i j = a * R j i := by
    unfold R
    rw [h]
    congr 2
    ext q
    simp only [mem_filter,mem_univ,true_and,hs q j]
  obtain ⟨i,j,hij⟩ := hne
  have hn : R i j ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro q hq
    apply sub_ne_zero.mpr
    intro heq
    exact hij (ht heq ▸ (mem_filter.mp hq).2)
  apply sq_eq_sq₀ (abs_nonneg a) (abs_nonneg b) |>.mp
  rw [sq_abs,sq_abs]
  apply mul_right_cancel₀ hn
  linear_combination -b * he i j - a * he j i

end Erdos677.Grid
