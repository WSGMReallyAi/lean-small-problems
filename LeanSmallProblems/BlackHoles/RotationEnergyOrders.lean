module
public import LeanSmallProblems.BlackHoles.RotationEnergyRadius

/-! # From ordered products of lower orders to the uniform radius
No convergence is required when passing from the coefficient bounds to
the majorant. Nonlinear monomials only involve strictly lower orders. -/
@[expose] public section
noncomputable section
namespace RotationEnergyOrders
open Finset RotationSeries RotationEnergyRadius

def cost (k : ℕ) : ℝ :=
  if k = 2 then 401 else if k = 3 then 736 else 1408 * 2 ^ (k - 4)

theorem cost_pos (k : ℕ) : 0 ≤ cost k := by
  unfold cost
  split_ifs <;> positivity

theorem expansion {s : ℝ} (hs : s < 1 / 2) (m : ℕ) :
    (∑ k ∈ Icc 2 (m + 3), cost k * s ^ k) +
      1408 * s ^ 4 * (2 * s) ^ m / (1 - 2 * s) = tail s := by
  have h : 0 < 1 - 2 * s := by linarith
  induction m with
  | zero =>
    rw [exact_tail _ hs, show (Icc 2 (0+3) : Finset ℕ) = {2, 3} by
      ext i; simp; omega]
    norm_num [cost]
    rw [eq_div_iff h.ne', add_mul, div_mul_cancel₀ _ h.ne']
    ring
  | succ m ih =>
    rw [show m.succ + 3 = (m + 3) + 1 by omega,
      sum_Icc_succ_top (by omega : 2 ≤ (m + 3) + 1), ← ih]
    rw [show cost (m + 3 + 1) = 1408 * 2 ^ m by simp [cost, show m+3+1 ≠ 2 by omega,
      show m+3+1 ≠ 3 by omega, show m+3+1-4=m by omega]]
    rw [add_assoc]
    congr 1
    rw [show m + 3 + 1 = m + 4 by omega, pow_add, pow_succ, mul_pow]
    rw [eq_div_iff h.ne', add_mul, div_mul_cancel₀ _ h.ne']
    ring

theorem finite_bound {s : ℝ} (hs : 0 ≤ s) (ht : s < 1 / 2) (N : ℕ) :
    ∑ k ∈ Icc 2 N, cost k * s ^ k ≤ tail s := by
  rw [← expansion ht N]
  have hh : 0 < 1 - 2 * s := by linarith
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega : N ≤ N + 3))
    (fun k _ _ => mul_nonneg (cost_pos _) (pow_nonneg hs _))).trans
      (le_add_of_nonneg_right (by positivity))

def row (c : ℕ → ℝ) (k n : ℕ) := ∑ i ∈ parts k n, ∏ j, c (i j - 1)

variable {c : ℕ → ℝ}

theorem shift (c : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Icc 1 N, c (j - 1) = ∑ j ∈ range N, c j := by
  refine sum_bij (fun j _ => j - 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp at hi ⊢
    omega
  · intro i hi j hj h
    simp at hi hj
    omega
  · intro j hj
    simp at hj
    exact ⟨j + 1, by simp; omega, by omega⟩

theorem rows (hc : ∀ n, 0 ≤ c n) {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∑ n ∈ Icc 1 (N + 1), row c k n ≤ (∑ j ∈ range N, c j) ^ k := by
  let f := fun i : Fin k → ℕ => ∏ j, c (i j - 1)
  have h := sum_le_sum_of_subset_of_nonneg (f := f)
    (filter_subset (fun i => deg i ∈ Icc 1 (N + 1)) (box k N))
    (fun _ _ _ => prod_nonneg fun _ _ => hc _)
  rw [← sum_fiberwise_eq_sum_filter] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · exact sum_le_sum fun n hn => by rw [row, enlarge hk (mem_Icc.mp hn).2]
  · rw [← shift, show (∑ j ∈ Icc 1 N, c (j - 1)) ^ k =
      ∏ _ : Fin k, ∑ j ∈ Icc 1 N, c (j - 1) by simp, prod_univ_sum]
    rfl

variable {q d B r : ℝ}

/-- c(n-1) includes the factor r^n; the input is a separate estimate for
each order, with the outer sum only up to the order under consideration. -/
def Orders (c : ℕ → ℝ) (q d B r : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → c (n - 1) ≤
    (if n = 1 then (1 + 30 * B) * d * r / q else 0) +
    B * ∑ k ∈ Icc 2 n, cost k * row c k n

theorem recursion (hc : ∀ n, 0 ≤ c n) (hb : 4 ≤ B) (ho : Orders c q d B r) :
    Recursion c q d B r := by
  intro N hN
  have hb' : 0 < B := by linarith
  have ht : (∑ j ∈ range N, c j) < 1 / 2 := by
    refine lt_of_le_of_lt hN ?_
    rw [cap, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [← shift c (N + 1)]
  refine le_trans (sum_le_sum fun n hn => ho n (mem_Icc.mp hn).1) ?_
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (by simp), ← mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb'.le)
  refine le_trans ?_ (finite_bound (sum_nonneg fun i _ => hc i) ht (N + 1))
  have hr (k n : ℕ) : 0 ≤ cost k * row c k n :=
    mul_nonneg (cost_pos _) (sum_nonneg fun i _ => prod_nonneg fun j _ => hc _)
  refine le_trans (sum_le_sum fun n hn => sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (mem_Icc.mp hn).2) (fun k _ _ => hr k n)) ?_
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (rows hc (mem_Icc.mp hk).1 N) (cost_pos k)

theorem convergence (hq : 0 < q) (hd : 0 < d) (hB : 4 ≤ B) (hr : r ≤ radius q d B)
    (hc : ∀ n, 0 ≤ c n) (ho : Orders c q d B r) :
    Summable c ∧ ∑' n, c n ≤ cap B :=
  majorant hq hd hB hr hc (recursion hc hB ho)

end RotationEnergyOrders
