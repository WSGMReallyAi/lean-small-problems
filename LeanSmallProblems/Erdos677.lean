module

public import Mathlib

/-!
# Erdős Problem 677

记 `M(n, k) = lcm(n+1, …, n+k)`。Erdős 问：是否对所有 `m ≥ n + k` 都有 `M(m, k) ≠ M(n, k)`？

* 来源：<https://www.erdosproblems.com/677>
* 形式化陈述取自 google-deepmind/formal-conjectures：
  <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean>

该问题本身是开放问题，本文件中 `erdos_677` 保留 `sorry`。

## 本文件已在 Lean 中证明的部分结果（均无 `sorry`、无 `native_decide`）

* `prod_dvd_factorial_mul_lcmInterval'`：`(n+1)⋯(n+k) ∣ (k-1)! · M(n,k)`（经部分分式恒等式）。
* `lcmInterval_ne_of_lt`：若 `(k-1)!·M(n,k) < (n+k+1)⋯(n+2k)`，则对所有 `m ≥ n+k` 猜想成立。
* `erdos_677_k_one`、`erdos_677_k_two`：`k = 1, 2` 时猜想成立。
* `erdos_677_k_three_iff`：`k = 3` 的情形等价于丢番图方程
  `(m+1)(m+2)(m+3) = 2(n+1)(n+2)(n+3)`（`m ≥ n+3`，`m` 奇，`n` 偶）无解。
* `erdos_677_k_three_of_chan`：**以 Chan (2025) Theorem 1 为显式假设**，`k = 3` 时猜想成立。
* `erdos_677_k_le_30_n_le_100`：对 `1 ≤ k ≤ 30`、`n ≤ 100` 及所有 `m ≥ n+k`，猜想成立
  （`decide +kernel` 核内计算）。
* `statementFC_imp_strict`：本文件（formal-conjectures）的 `m ≥ n + k` 版本蕴含严格版本
  `m > n + k`。
* `lcmInterval_two_strictMono`：`M(n,2) = (n+1)(n+2)` 严格递增。
* L1 `erdos_677_L1`、L2 `lossFactor_dvd_factorial`、L3 `prod_le_factorial_mul_prod`、
  L4 `lcmInterval_dvd_lcmInterval_diff` 及合并归约 `counterexample_necessary`
  （见 `notes/erdos677.md`）。
* `lcmInterval_four_classification`、`erdos_677_k_four`：**k = 4 完全解决**。若 `n < m` 且
  `M(m,4) = M(n,4)`，则 `(m,n) = (2,1)`（区间重叠），因此 k = 4 时猜想成立。
* `lcmInterval_ne_of_isPrimePow_left`（L1 的对偶）、`erdos_677_boundary_of_lt`（Bertrand，`n < 2k`）。
* `boundary_dvd_lcm`、`boundary_prod_le`（L4 用于边界）：若 `M(n+k,k) = M(n,k)`，则
  `[n+1, n+2k]` 的每个元素都整除 `lcm(1..2k-1)`，且 `2k·C(n+2k,2k) ≤ lcm(1..2k-1)`。
* `lcmUpto_dvd_lcmUpto_half_mul_choose`（Kummer）、`lcmUpto_le_four_pow`：`lcm(1..N) ≤ 4^N`。
* **`erdos_677_boundary`：边界情形 `m = n + k` 对所有 `k ≥ 1`、所有 `n` 成立。**
* **`statementStrict_iff_statementFC`：`m ≥ n + k` 与 `m > n + k` 两种表述等价。**
  erdosproblems.com 原文为 `m ≥ n + k`（与 formal-conjectures 相同）；erdosproblemaday 称 1979 年
  原文为 `m > n + k`，原始论文未核实。等价性说明这一出入不影响结论。
-/

@[expose] public section

namespace Erdos677

open Finset
open scoped Nat

/-- `{n+1, …, n+k}` 的最小公倍数。
与 formal-conjectures 中 `Finset.lcmInterval` 的定义逐字相同。 -/
def lcmInterval {α : Type*} [CommSemiring α] [NormalizedGCDMonoid α]
    [Preorder α] [LocallyFiniteOrder α] (n k : α) : α := (Finset.Ioc n (n + k)).lcm id

/-- Erdős 已知的两组（`k` 不同的）等式。 -/
lemma lcmInterval_eq_example1 : lcmInterval 4 3 = lcmInterval 13 2 ∧
    lcmInterval 3 4 = lcmInterval 19 2 := by decide

/--
**Erdős Problem 677（开放）。** 对所有 `m ≥ n + k`，`M(m, k) ≠ M(n, k)`。
陈述与 formal-conjectures 中的 `Erdos677.erdos_677` 相同。
-/
theorem erdos_677 :
    ∀ (m n k : ℕ), k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k := by
  sorry

/-! ## 基本引理 -/

/-- `Ioc n (n + k)` 上的乘积写成 `range` 上的乘积。 -/
lemma prod_Ioc_eq_prod_range (n k : ℕ) :
    ∏ i ∈ Ioc n (n + k), i = ∏ i ∈ range k, (n + 1 + i) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, prod_Ico_eq_prod_range,
    show n + k + 1 - (n + 1) = k by lia]

lemma prod_Ioc_pos (n k : ℕ) : 0 < ∏ i ∈ Ioc n (n + k), i := by
  rw [prod_Ioc_eq_prod_range]
  exact prod_pos fun _ _ ↦ by lia

lemma lcmInterval_dvd_prod (n k : ℕ) : lcmInterval n k ∣ ∏ i ∈ Ioc n (n + k), i :=
  Finset.lcm_dvd fun _ hi ↦ dvd_prod_of_mem id hi

lemma lcmInterval_pos (n k : ℕ) : 0 < lcmInterval n k :=
  Nat.pos_of_dvd_of_pos (lcmInterval_dvd_prod n k) (prod_Ioc_pos n k)

lemma dvd_lcmInterval {n k i : ℕ} (h₁ : n < i) (h₂ : i ≤ n + k) : i ∣ lcmInterval n k :=
  Finset.dvd_lcm (f := id) (mem_Ioc.2 ⟨h₁, h₂⟩)

/-! ## 部分分式恒等式

`∑_{i=0}^{k} (-1)^i C(k,i) / (x+i) = k! / (x (x+1) ⋯ (x+k))`。 -/

theorem alternating_sum_choose_div (k : ℕ) (x : ℚ) (hx : 0 < x) :
    ∑ i ∈ range (k + 1), (-1 : ℚ) ^ i * (k.choose i) / (x + i) =
      k ! / ∏ i ∈ range (k + 1), (x + i) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ i ∈ range (k + 1 + 1), (-1 : ℚ) ^ i * (k.choose i) / (x + i) =
        ∑ i ∈ range (k + 1), (-1 : ℚ) ^ i * (k.choose i) / (x + i) := by
      rw [sum_range_succ]; simp [Nat.choose_succ_self]
    have hf : ∀ i ∈ range (k + 1),
        (-1 : ℚ) ^ (i + 1) * ((k + 1).choose (i + 1) : ℕ) / (x + ((i + 1 : ℕ) : ℚ)) =
          (-1 : ℚ) ^ (i + 1) * (k.choose (i + 1) : ℕ) / (x + ((i + 1 : ℕ) : ℚ)) -
            (-1 : ℚ) ^ i * (k.choose i : ℕ) / (x + 1 + (i : ℚ)) := by
      intro i _
      rw [Nat.choose_succ_succ']
      push_cast
      ring
    have hrec : ∑ i ∈ range (k + 1 + 1), (-1 : ℚ) ^ i * ((k + 1).choose i) / (x + i) =
        ∑ i ∈ range (k + 1), (-1 : ℚ) ^ i * (k.choose i) / (x + i) -
          ∑ i ∈ range (k + 1), (-1 : ℚ) ^ i * (k.choose i) / ((x + 1) + i) := by
      rw [sum_range_succ' _ (k + 1), sum_congr rfl hf, sum_sub_distrib, ← h1,
        sum_range_succ' (fun i ↦ (-1 : ℚ) ^ i * (k.choose i : ℕ) / (x + (i : ℕ))) (k + 1)]
      simp
      ring
    rw [hrec, ih x hx, ih (x + 1) (by linarith)]
    set A := ∏ i ∈ range (k + 1), (x + (i : ℚ)) with hAdef
    set B := ∏ i ∈ range (k + 1), (x + 1 + (i : ℚ)) with hBdef
    set C := ∏ i ∈ range (k + 1 + 1), (x + (i : ℚ)) with hCdef
    have hA : 0 < A := prod_pos fun i _ ↦ by positivity
    have hB : 0 < B := prod_pos fun i _ ↦ by positivity
    have hC1 : C = A * (x + (k + 1)) := by
      rw [hCdef, prod_range_succ]; push_cast; ring
    have hC2 : C = B * x := by
      rw [hCdef, prod_range_succ']
      push_cast
      simp only [add_zero]
      congr 1
      exact prod_congr rfl fun i _ ↦ by ring
    have hC : 0 < C := by rw [hC2]; positivity
    rw [div_sub_div _ _ hA.ne' hB.ne', div_eq_div_iff (by positivity) hC.ne',
      Nat.factorial_succ]
    push_cast
    linear_combination ((k ! : ℚ) * B) * hC1 - (A * (k ! : ℚ)) * hC2

/-! ## 关键整除引理

`(n+1)(n+2)⋯(n+k) ∣ (k-1)! · lcm(n+1, …, n+k)`，等价于 `k · C(n+k, k) ∣ M(n, k)`。
证明：把部分分式恒等式乘以 `M(n,k)`，右边每一项 `M(n,k)/(n+1+i)` 都是整数。 -/

theorem prod_dvd_factorial_mul_lcmInterval (n k : ℕ) :
    ∏ i ∈ Ioc n (n + (k + 1)), i ∣ k ! * lcmInterval n (k + 1) := by
  set L := lcmInterval n (k + 1)
  have hdvd : ∀ i ∈ range (k + 1), n + 1 + i ∣ L := fun i hi ↦
    dvd_lcmInterval (by lia) (by simp at hi; lia)
  -- 整数 z = ∑ (-1)^i C(k,i) · (L / (n+1+i))
  set z : ℤ := ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i * (k.choose i) * ((L / (n + 1 + i) : ℕ) : ℤ)
  have hP : 0 < ∏ i ∈ range (k + 1), ((n : ℚ) + 1 + i) := prod_pos fun i _ ↦ by positivity
  have hz : (z : ℚ) = L * (k ! / ∏ i ∈ range (k + 1), ((n : ℚ) + 1 + i)) := by
    rw [← alternating_sum_choose_div k ((n : ℚ) + 1) (by positivity), mul_sum]
    simp only [z, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_div (hdvd i hi) (by positivity)]
    push_cast
    field_simp
  have hprod : ((∏ i ∈ Ioc n (n + (k + 1)), i : ℕ) : ℚ) =
      ∏ i ∈ range (k + 1), ((n : ℚ) + 1 + i) := by
    rw [prod_Ioc_eq_prod_range]; push_cast; rfl
  have key : (z : ℚ) * ((∏ i ∈ Ioc n (n + (k + 1)), i : ℕ) : ℚ) = ((k ! * L : ℕ) : ℚ) := by
    rw [hz, hprod]; push_cast; field_simp
  have keyZ : z * ((∏ i ∈ Ioc n (n + (k + 1)), i : ℕ) : ℤ) = ((k ! * L : ℕ) : ℤ) := by
    exact_mod_cast key
  exact Int.natCast_dvd_natCast.mp ⟨z, by rw [← keyZ]; ring⟩

/-- `k ≥ 1` 时的版本：`(n+1)⋯(n+k) ∣ (k-1)! · M(n,k)`。 -/
theorem prod_dvd_factorial_mul_lcmInterval' {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∏ i ∈ Ioc n (n + k), i ∣ (k - 1)! * lcmInterval n k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  simpa using prod_dvd_factorial_mul_lcmInterval n k

/-- 若 `M(m,k) = M(n,k)`，则 `(m+1)⋯(m+k) ≤ (k-1)! · M(n,k)`。 -/
theorem prod_le_of_lcmInterval_eq {m n k : ℕ} (hk : 0 < k)
    (h : lcmInterval m k = lcmInterval n k) :
    ∏ i ∈ Ioc m (m + k), i ≤ (k - 1)! * lcmInterval n k := by
  rw [← h]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos m k))
    (prod_dvd_factorial_mul_lcmInterval' hk m)

/-- 乘积 `(m+1)⋯(m+k)` 关于 `m` 单调。 -/
lemma prod_Ioc_mono {m m' : ℕ} (h : m ≤ m') (k : ℕ) :
    ∏ i ∈ Ioc m (m + k), i ≤ ∏ i ∈ Ioc m' (m' + k), i := by
  rw [prod_Ioc_eq_prod_range, prod_Ioc_eq_prod_range]
  exact prod_le_prod fun i _ ↦ by lia

/-- **一般判据。** 若 `(k-1)! · M(n,k) < (n+k+1)⋯(n+2k)`，
则对所有 `m ≥ n + k` 有 `M(m,k) ≠ M(n,k)`。 -/
theorem lcmInterval_ne_of_lt {n k : ℕ} (hk : 0 < k)
    (hlt : (k - 1)! * lcmInterval n k < ∏ i ∈ Ioc (n + k) (n + k + k), i) :
    ∀ m ≥ n + k, lcmInterval m k ≠ lcmInterval n k := by
  intro m hm h
  have h1 := prod_le_of_lcmInterval_eq hk h
  have h2 := prod_Ioc_mono hm k
  lia

/-! ## `k = 1` 与 `k = 2`：猜想成立 -/

/-- `k = 1` 时猜想成立。 -/
theorem erdos_677_k_one : ∀ m n : ℕ, m ≥ n + 1 → lcmInterval m 1 ≠ lcmInterval n 1 := by
  intro m n hm
  refine lcmInterval_ne_of_lt one_pos ?_ m hm
  have h := lcmInterval_dvd_prod n 1
  have h' := Nat.le_of_dvd (prod_Ioc_pos n 1) h
  simp only [prod_Ioc_eq_prod_range] at h' ⊢
  simp at h' ⊢
  lia

/-- `k = 2` 时猜想成立。 -/
theorem erdos_677_k_two : ∀ m n : ℕ, m ≥ n + 2 → lcmInterval m 2 ≠ lcmInterval n 2 := by
  intro m n hm
  refine lcmInterval_ne_of_lt two_pos ?_ m hm
  have h' := Nat.le_of_dvd (prod_Ioc_pos n 2) (lcmInterval_dvd_prod n 2)
  have e : ∀ a : ℕ, ∏ i ∈ range 2, (a + i) = a * (a + 1) := fun a ↦ by
    simp [prod_range_succ]
  simp only [prod_Ioc_eq_prod_range, e] at h' ⊢
  norm_num
  nlinarith

/-! ## 可计算版本 -/

/-- `lcm(n+1, …, n+k)` 的递归计算版本。 -/
def lcmI (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (n + k + 1) (lcmI n k)

/-- `(n+1)⋯(n+k)` 的递归计算版本。 -/
def prodI (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (n + k + 1) * prodI n k

lemma Ioc_add_succ (n k : ℕ) : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by
  ext x; simp only [mem_Ioc, mem_insert]; lia

lemma lcmInterval_eq_lcmI (n k : ℕ) : lcmInterval n k = lcmI n k := by
  induction k with
  | zero => simp [lcmInterval, lcmI]
  | succ k ih =>
    rw [lcmI, ← ih, lcmInterval, Ioc_add_succ, Finset.lcm_insert]
    rfl

lemma prod_Ioc_eq_prodI (n k : ℕ) : ∏ i ∈ Ioc n (n + k), i = prodI n k := by
  induction k with
  | zero => simp [prodI]
  | succ k ih =>
    rw [prodI, ← ih, Ioc_add_succ, prod_insert (by simp)]

lemma prodI_mono {m m' : ℕ} (h : m ≤ m') (k : ℕ) : prodI m k ≤ prodI m' k := by
  rw [← prod_Ioc_eq_prodI, ← prod_Ioc_eq_prodI]
  exact prod_Ioc_mono h k

/-! ## `k = 3`：化归为丢番图方程

`M(n,3) = (n+1)(n+2)(n+3)` 当 `n` 为偶数；`2·M(n,3) = (n+1)(n+2)(n+3)` 当 `n` 为奇数。
于是 `k = 3` 的情形等价于：方程 `(m+1)(m+2)(m+3) = 2(n+1)(n+2)(n+3)` 不存在满足
`m ≥ n + 3`、`m` 奇、`n` 偶的解。令 `X = m + 2, Y = n + 2`，即 `X³ - X = 2(Y³ - Y)`，
这是一条椭圆曲线上的整点问题。 -/

lemma gcd_three (n : ℕ) : Nat.gcd (n + 3) ((n + 1) * (n + 2)) = if Odd n then 2 else 1 := by
  have e : (n + 1) * (n + 2) = 2 + n * (n + 3) := by ring
  rw [e, Nat.gcd_add_mul_right_right, Nat.gcd_comm, Nat.gcd_rec]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    rw [show (2 * t + 1 + 3) % 2 = 0 by lia]
    rfl
  · obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp h
    rw [show (t + t + 3) % 2 = 1 by lia]
    rfl

lemma lcmI_three (n : ℕ) :
    (if Odd n then 2 else 1) * lcmI n 3 = (n + 1) * (n + 2) * (n + 3) := by
  have hc : Nat.Coprime (n + 2) (n + 1) := by
    have : n + 2 = (n + 1) + 1 := by ring
    rw [this]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have h12 : Nat.lcm (n + 2) (Nat.lcm (n + 1) 1) = (n + 1) * (n + 2) := by
    rw [Nat.lcm_one_right, hc.lcm_eq_mul, mul_comm]
  simp only [lcmI, show n + 1 + 1 = n + 2 by ring, show n + 2 + 1 = n + 3 by ring]
  rw [h12, ← gcd_three, Nat.gcd_mul_lcm]
  ring

lemma prod3_lt {m n : ℕ} (h : n < m) :
    (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) :=
  Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by lia) (by lia)) (by lia)

/-- **`k = 3` 的等价刻画。** `k = 3` 时猜想成立，当且仅当不存在 `m ≥ n + 3`、`m` 奇、`n` 偶
使得 `(m+1)(m+2)(m+3) = 2(n+1)(n+2)(n+3)`。 -/
theorem erdos_677_k_three_iff :
    (∀ m n : ℕ, m ≥ n + 3 → lcmInterval m 3 ≠ lcmInterval n 3) ↔
      ¬ ∃ m n : ℕ, n + 3 ≤ m ∧ Odd m ∧ Even n ∧
        (m + 1) * (m + 2) * (m + 3) = 2 * ((n + 1) * (n + 2) * (n + 3)) := by
  simp only [lcmInterval_eq_lcmI]
  constructor
  · rintro H ⟨m, n, hmn, hm, hn, heq⟩
    have hm3 := lcmI_three m
    have hn3 := lcmI_three n
    have hn' : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
    simp only [hm, hn', ↓reduceIte] at hm3 hn3
    exact H m n hmn (by lia)
  · rintro H m n hmn heq
    have hm3 := lcmI_three m
    have hn3 := lcmI_three n
    have hlt := prod3_lt (show n < m by lia)
    rw [heq] at hm3
    by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp only [hm, hn, ↓reduceIte] at hm3 hn3
    · lia
    · exact H ⟨m, n, hmn, hm, Nat.not_odd_iff_even.mp hn, by lia⟩
    · lia
    · lia

/-! ## 有限范围的核内验证

对固定的 `k, n`，记 `L = M(n,k)`、`B = (k-1)!·L`。由 `prod_le_of_lcmInterval_eq`，
若 `M(m,k) = L` 则 `(m+1)⋯(m+k) ≤ B`；而该乘积关于 `m` 单调，所以只需检查有限多个 `m`。 -/

lemma pow_le_prodI (m k : ℕ) : (m + 1) ^ k ≤ prodI m k := by
  induction k with
  | zero => simp [prodI]
  | succ k ih => rw [pow_succ, prodI, mul_comm]; exact Nat.mul_le_mul (by lia) ih

lemma dvd_lcmI {m k : ℕ} (hk : 0 < k) : m + k ∣ lcmI m k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  simpa [lcmI, add_assoc] using Nat.dvd_lcm_left (m + (k + 1)) (lcmI m k)

/-- 从 `m` 开始逐个检查，直到 `(m+1)^k > B`（此后乘积也 `> B`）。
先用廉价的 `(m+k) ∤ L` 排除，排除不了再算 `lcm`。`fuel` 只用于保证终止。 -/
def checkFrom (k L B : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | m, fuel + 1 => B < (m + 1) ^ k ||
      ((L % (m + k) != 0 || lcmI m k != L) && checkFrom k L B (m + 1) fuel)

lemma checkFrom_sound {k L B : ℕ} (hk : 0 < k) :
    ∀ (fuel m : ℕ), checkFrom k L B m fuel = true →
      ∀ m', m ≤ m' → prodI m' k ≤ B → lcmI m' k ≠ L := by
  intro fuel
  induction fuel with
  | zero => intro m h; simp [checkFrom] at h
  | succ fuel ih =>
    intro m h m' hm' hB
    simp only [checkFrom, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have := prodI_mono hm' k
      have := pow_le_prodI m k
      lia
    · rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
      · rcases h1 with h1 | h1
        · rintro rfl
          exact h1 (Nat.mod_eq_zero_of_dvd (dvd_lcmI hk))
        · exact h1
      · exact ih (m + 1) h2 m' hlt hB

/-- 对 `k₀ ≤ k < k₀ + K`、`0 ≤ n ≤ N` 做检查。 -/
def checkRange (k₀ K N fuel : ℕ) : Bool :=
  (List.range' k₀ K).all fun k ↦ (List.range (N + 1)).all fun n ↦
    checkFrom k (lcmI n k) ((k - 1)! * lcmI n k) (n + k) fuel

theorem erdos_677_of_checkRange {k₀ K N fuel : ℕ} (h : checkRange k₀ K N fuel = true) :
    ∀ k, 0 < k → k₀ ≤ k → k < k₀ + K → ∀ n ≤ N, ∀ m ≥ n + k,
      lcmInterval m k ≠ lcmInterval n k := by
  intro k hk hk₀ hkK n hn m hm heq
  simp only [checkRange, List.all_eq_true, List.mem_range', List.mem_range] at h
  have hc := h k ⟨k - k₀, by lia, by lia⟩ n (by lia)
  have hle := prod_le_of_lcmInterval_eq hk heq
  rw [prod_Ioc_eq_prodI, lcmInterval_eq_lcmI] at hle
  rw [lcmInterval_eq_lcmI, lcmInterval_eq_lcmI] at heq
  exact checkFrom_sound hk fuel (n + k) hc m hm hle heq

/-! 分段做核内计算（`decide +kernel`，不用 `native_decide`），以控制内存。 -/

theorem check_1_10 : checkRange 1 10 100 10000000 = true := by decide +kernel
theorem check_11_20 : checkRange 11 10 100 10000000 = true := by decide +kernel
theorem check_21_30 : checkRange 21 10 100 10000000 = true := by decide +kernel

/-- **有限范围验证。** 对所有 `1 ≤ k ≤ 30`、`n ≤ 100` 以及**所有** `m ≥ n + k`，
`M(m,k) ≠ M(n,k)`。（`m` 无上界：大的 `m` 由 `prod_le_of_lcmInterval_eq` 排除。） -/
theorem erdos_677_k_le_30_n_le_100 :
    ∀ k, 0 < k → k ≤ 30 → ∀ n ≤ 100, ∀ m ≥ n + k, lcmInterval m k ≠ lcmInterval n k := by
  intro k hk hk30
  rcases (show k < 11 ∨ (11 ≤ k ∧ k < 21) ∨ 21 ≤ k by lia) with h | ⟨h1, h2⟩ | h
  · exact erdos_677_of_checkRange check_1_10 k hk (by lia) (by lia)
  · exact erdos_677_of_checkRange check_11_20 k hk h1 h2
  · exact erdos_677_of_checkRange check_21_30 k hk h (by lia)

/-! ## `k = 3`：以 Chan 定理为假设的条件证明

T. H. Chan, *The Diophantine equation b(b+1)(b+2) = t a(a+1)(a+2) and gap principle*,
arXiv:2408.01306 (Period. Math. Hungar. 2025), Theorem 1：
`b(b+1)(b+2) = 2a(a+1)(a+2)` 的正整数解只有 `(a, b) = (3, 4)`。
该定理的证明用到 Baker 型有效逼近结果，**没有**在 Lean 中形式化；
下面把它作为显式假设 `hChan`，而不是公理。 -/

/-- Chan (2025) Theorem 1 的陈述（本项目未形式化其证明）。 -/
def ChanTheorem1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → b * (b + 1) * (b + 2) = 2 * (a * (a + 1) * (a + 2)) → a = 3 ∧ b = 4

/-- 若 Chan 的 Theorem 1 成立，则 `k = 3` 时猜想成立。 -/
theorem erdos_677_k_three_of_chan (hChan : ChanTheorem1) :
    ∀ m n : ℕ, m ≥ n + 3 → lcmInterval m 3 ≠ lcmInterval n 3 := by
  refine erdos_677_k_three_iff.mpr ?_
  rintro ⟨m, n, hmn, -, -, heq⟩
  have := hChan (n + 1) (m + 1) (by lia) (by lia) (by rw [← heq])
  lia

/-! ## 忠实性：`m ≥ n + k` 与 `m > n + k` 两种写法

erdosproblems.com 原文为 `m ≥ n + k`（与 formal-conjectures 相同）；erdosproblemaday 称 Erdős 1979 年
原文为 `m > n + k`。两者有出入，原始论文未核实。下面的 `statementStrict_iff_statementFC` 说明两种写法
等价，所以这一出入不影响结论。 -/

/-- erdosproblems.com 与 formal-conjectures 的写法（`m ≥ n + k`，含边界 `m = n + k`）。 -/
def StatementFC : Prop :=
  ∀ (m n k : ℕ), k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k

/-- 严格写法（`m > n + k`），erdosproblemaday 称它是 1979 年原文的写法（未核实）。 -/
def StatementStrict : Prop :=
  ∀ (m n k : ℕ), k > 0 → m > n + k → lcmInterval m k ≠ lcmInterval n k

/-- `≥` 写法蕴含严格写法（平凡方向）。 -/
theorem statementFC_imp_strict : StatementFC → StatementStrict :=
  fun h m n k hk hm ↦ h m n k hk hm.le

/-! ## 素数幂整除区间 lcm 的引理 -/

lemma exists_pow_dvd_of_pow_dvd_lcmInterval {p a m k : ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : p ^ a ∣ lcmInterval m k) : ∃ x ∈ Ioc m (m + k), p ^ a ∣ x := by
  have h0 : ∀ x ∈ Ioc m (m + k), id x ≠ 0 := fun x hx ↦ by
    simp only [mem_Ioc] at hx; simp only [id]; lia
  rw [hp.pow_dvd_iff_le_factorization (lcmInterval_pos m k).ne', lcmInterval,
    Finset.factorization_lcm h0, Finset.le_sup_iff (by simpa using ha)] at h
  obtain ⟨x, hx, hle⟩ := h
  exact ⟨x, hx, (hp.pow_dvd_iff_le_factorization (h0 x hx)).2 hle⟩

/-! ## k = 2 -/

lemma lcmInterval_two (n : ℕ) : lcmInterval n 2 = (n + 1) * (n + 2) := by
  rw [lcmInterval_eq_lcmI]
  have hc : Nat.Coprime (n + 2) (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by ring]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  simp only [lcmI, Nat.lcm_one_right, show n + 1 + 1 = n + 2 by ring, Nat.add_zero]
  rw [hc.lcm_eq_mul, mul_comm]

/-- `M(n,2)` 关于 `n` 严格递增；因此 `k = 2` 时根本没有重合（不论区间是否相交）。 -/
theorem lcmInterval_two_strictMono : StrictMono fun n ↦ lcmInterval n 2 := by
  intro a b hab
  simp only [lcmInterval_two]
  exact Nat.mul_lt_mul'' (by lia) (by lia)

theorem lcmInterval_two_injective : Function.Injective fun n ↦ lcmInterval n 2 :=
  lcmInterval_two_strictMono.injective

/-! ## L1：素数幂引理 -/

/-- 若素数幂 `q` 落在 `[m+1, m+k]` 且 `n + k < q`，则 `M(m,k) ∤ M(n,k)`。 -/
theorem lcmInterval_not_dvd_of_isPrimePow {m n k q : ℕ} (hq : IsPrimePow q)
    (hqm : q ∈ Ioc m (m + k)) (hnq : n + k < q) : ¬ lcmInterval m k ∣ lcmInterval n k := by
  intro h
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  simp only [mem_Ioc] at hqm
  have hdvd : p ^ a ∣ lcmInterval n k := (dvd_lcmInterval hqm.1 hqm.2).trans h
  obtain ⟨x, hx, hx'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha hdvd
  simp only [mem_Ioc] at hx
  have := Nat.le_of_dvd (by lia) hx'
  lia

theorem lcmInterval_ne_of_isPrimePow {m n k q : ℕ} (hq : IsPrimePow q)
    (hqm : q ∈ Ioc m (m + k)) (hnq : n + k < q) : lcmInterval m k ≠ lcmInterval n k :=
  fun h ↦ lcmInterval_not_dvd_of_isPrimePow hq hqm hnq h.dvd

/-- **L1。** 若 `m ≥ n + k` 且 `[m+1, m+k]` 含素数幂，则 `M(m,k) ≠ M(n,k)`。 -/
theorem erdos_677_L1 {m n k : ℕ} (hm : n + k ≤ m) (hq : ∃ q ∈ Ioc m (m + k), IsPrimePow q) :
    lcmInterval m k ≠ lcmInterval n k := by
  obtain ⟨q, hqm, hq⟩ := hq
  exact lcmInterval_ne_of_isPrimePow hq hqm (by simp only [mem_Ioc] at hqm; lia)

/-! ## L2：损耗因子 -/

/-- 损耗因子 `c(m) = (m+1)⋯(m+k) / M(m,k)`。 -/
def lossFactor (m k : ℕ) : ℕ := (∏ i ∈ Ioc m (m + k), i) / lcmInterval m k

lemma lcmInterval_mul_lossFactor (m k : ℕ) :
    lcmInterval m k * lossFactor m k = ∏ i ∈ Ioc m (m + k), i :=
  Nat.mul_div_cancel' (lcmInterval_dvd_prod m k)

lemma lossFactor_pos (m k : ℕ) : 0 < lossFactor m k := by
  have h := lcmInterval_mul_lossFactor m k
  have := prod_Ioc_pos m k
  rcases Nat.eq_zero_or_pos (lossFactor m k) with h0 | h0
  · rw [h0, mul_zero] at h; lia
  · exact h0

/-- **L2。** `c(m) ∣ (k-1)!`。 -/
theorem lossFactor_dvd_factorial {k : ℕ} (hk : 0 < k) (m : ℕ) : lossFactor m k ∣ (k - 1)! := by
  have h := prod_dvd_factorial_mul_lcmInterval' hk m
  rw [← lcmInterval_mul_lossFactor, mul_comm ((k - 1)!)] at h
  exact Nat.dvd_of_mul_dvd_mul_left (lcmInterval_pos m k) h

/-- `c(m)` 的素因子都 `< k`。 -/
theorem prime_lt_of_dvd_lossFactor {k m p : ℕ} (hk : 0 < k) (hp : p.Prime)
    (h : p ∣ lossFactor m k) : p < k := by
  have := (hp.dvd_factorial).1 (h.trans (lossFactor_dvd_factorial hk m))
  lia

/-! ## L3：窗口 -/

lemma prodI_le_pow (n k : ℕ) : prodI n k ≤ (n + k) ^ k := by
  induction k with
  | zero => simp [prodI]
  | succ k ih =>
    rw [prodI, pow_succ, mul_comm]
    exact Nat.mul_le_mul ((ih.trans (Nat.pow_le_pow_left (by lia) k))) le_rfl

/-- **L3（等式形式）。** 若 `M(m,k) = M(n,k)`，则 `c(n)·P(m) = c(m)·P(n)`。 -/
theorem lossFactor_mul_prod_eq {m n k : ℕ} (h : lcmInterval m k = lcmInterval n k) :
    lossFactor n k * ∏ i ∈ Ioc m (m + k), i = lossFactor m k * ∏ i ∈ Ioc n (n + k), i := by
  rw [← lcmInterval_mul_lossFactor m k, ← lcmInterval_mul_lossFactor n k, h]
  ring

/-- **L3（窗口）。** 若 `M(m,k) = M(n,k)`，则 `P(m) ≤ (k-1)!·P(n)`。 -/
theorem prod_le_factorial_mul_prod {m n k : ℕ} (hk : 0 < k)
    (h : lcmInterval m k = lcmInterval n k) :
    ∏ i ∈ Ioc m (m + k), i ≤ (k - 1)! * ∏ i ∈ Ioc n (n + k), i :=
  (prod_le_of_lcmInterval_eq hk h).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (prod_Ioc_pos n k) (lcmInterval_dvd_prod n k)))

/-- **L3（显式不等式）。** 若 `M(m,k) = M(n,k)`，则 `(m+1)^k ≤ (k-1)!·(n+k)^k`，
即 `m + 1 ≤ ((k-1)!)^{1/k} (n + k)`。 -/
theorem pow_le_of_lcmInterval_eq {m n k : ℕ} (hk : 0 < k)
    (h : lcmInterval m k = lcmInterval n k) : (m + 1) ^ k ≤ (k - 1)! * (n + k) ^ k := by
  have h1 := prod_le_factorial_mul_prod hk h
  rw [prod_Ioc_eq_prodI, prod_Ioc_eq_prodI] at h1
  exact (pow_le_prodI m k).trans (h1.trans (Nat.mul_le_mul_left _ (prodI_le_pow n k)))

/-! ## L4：差整除 -/

/-- **L4。** 若 `m ≥ n + k`、`k ≥ 1` 且 `M(m,k) ∣ M(n,k)`，记 `d = m - n`，则
`M(m,k) ∣ lcm(d-k+1, …, d+k-1)`（右边写作 `lcmInterval (d - k) (2k - 1)`）。 -/
theorem lcmInterval_dvd_lcmInterval_diff_of_dvd {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (h : lcmInterval m k ∣ lcmInterval n k) :
    lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) := by
  rw [← Nat.factorization_prime_le_iff_dvd (lcmInterval_pos _ _).ne' (lcmInterval_pos _ _).ne']
  intro p hp
  rcases Nat.eq_zero_or_pos ((lcmInterval m k).factorization p) with ha | ha
  · rw [ha]; exact Nat.zero_le _
  have h1 : p ^ (lcmInterval m k).factorization p ∣ lcmInterval m k := Nat.ordProj_dvd _ _
  have h2 : p ^ (lcmInterval m k).factorization p ∣ lcmInterval n k := h1.trans h
  obtain ⟨x, hx, hx'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha h1
  obtain ⟨y, hy, hy'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha h2
  simp only [mem_Ioc] at hx hy
  have h3 := (Nat.dvd_sub hx' hy').trans
    (dvd_lcmInterval (n := m - n - k) (k := 2 * k - 1) (i := x - y) (by lia) (by lia))
  exact (hp.pow_dvd_iff_le_factorization (lcmInterval_pos _ _).ne').1 h3

theorem lcmInterval_dvd_lcmInterval_diff {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (h : lcmInterval m k = lcmInterval n k) :
    lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) :=
  lcmInterval_dvd_lcmInterval_diff_of_dvd hk hm h.dvd

/-- **L4 推论 1。** 固定 `d = m - n` 时 `m` 有上界：
`(m+1)^k ≤ (k-1)!·lcm(d-k+1, …, d+k-1)`。 -/
theorem pow_le_of_lcmInterval_eq_diff {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (h : lcmInterval m k = lcmInterval n k) :
    (m + 1) ^ k ≤ (k - 1)! * lcmInterval (m - n - k) (2 * k - 1) := by
  have h1 := prod_le_of_lcmInterval_eq hk h
  rw [← h, prod_Ioc_eq_prodI] at h1
  exact (pow_le_prodI m k).trans (h1.trans (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (lcmInterval_pos _ _) (lcmInterval_dvd_lcmInterval_diff hk hm h))))

/-- **L4 推论 2。** `[m+1, m+k]` 中每个元素都是 `(d+k-1)`-光滑的。 -/
theorem smooth_of_lcmInterval_eq {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (h : lcmInterval m k = lcmInterval n k) :
    ∀ x ∈ Ioc m (m + k), ∀ p, p.Prime → p ∣ x → p ≤ m - n + k - 1 := by
  intro x hx p hp hpx
  simp only [mem_Ioc] at hx
  have h1 : p ^ 1 ∣ lcmInterval (m - n - k) (2 * k - 1) := by
    rw [pow_one]
    exact hpx.trans ((dvd_lcmInterval hx.1 hx.2).trans (lcmInterval_dvd_lcmInterval_diff hk hm h))
  obtain ⟨y, hy, hy'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp one_pos h1
  simp only [mem_Ioc] at hy
  have := Nat.le_of_dvd (n := y) (by lia) (by simpa using hy')
  lia

/-! ## 合并归约 -/

/-- **合并归约。** 若 `(m, n, k)` 是反例（`k ≥ 1`、`m ≥ n + k`、`M(m,k) = M(n,k)`），则同时有：
1. `[m+1, m+k]` 不含素数幂（L1）；
2. `c(n)·P(m) = c(m)·P(n)`，且 `P(m) ≤ (k-1)!·P(n)`（L2、L3）；
3. `M(m,k) ∣ lcm(d-k+1, …, d+k-1)`，`d = m - n`（L4）。
这只是必要条件（归约），不是对问题的解决。 -/
theorem counterexample_necessary {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (h : lcmInterval m k = lcmInterval n k) :
    (∀ q ∈ Ioc m (m + k), ¬ IsPrimePow q) ∧
    lossFactor n k * ∏ i ∈ Ioc m (m + k), i = lossFactor m k * ∏ i ∈ Ioc n (n + k), i ∧
    ∏ i ∈ Ioc m (m + k), i ≤ (k - 1)! * ∏ i ∈ Ioc n (n + k), i ∧
    lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) :=
  ⟨fun q hq hpp ↦ erdos_677_L1 hm ⟨q, hq, hpp⟩ h, lossFactor_mul_prod_eq h,
    prod_le_factorial_mul_prod hk h, lcmInterval_dvd_lcmInterval_diff hk hm h⟩

/-! ## k = 4：完整证明（初等，无外部依赖）

思路：
1. `2·gcd(n+1,3)·M(n,4) = (n+1)(n+2)(n+3)(n+4)`，故 `n < m` 且 `M(m,4) = M(n,4)` 推出
   `m ≡ 2 (mod 3)`、`n ≢ 2 (mod 3)`、`P(m) = 3P(n)`。
2. 令 `U = m² + 5m + 5`、`V = n² + 5n + 5`，则 `P(m) = U² − 1`，得 Pell 型方程 `U² − 3V² = −2`。
   下降法：其全部正解为 `U_j + V_j√3 = (1 + √3)(2 + √3)^j`。
3. 模 3：`U ≡ 1`、`V ≡ 2`，推出 `j ≡ 2 (mod 6)`，记 `j = 2 + 6t`。`t = 0` 给出 `(m,n) = (2,1)`。
4. 记 `x_r + y_r√3 = (2 + √3)^r`，有 `U_{j+2r} ≡ −U_j`、`V_{j+2r} ≡ −V_j (mod x_r)`。
   * `t` 奇：`U_j ≡ −U_2 = −19 (mod x_3 = 26)`，于是 `(2m+5)² = 4U+5 ≡ 7 (mod 13)`，但 7 不是模 13 的平方剩余。
   * `t = 2^a s`（`a ≥ 1`，`s` 奇）：取 `r = 2^a`，有 `V_j ≡ −V_2 = −11 (mod x_r)`，
     于是 `(2n+5)² = 4V+5 ≡ −39 (mod x_r)`。而 `x_r ≡ 7` 或 `97 (mod 156)`，
     所以 Jacobi 符号 `J(−39 | x_r) = −1`，矛盾。
-/

/-! ### 第一步：`M(n,4)` 的显式公式 -/

lemma lcmI_four (n : ℕ) :
    lcmI n 4 = Nat.lcm (Nat.lcm (n + 1) (n + 4)) (Nat.lcm (n + 2) (n + 3)) := by
  simp only [lcmI, Nat.lcm_one_right, Nat.add_zero, show n + 1 + 1 = n + 2 by ring,
    show n + 2 + 1 = n + 3 by ring, show n + 3 + 1 = n + 4 by ring]
  ac_rfl

lemma even_mul_add_three (n : ℕ) : 2 ∣ (n + 1) * (n + 4) := by
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Dvd.dvd.mul_left ⟨t + 2, by ring⟩ _
  · exact Dvd.dvd.mul_right ⟨t + 1, by ring⟩ _

lemma even_mul_succ' (n : ℕ) : 2 ∣ (n + 2) * (n + 3) := by
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Dvd.dvd.mul_right ⟨t + 1, by ring⟩ _
  · exact Dvd.dvd.mul_left ⟨t + 2, by ring⟩ _

/-- `2 · gcd(n+1, 3) · M(n,4) = (n+1)(n+2)(n+3)(n+4)`。 -/
lemma two_mul_gcd_mul_lcmI_four (n : ℕ) :
    2 * Nat.gcd (n + 1) 3 * lcmI n 4 = (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  set A := Nat.lcm (n + 1) (n + 4)
  set B := Nat.lcm (n + 2) (n + 3)
  set g := Nat.gcd (n + 1) 3
  have hg : Nat.gcd (n + 1) (n + 4) = g := by
    rw [show n + 4 = (n + 1) + 3 by ring, Nat.gcd_self_add_right]
  have hgA : g * A = (n + 1) * (n + 4) := by rw [← hg]; exact Nat.gcd_mul_lcm _ _
  have hc : Nat.Coprime (n + 2) (n + 3) := by
    rw [show n + 3 = (n + 2) + 1 by ring]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hB : B = (n + 2) * (n + 3) := hc.lcm_eq_mul
  have hg3 : g ∣ 3 := Nat.gcd_dvd_right _ _
  have hg_odd : ¬ 2 ∣ g := fun h ↦ by have := Nat.dvd_trans h hg3; norm_num at this
  have h2A : 2 ∣ A := by
    have : 2 ∣ g * A := hgA ▸ even_mul_add_three n
    exact (Nat.Prime.dvd_mul Nat.prime_two).1 this |>.resolve_left hg_odd
  have h2B : 2 ∣ B := hB ▸ even_mul_succ' n
  have hgcd : Nat.gcd A B = 2 := by
    apply Nat.dvd_antisymm _ (Nat.dvd_gcd h2A h2B)
    have h1 : Nat.gcd A B ∣ Nat.gcd (g * A) B :=
      Nat.gcd_dvd_gcd_of_dvd_left _ (Dvd.intro_left g rfl)
    have h2 : Nat.gcd (g * A) B = Nat.gcd ((n + 1) * (n + 4)) 2 := by
      rw [hgA, hB, show (n + 2) * (n + 3) = (n + 1) * (n + 4) + 2 by ring,
        Nat.gcd_self_add_right]
    rw [h2] at h1
    exact h1.trans (Nat.gcd_dvd_right _ _)
  have hL : 2 * Nat.lcm A B = A * B := by rw [← hgcd]; exact Nat.gcd_mul_lcm _ _
  rw [lcmI_four, mul_comm 2 g, mul_assoc, hL, ← mul_assoc, hgA, hB]
  ring

lemma gcd_succ_three (n : ℕ) : Nat.gcd (n + 1) 3 = if n % 3 = 2 then 3 else 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have h := Nat.mod_lt n (show 0 < 3 by norm_num)
  split_ifs with hn
  · rw [show (n + 1) % 3 = 0 by lia]; rfl
  · rcases (show n % 3 = 0 ∨ n % 3 = 1 by lia) with h0 | h1
    · rw [show (n + 1) % 3 = 1 by lia]; rfl
    · rw [show (n + 1) % 3 = 2 by lia]; rfl

/-- 若 `n < m` 且 `M(m,4) = M(n,4)`，则 `m ≡ 2 (mod 3)`、`n ≢ 2 (mod 3)` 且 `P(m) = 3P(n)`。 -/
lemma four_eq_aux {m n : ℕ} (hnm : n < m) (h : lcmI m 4 = lcmI n 4) :
    m % 3 = 2 ∧ n % 3 ≠ 2 ∧
      (m + 1) * (m + 2) * (m + 3) * (m + 4) = 3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) := by
  have hm := two_mul_gcd_mul_lcmI_four m
  have hn := two_mul_gcd_mul_lcmI_four n
  have hlt : (n + 1) * (n + 2) * (n + 3) * (n + 4) < (m + 1) * (m + 2) * (m + 3) * (m + 4) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by lia) (by lia)) (by lia)) (by lia)
  rw [gcd_succ_three, h] at hm
  rw [gcd_succ_three] at hn
  split_ifs at hm hn with h1 h2 h2
  · lia
  · exact ⟨h1, h2, by lia⟩
  · lia
  · lia

/-! ### 第二步：Pell 型方程 `U² − 3V² = −2` 的全部正解 -/

/-- 乘以 `2 + √3`：`(a + b√3)(2 + √3) = (2a + 3b) + (a + 2b)√3`。 -/
def mulE (p : ℤ × ℤ) : ℤ × ℤ := (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

/-- `uv j = (U_j, V_j)`，其中 `U_j + V_j √3 = (1 + √3)(2 + √3)^j`。 -/
def uv (j : ℕ) : ℤ × ℤ := mulE^[j] (1, 1)

/-- `xy r = (x_r, y_r)`，其中 `x_r + y_r √3 = (2 + √3)^r`。 -/
def xy (r : ℕ) : ℤ × ℤ := mulE^[r] (1, 0)

lemma uv_succ (j : ℕ) : uv (j + 1) = mulE (uv j) := by
  rw [uv, Function.iterate_succ_apply', ← uv]

lemma xy_succ (r : ℕ) : xy (r + 1) = mulE (xy r) := by
  rw [xy, Function.iterate_succ_apply', ← xy]

lemma mulE_iterate (r : ℕ) (p : ℤ × ℤ) :
    mulE^[r] p = ((xy r).1 * p.1 + 3 * (xy r).2 * p.2, (xy r).2 * p.1 + (xy r).1 * p.2) := by
  induction r with
  | zero => simp [xy]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, xy_succ]
    simp only [mulE, Prod.mk.injEq]
    constructor <;> ring

lemma uv_add (j r : ℕ) : uv (j + r) =
    ((xy r).1 * (uv j).1 + 3 * (xy r).2 * (uv j).2, (xy r).2 * (uv j).1 + (xy r).1 * (uv j).2) := by
  rw [uv, add_comm, Function.iterate_add_apply, ← uv]
  exact mulE_iterate r _

lemma xy_pell (r : ℕ) : (xy r).1 ^ 2 - 3 * (xy r).2 ^ 2 = 1 := by
  induction r with
  | zero => simp [xy]
  | succ r ih => rw [xy_succ]; simp only [mulE]; linear_combination ih

lemma xy_pos (r : ℕ) : 0 < (xy r).1 ∧ 0 ≤ (xy r).2 := by
  induction r with
  | zero => simp [xy]
  | succ r ih => rw [xy_succ]; simp only [mulE]; constructor <;> lia

lemma xy_double (r : ℕ) :
    xy (2 * r) = (2 * (xy r).1 ^ 2 - 1, 2 * (xy r).1 * (xy r).2) := by
  rw [two_mul, xy, Function.iterate_add_apply, ← xy, mulE_iterate]
  simp only [Prod.mk.injEq]
  constructor
  · linear_combination (-1 : ℤ) * xy_pell r
  · ring

/-- `U_{j+2r} ≡ −U_j`、`V_{j+2r} ≡ −V_j (mod x_r)`。 -/
lemma uv_add_two_mul (j r : ℕ) :
    (uv (j + 2 * r)).1 ≡ -(uv j).1 [ZMOD (xy r).1] ∧
      (uv (j + 2 * r)).2 ≡ -(uv j).2 [ZMOD (xy r).1] := by
  rw [uv_add, xy_double]
  simp only
  constructor
  · refine (Int.modEq_iff_dvd.mpr ⟨-(2 * (xy r).1 * (uv j).1 + 6 * (xy r).2 * (uv j).2), ?_⟩)
    ring
  · refine (Int.modEq_iff_dvd.mpr ⟨-(2 * (xy r).2 * (uv j).1 + 2 * (xy r).1 * (uv j).2), ?_⟩)
    ring

/-- `U_{j+2rk} ≡ (−1)^k U_j`、`V_{j+2rk} ≡ (−1)^k V_j (mod x_r)`。 -/
lemma uv_add_two_mul_mul (j r k : ℕ) :
    (uv (j + 2 * r * k)).1 ≡ (-1) ^ k * (uv j).1 [ZMOD (xy r).1] ∧
      (uv (j + 2 * r * k)).2 ≡ (-1) ^ k * (uv j).2 [ZMOD (xy r).1] := by
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ k ih =>
    have e : j + 2 * r * (k + 1) = (j + 2 * r * k) + 2 * r := by ring
    obtain ⟨h1, h2⟩ := uv_add_two_mul (j + 2 * r * k) r
    rw [e]
    constructor
    · refine h1.trans ?_
      rw [pow_succ, mul_neg_one, neg_mul]
      exact ih.1.neg
    · refine h2.trans ?_
      rw [pow_succ, mul_neg_one, neg_mul]
      exact ih.2.neg

/-- **下降法。** `U² − 3V² = −2` 的全部正整数解恰为 `(U_j, V_j)`。 -/
theorem pell_descent : ∀ (N : ℕ) (u v : ℤ), v.toNat = N → 0 < u → 0 < v →
    u ^ 2 - 3 * v ^ 2 = -2 → ∃ j, uv j = (u, v) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro u v hN hu hv h
  rcases eq_or_lt_of_le (show 1 ≤ v by lia) with hv1 | hv1
  · subst hv1
    have hu1 : u = 1 := by nlinarith
    exact ⟨0, by simp [uv, hu1]⟩
  · have h1 : u < 2 * v := by nlinarith
    have h2 : v < u := by nlinarith
    have h3 : 3 * v < 2 * u := by nlinarith
    obtain ⟨j, hj⟩ := ih (2 * v - u).toNat (by lia) (2 * u - 3 * v) (2 * v - u) rfl
      (by lia) (by lia) (by linear_combination h)
    refine ⟨j + 1, ?_⟩
    rw [uv_succ, hj]
    simp only [mulE, Prod.mk.injEq]
    constructor <;> ring

/-! ### 第三步：模 3 限制下标 `j ≡ 2 (mod 6)` -/

lemma xy_six : xy 6 = (1351, 780) := by decide

lemma uv_add_six_mod3 (j : ℕ) :
    ((uv (j + 6)).1 : ZMod 3) = (uv j).1 ∧ ((uv (j + 6)).2 : ZMod 3) = (uv j).2 := by
  rw [uv_add, xy_six]
  simp only
  constructor
  · rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-(450 * (uv j).1 + 780 * (uv j).2), by push_cast; ring⟩
  · rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-(260 * (uv j).1 + 450 * (uv j).2), by push_cast; ring⟩

lemma uv_mod3_periodic (s q : ℕ) :
    ((uv (s + 6 * q)).1 : ZMod 3) = (uv s).1 ∧ ((uv (s + 6 * q)).2 : ZMod 3) = (uv s).2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show s + 6 * (q + 1) = (s + 6 * q) + 6 by ring]
    obtain ⟨h1, h2⟩ := uv_add_six_mod3 (s + 6 * q)
    exact ⟨h1.trans ih.1, h2.trans ih.2⟩

lemma index_mod_six {j : ℕ} (hU : ((uv j).1 : ZMod 3) = 1) (hV : ((uv j).2 : ZMod 3) = 2) :
    j % 6 = 2 := by
  have hj : j = j % 6 + 6 * (j / 6) := (Nat.mod_add_div j 6).symm
  rw [hj] at hU hV
  rw [(uv_mod3_periodic _ _).1] at hU
  rw [(uv_mod3_periodic _ _).2] at hV
  have hs : j % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize j % 6 = s at hU hV hs ⊢
  interval_cases s <;> revert hU hV <;> decide

/-! ### 第四步：排除 `j = 2 + 6t`，`t ≥ 1` -/

lemma uv_two : uv 2 = (19, 11) := by decide
lemma xy_three : xy 3 = (26, 15) := by decide
lemma xy_two : xy 2 = (7, 4) := by decide

/-- `x_{2^a} mod 156`：`a = 1` 时为 7，`a ≥ 2` 时为 97。 -/
lemma xy_two_pow_mod (a : ℕ) (ha : 1 ≤ a) :
    (xy (2 ^ a)).1 % 156 = 7 ∨ (xy (2 ^ a)).1 % 156 = 97 := by
  induction a, ha using Nat.le_induction with
  | base => left; rw [pow_one, xy_two]; rfl
  | succ a ha ih =>
    right
    rw [pow_succ, mul_comm, xy_double]
    simp only
    rcases ih with h | h
    · have : (2 * (xy (2 ^ a)).1 ^ 2 - 1) % 156 = (2 * ((xy (2 ^ a)).1 % 156) ^ 2 - 1) % 156 := by
        simp [Int.sub_emod, Int.mul_emod, pow_two]
      rw [this, h]; rfl
    · have : (2 * (xy (2 ^ a)).1 ^ 2 - 1) % 156 = (2 * ((xy (2 ^ a)).1 % 156) ^ 2 - 1) % 156 := by
        simp [Int.sub_emod, Int.mul_emod, pow_two]
      rw [this, h]; rfl

lemma not_sq_seven_mod_13 : ∀ z : ZMod 13, z ^ 2 ≠ 7 := by decide

/-! ### 第五步：汇总 -/

lemma natCast_zmod3 {m r : ℕ} (h : m % 3 = r) : (m : ZMod 3) = r := by
  rw [← ZMod.natCast_mod, h]

/-- **k = 4 的完全分类。** 若 `n < m` 且 `M(m,4) = M(n,4)`，则 `(m, n) = (2, 1)`，
即 `lcm(3,4,5,6) = lcm(2,3,4,5) = 60`（两个区间重叠）。 -/
theorem lcmInterval_four_classification {m n : ℕ} (hnm : n < m)
    (h : lcmInterval m 4 = lcmInterval n 4) : m = 2 ∧ n = 1 := by
  rw [lcmInterval_eq_lcmI, lcmInterval_eq_lcmI] at h
  obtain ⟨hm3, hn3, hP⟩ := four_eq_aux hnm h
  have hP' : ((m : ℤ) + 1) * (m + 2) * (m + 3) * (m + 4) =
      3 * (((n : ℤ) + 1) * (n + 2) * (n + 3) * (n + 4)) := by exact_mod_cast hP
  set u : ℤ := (m : ℤ) ^ 2 + 5 * m + 5 with hu
  set v : ℤ := (n : ℤ) ^ 2 + 5 * n + 5 with hv
  have hpell : u ^ 2 - 3 * v ^ 2 = -2 := by rw [hu, hv]; linear_combination hP'
  obtain ⟨j, hj⟩ := pell_descent v.toNat u v rfl (by positivity) (by positivity) hpell
  have hUj : (uv j).1 = u := by rw [hj]
  have hVj : (uv j).2 = v := by rw [hj]
  -- 模 3：j ≡ 2 (mod 6)
  have hU3 : ((uv j).1 : ZMod 3) = 1 := by
    rw [hUj, hu]; push_cast; rw [natCast_zmod3 hm3]; decide
  have hV3 : ((uv j).2 : ZMod 3) = 2 := by
    rw [hVj, hv]; push_cast
    rcases (show n % 3 = 0 ∨ n % 3 = 1 by lia) with h0 | h1
    · rw [natCast_zmod3 h0]; decide
    · rw [natCast_zmod3 h1]; decide
  have hj6 := index_mod_six hU3 hV3
  have hjt : j = 2 + 6 * (j / 6) := by lia
  set t := j / 6
  -- 4U + 5 与 4V + 5 都是平方数
  have hsqU : 4 * (uv j).1 + 5 = (2 * (m : ℤ) + 5) ^ 2 := by rw [hUj, hu]; ring
  have hsqV : 4 * (uv j).2 + 5 = (2 * (n : ℤ) + 5) ^ 2 := by rw [hVj, hv]; ring
  rcases Nat.eq_zero_or_pos t with ht0 | ht0
  · -- j = 2：唯一解
    rw [ht0, mul_zero, add_zero] at hjt
    rw [hjt, uv_two] at hUj hVj
    have em : ((m : ℤ) - 2) * ((m : ℤ) + 7) = 0 := by simp only at hUj; linear_combination -hUj
    have en : ((n : ℤ) - 1) * ((n : ℤ) + 6) = 0 := by simp only at hVj; linear_combination -hVj
    rcases mul_eq_zero.1 em with em | em <;> rcases mul_eq_zero.1 en with en | en <;> lia
  · exfalso
    obtain ⟨a, s, hs, hts⟩ := Nat.exists_eq_two_pow_mul_odd ht0.ne'
    rcases Nat.eq_zero_or_pos a with ha | ha
    · -- t 为奇数：模 13 排除
      rw [ha, pow_zero, one_mul] at hts
      have hto : Odd t := by rw [hts]; exact hs
      have hc := (uv_add_two_mul_mul 2 3 t).1
      rw [show 2 + 2 * 3 * t = j by lia, uv_two, xy_three, hto.neg_one_pow] at hc
      have h13 : (uv j).1 ≡ -19 [ZMOD 13] :=
        Int.ModEq.of_dvd (show (13 : ℤ) ∣ 26 by norm_num) (by simpa using hc)
      have hz : ((2 * (m : ℤ) + 5 : ℤ) : ZMod 13) ^ 2 = 7 := by
        rw [← Int.cast_pow, ← hsqU]
        push_cast
        rw [(ZMod.intCast_eq_intCast_iff _ _ 13).2 h13]
        decide
      exact not_sq_seven_mod_13 _ hz
    · -- t 为偶数：Jacobi 符号排除
      set r := 2 ^ a
      have hc := (uv_add_two_mul_mul 2 r (3 * s)).2
      have hodd : Odd (3 * s) := Odd.mul (by decide) hs
      rw [show 2 + 2 * r * (3 * s) = j by rw [hjt, hts]; ring, uv_two, hodd.neg_one_pow] at hc
      simp only at hc
      obtain ⟨hxpos, -⟩ := xy_pos r
      set X := ((xy r).1).toNat
      have hX : (X : ℤ) = (xy r).1 := Int.toNat_of_nonneg hxpos.le
      have hX156 : X % 156 = 7 ∨ X % 156 = 97 := by
        rcases xy_two_pow_mod a ha with h' | h' <;> rw [← hX] at h' <;> lia
      have hXodd : Odd X := Nat.odd_iff.2 (by lia)
      have hJ : jacobiSym (-39) X = -1 := by
        rw [jacobiSym.mod_right _ hXodd]
        norm_num
        rcases hX156 with h' | h' <;> rw [h'] <;> norm_num
      rw [← hX] at hc
      apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
      refine ⟨((2 * (n : ℤ) + 5 : ℤ) : ZMod X), ?_⟩
      have e : ((-39 : ℤ) : ZMod X) = ((4 * (uv j).2 + 5 : ℤ) : ZMod X) := by
        push_cast
        rw [(ZMod.intCast_eq_intCast_iff _ _ X).2 hc]
        push_cast; ring
      rw [e, hsqV]; push_cast; ring

/-- **k = 4 时 Erdős 677 成立**（formal-conjectures 的 `m ≥ n + k` 版本）。 -/
theorem erdos_677_k_four : ∀ m n : ℕ, m ≥ n + 4 → lcmInterval m 4 ≠ lcmInterval n 4 := by
  intro m n hm h
  have := lcmInterval_four_classification (by lia) h
  lia

/-! ## 边界情形 `m = n + k` -/

/-- **L1 的对偶。** 若素数幂 `q` 落在 `[n+1, n+k]`、`m ≥ n + k`，且 `m + k < 2q`，
则 `M(m,k) ≠ M(n,k)`。（`q ∣ M(m,k)` 迫使 `[m+1, m+k]` 中有 `q` 的倍数 `x > q`，于是 `x ≥ 2q`。） -/
theorem lcmInterval_ne_of_isPrimePow_left {m n k q : ℕ} (hq : IsPrimePow q)
    (hqn : q ∈ Ioc n (n + k)) (hm : n + k ≤ m) (h2q : m + k < 2 * q) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro h
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  simp only [mem_Ioc] at hqn
  have hdvd : p ^ a ∣ lcmInterval m k := h ▸ dvd_lcmInterval hqn.1 hqn.2
  obtain ⟨x, hx, ⟨c, rfl⟩⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha hdvd
  simp only [mem_Ioc] at hx
  rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by lia) with rfl | rfl | hc
  · lia
  · lia
  · have := Nat.mul_le_mul_left (p ^ a) hc
    lia

/-- **边界情形（部分）。** 若 `k ≥ 1` 且 `n < 2k`，则 `M(n+k,k) ≠ M(n,k)`。
证明只用 Bertrand 公设（Mathlib `Nat.exists_prime_lt_and_le_two_mul`）：
在 `((n+2k)/2, n+2k]` 中取素数 `p`。若 `p` 落在右区间，用 L1；若落在左区间，用 L1 的对偶。 -/
theorem erdos_677_boundary_of_lt {n k : ℕ} (hk : 0 < k) (hn : n < 2 * k) :
    lcmInterval (n + k) k ≠ lcmInterval n k := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ((n + 2 * k) / 2) (by lia)
  have hp1 : n < p := by lia
  have hp2 : p ≤ n + 2 * k := by lia
  have hp3 : n + 2 * k < 2 * p := by lia
  rcases le_or_gt p (n + k) with h | h
  · exact lcmInterval_ne_of_isPrimePow_left hp.isPrimePow (by simp only [mem_Ioc]; lia) le_rfl
      (by lia)
  · exact lcmInterval_ne_of_isPrimePow hp.isPrimePow (by simp only [mem_Ioc]; lia) (by lia)

/-! ## 边界情形 `m = n + k`：用 L4 归约 -/

/-- **L4 用于边界情形。** 若 `M(n+k,k) = M(n,k)`，则 `[n+1, n+2k]` 中的每个元素都整除
`lcm(1, …, 2k-1)`。 -/
theorem boundary_dvd_lcm {n k : ℕ} (hk : 0 < k) (h : lcmInterval (n + k) k = lcmInterval n k) :
    ∀ x ∈ Ioc n (n + 2 * k), x ∣ lcmInterval 0 (2 * k - 1) := by
  have hL4 := lcmInterval_dvd_lcmInterval_diff hk le_rfl h
  rw [show n + k - n - k = 0 by lia] at hL4
  intro x hx
  simp only [mem_Ioc] at hx
  rcases le_or_gt x (n + k) with hxk | hxk
  · exact (dvd_lcmInterval hx.1 hxk).trans (h ▸ hL4)
  · exact (dvd_lcmInterval (n := n + k) (k := k) hxk (by lia)).trans hL4

/-- 推论：若 `[n+1, n+2k]` 含素数 `p ≥ 2k`，则 `M(n+k,k) ≠ M(n,k)`。 -/
theorem erdos_677_boundary_of_prime {n k p : ℕ} (hk : 0 < k) (hp : p.Prime)
    (hpn : p ∈ Ioc n (n + 2 * k)) (hp2k : 2 * k ≤ p) :
    lcmInterval (n + k) k ≠ lcmInterval n k := by
  intro h
  have h1 : p ^ 1 ∣ lcmInterval 0 (2 * k - 1) := by
    rw [pow_one]; exact boundary_dvd_lcm hk h p hpn
  obtain ⟨y, hy, hy'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp one_pos h1
  simp only [mem_Ioc] at hy
  have := Nat.le_of_dvd (n := y) (by lia) (by simpa using hy')
  lia

/-- **大小估计。** 若 `M(n+k,k) = M(n,k)`，则 `(n+1)⋯(n+2k) ≤ (2k-1)!·lcm(1, …, 2k-1)`，
即 `2k·C(n+2k, 2k) ≤ lcm(1, …, 2k-1)`。 -/
theorem boundary_prod_le {n k : ℕ} (hk : 0 < k) (h : lcmInterval (n + k) k = lcmInterval n k) :
    ∏ i ∈ Ioc n (n + 2 * k), i ≤ (2 * k - 1)! * lcmInterval 0 (2 * k - 1) := by
  have hall : lcmInterval n (2 * k) ∣ lcmInterval 0 (2 * k - 1) :=
    Finset.lcm_dvd fun x hx ↦ boundary_dvd_lcm hk h x hx
  have hprod := prod_dvd_factorial_mul_lcmInterval' (show 0 < 2 * k by lia) n
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos _ _)) hprod).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (lcmInterval_pos _ _) hall))

/-! ## 边界情形：辅助引理 -/

lemma prodI_eq_factorial_mul_choose (n k : ℕ) : prodI n k = k ! * (n + k).choose k := by
  have h : prodI n k * n ! = (n + k)! := by
    induction k with
    | zero => simp [prodI]
    | succ k ih =>
      rw [prodI, mul_assoc, ih, ← add_assoc, Nat.factorial_succ]
  have h2 := Nat.add_choose_mul_factorial_mul_factorial n k
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
  rw [h, ← h2]; ring

lemma lcmInterval_zero_eq_lcmUpto (N : ℕ) : lcmInterval 0 N = Nat.lcmUpto N := by
  simp only [lcmInterval, Nat.lcmUpto, zero_add]
  congr 1

/-! ## `lcm(1..N) ≤ 4^N` -/

/-- **关键引理（Kummer）。** `lcm(1..N) ∣ lcm(1..⌈N/2⌉) · C(N, ⌊N/2⌋)`。 -/
theorem lcmUpto_dvd_lcmUpto_half_mul_choose (N : ℕ) :
    Nat.lcmUpto N ∣ Nat.lcmUpto ((N + 1) / 2) * N.choose (N / 2) := by
  have hC : N.choose (N / 2) ≠ 0 := (Nat.choose_pos (Nat.div_le_self N 2)).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero N)
    (Nat.mul_ne_zero (Nat.lcmUpto_ne_zero _) hC)]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) hC, Finsupp.add_apply,
    Nat.factorization_lcmUpto N hp, Nat.factorization_lcmUpto _ hp]
  set e := Nat.log p N
  set e' := Nat.log p ((N + 1) / 2)
  rcases le_or_gt e e' with h | h
  · exact h.trans (Nat.le_add_right _ _)
  -- 此时 `⌈N/2⌉ < p^e ≤ N`
  have hN : N ≠ 0 := by
    rintro rfl; simp [e] at h
  have he1 : 1 ≤ e := by lia
  have hpe : p ^ e ≤ N := Nat.pow_log_le_self p hN
  have hhalf : (N + 1) / 2 < p ^ e := Nat.lt_pow_of_log_lt hp.one_lt h
  -- `e ≤ e' + 1`
  have hle : e ≤ e' + 1 := by
    have h1 : (N + 1) / 2 < p ^ (e' + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
    have h2 : N < p ^ (e' + 2) := by
      rw [pow_succ]
      have := hp.two_le
      calc N < 2 * p ^ (e' + 1) := by lia
        _ ≤ p ^ (e' + 1) * p := by rw [mul_comm]; exact Nat.mul_le_mul_left _ this
    have := Nat.log_lt_of_lt_pow hN h2
    lia
  -- `v_p(C(N, ⌊N/2⌋)) ≥ 1`：第 `e` 位有进位
  have hv : 1 ≤ (N.choose (N / 2)).factorization p := by
    rw [Nat.factorization_choose hp (Nat.div_le_self N 2) (Nat.lt_succ_self e)]
    apply Finset.card_pos.2
    refine ⟨e, ?_⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨he1, Nat.lt_succ_self e⟩, ?_⟩
    rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
    lia
  lia

/-- **`lcm(1..N) ≤ 4^N`**（即 `ψ(N) ≤ N log 4`）。 -/
theorem lcmUpto_le_four_pow (N : ℕ) : Nat.lcmUpto N ≤ 4 ^ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases (show N = 0 ∨ N = 1 ∨ 2 ≤ N by lia) with rfl | rfl | hN
  · decide
  · decide
  have hC : N.choose (N / 2) ≤ 4 ^ (N / 2) := by
    rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show (m + m) / 2 = m by lia, show m + m = 2 * m by ring]
      exact Nat.centralBinom_le_four_pow m
    · rw [hm, show (2 * m + 1) / 2 = m by lia]
      exact Nat.choose_middle_le_pow m
  calc Nat.lcmUpto N ≤ Nat.lcmUpto ((N + 1) / 2) * N.choose (N / 2) :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (Nat.div_le_self N 2)))
          (lcmUpto_dvd_lcmUpto_half_mul_choose N)
    _ ≤ 4 ^ ((N + 1) / 2) * 4 ^ (N / 2) := Nat.mul_le_mul (ih _ (by lia)) hC
    _ = 4 ^ N := by rw [← pow_add]; congr 1; lia

/-! ## 边界情形 `m = n + k`：对所有 `k`、`n` 成立 -/

/-- **边界情形。** 对所有 `k ≥ 1` 和所有 `n`，`M(n+k,k) ≠ M(n,k)`。
`n < 2k` 用 Bertrand（`erdos_677_boundary_of_lt`）；`n ≥ 2k` 用大小估计：
`2k·C(n+2k,2k) ≤ lcm(1..2k-1) ≤ 4^{2k-1}`（`boundary_prod_le`、`lcmUpto_le_four_pow`），
而 `(4k+1)·C(4k,2k) ≥ 16^k`，矛盾。 -/
theorem erdos_677_boundary : ∀ k, 0 < k → ∀ n, lcmInterval (n + k) k ≠ lcmInterval n k := by
  intro k hk n
  rcases lt_or_ge n (2 * k) with hn | hn
  · exact erdos_677_boundary_of_lt hk hn
  intro h
  have h1 := boundary_prod_le hk h
  rw [prod_Ioc_eq_prodI, prodI_eq_factorial_mul_choose,
    show (2 * k)! = 2 * k * (2 * k - 1)! by
      rw [show 2 * k = (2 * k - 1) + 1 by lia, Nat.factorial_succ]; simp,
    lcmInterval_zero_eq_lcmUpto] at h1
  have h1' : 2 * k * (n + 2 * k).choose (2 * k) ≤ 4 ^ (2 * k - 1) := by
    have : (2 * k - 1)! * (2 * k * (n + 2 * k).choose (2 * k)) ≤
        (2 * k - 1)! * 4 ^ (2 * k - 1) := by
      calc (2 * k - 1)! * (2 * k * (n + 2 * k).choose (2 * k))
          = 2 * k * (2 * k - 1)! * (n + 2 * k).choose (2 * k) := by ring
        _ ≤ (2 * k - 1)! * Nat.lcmUpto (2 * k - 1) := h1
        _ ≤ (2 * k - 1)! * 4 ^ (2 * k - 1) :=
            Nat.mul_le_mul_left _ (lcmUpto_le_four_pow _)
    exact Nat.le_of_mul_le_mul_left this (Nat.factorial_pos _)
  have h3 : 4 ^ (2 * k) ≤ (4 * k + 1) * (4 * k).choose (2 * k) := by
    have := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (2 * k)
    rwa [Nat.centralBinom_eq_two_mul_choose, show 2 * (2 * k) = 4 * k by ring] at this
  have h5 : (4 * k).choose (2 * k) ≤ (n + 2 * k).choose (2 * k) := Nat.choose_le_choose _ (by lia)
  have e4 : 4 ^ (2 * k) = 4 * 4 ^ (2 * k - 1) := by
    rw [← pow_succ']; congr 1; lia
  have key : 4 * 4 ^ (2 * k - 1) * (2 * k) ≤ (4 * k + 1) * 4 ^ (2 * k - 1) := by
    calc 4 * 4 ^ (2 * k - 1) * (2 * k) = 4 ^ (2 * k) * (2 * k) := by rw [e4]
      _ ≤ (4 * k + 1) * (4 * k).choose (2 * k) * (2 * k) := Nat.mul_le_mul_right _ h3
      _ ≤ (4 * k + 1) * (n + 2 * k).choose (2 * k) * (2 * k) := by gcongr
      _ = (4 * k + 1) * (2 * k * (n + 2 * k).choose (2 * k)) := by ring
      _ ≤ (4 * k + 1) * 4 ^ (2 * k - 1) := Nat.mul_le_mul_left _ h1'
  have hpos : 0 < 4 ^ (2 * k - 1) := by positivity
  have : 4 * (2 * k) * 4 ^ (2 * k - 1) ≤ (4 * k + 1) * 4 ^ (2 * k - 1) := by
    calc 4 * (2 * k) * 4 ^ (2 * k - 1) = 4 * 4 ^ (2 * k - 1) * (2 * k) := by ring
      _ ≤ _ := key
  have := Nat.le_of_mul_le_mul_right this hpos
  lia

/-! ## 两种表述等价 -/

/-- **`m ≥ n + k` 写法与严格写法 `m > n + k` 等价。**
`→` 是平凡的；`←` 只需补上边界情形 `m = n + k`，即 `erdos_677_boundary`。 -/
theorem statementStrict_iff_statementFC : StatementStrict ↔ StatementFC := by
  refine ⟨fun h m n k hk hm ↦ ?_, statementFC_imp_strict⟩
  rcases Nat.eq_or_lt_of_le hm with hm | hm
  · rw [← hm]; exact erdos_677_boundary k hk n
  · exact h m n k hk hm

end Erdos677
