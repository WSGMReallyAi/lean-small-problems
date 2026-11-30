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
* `statementFC_imp_original`：本文件（formal-conjectures）的 `m ≥ n + k` 版本蕴含 Erdős 1979
  原始的 `m > n + k` 版本。
* `lcmInterval_two_strictMono`：`M(n,2) = (n+1)(n+2)` 严格递增。
* L1 `erdos_677_L1`、L2 `lossFactor_dvd_factorial`、L3 `prod_le_factorial_mul_prod`、
  L4 `lcmInterval_dvd_lcmInterval_diff` 及合并归约 `counterexample_necessary`
  （见 `notes/erdos677.md`）。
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

/-! ## 忠实性：Erdős 1979 原始表述（`m > n + k`） -/

/-- formal-conjectures 的版本（`m ≥ n + k`，含边界 `m = n + k`）。 -/
def StatementFC : Prop :=
  ∀ (m n k : ℕ), k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k

/-- Erdős 1979 的原始版本（`m > n + k`）。 -/
def StatementOriginal : Prop :=
  ∀ (m n k : ℕ), k > 0 → m > n + k → lcmInterval m k ≠ lcmInterval n k

/-- formal-conjectures 的版本更强：它蕴含原始版本。 -/
theorem statementFC_imp_original : StatementFC → StatementOriginal :=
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

/-- 若素数幂 `q` 落在 `[m+1, m+k]` 且 `n + k < q`，则 `M(m,k) ≠ M(n,k)`。 -/
theorem lcmInterval_ne_of_isPrimePow {m n k q : ℕ} (hq : IsPrimePow q)
    (hqm : q ∈ Ioc m (m + k)) (hnq : n + k < q) : lcmInterval m k ≠ lcmInterval n k := by
  intro h
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  simp only [mem_Ioc] at hqm
  have hdvd : p ^ a ∣ lcmInterval n k := h ▸ dvd_lcmInterval hqm.1 hqm.2
  obtain ⟨x, hx, hx'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha hdvd
  simp only [mem_Ioc] at hx
  have := Nat.le_of_dvd (by lia) hx'
  lia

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

/-- **L4。** 若 `m ≥ n + k`、`k ≥ 1` 且 `M(m,k) = M(n,k)`，记 `d = m - n`，则
`M(m,k) ∣ lcm(d-k+1, …, d+k-1)`（右边写作 `lcmInterval (d - k) (2k - 1)`）。 -/
theorem lcmInterval_dvd_lcmInterval_diff {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (h : lcmInterval m k = lcmInterval n k) :
    lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) := by
  rw [← Nat.factorization_prime_le_iff_dvd (lcmInterval_pos _ _).ne' (lcmInterval_pos _ _).ne']
  intro p hp
  rcases Nat.eq_zero_or_pos ((lcmInterval m k).factorization p) with ha | ha
  · rw [ha]; exact Nat.zero_le _
  have h1 : p ^ (lcmInterval m k).factorization p ∣ lcmInterval m k := Nat.ordProj_dvd _ _
  have h2 : p ^ (lcmInterval m k).factorization p ∣ lcmInterval n k := h ▸ h1
  obtain ⟨x, hx, hx'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha h1
  obtain ⟨y, hy, hy'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp ha h2
  simp only [mem_Ioc] at hx hy
  have h3 := (Nat.dvd_sub hx' hy').trans
    (dvd_lcmInterval (n := m - n - k) (k := 2 * k - 1) (i := x - y) (by lia) (by lia))
  exact (hp.pow_dvd_iff_le_factorization (lcmInterval_pos _ _).ne').1 h3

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

end Erdos677
