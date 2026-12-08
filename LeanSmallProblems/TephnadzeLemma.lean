module

public import Mathlib

/-!
# Tephnadze 单位根和引理的最优常数（arXiv:2612.06367）

Oleksiy Karlovych，*Sharp version of Tephnadze's lemma on some sums of roots of unity*，
[arXiv:2612.06367](https://arxiv.org/abs/2612.06367)（v1，2026-12-01）。

对 `m ≥ 2`、`0 ≤ q ≤ m − 1`，`Λ_m(q) = (1/m) Σ_{j=0}^{m-1} |Σ_{k=1}^{q} exp(2πijk/m)|`。
Tephnadze 证明了 `Λ_m(q) ≤ C_T ln(1 + min{q, m − q})`，`C_T = 7/2`。论文的 Theorem 1：
该不等式对 `C_opt = 2/ln 2` 成立，且这个常数是最优的。

## 本文件的结果（无 `sorry`、无 `native_decide`）

* `theorem_1`：`Λ_m(q) ≤ (2/ln 2) ln(1 + d)`，`d = min{q, m − q}`；`theorem_1_lt`：`q ≥ 1` 时严格。
* `Lambda_le_aux`、`Lambda_lt`：式 (9) `Λ_m(q) ≤ q/m + 1 + ln d < 2 + ln d`。
* `Lambda_pred`：`Λ_m(m − 1) = 2 − 2/m`；`optimal`：若不等式对某个常数 `C` 恒成立则
  `C ≥ 2/ln 2`；`isLeast_constant`：`2/ln 2` 是使不等式恒成立的最小常数。
* `tephnadze`：Tephnadze 原来的估计（`C_T = 7/2`）。
* 证明中的各步：式 (1)–(3)（`norm_geom_le_card`、`norm_geom_le_sub`、`norm_geom_root_le`），
  Jordan 不等式（`jordan'`），配对 (4)（`sum_pair_le`），和–积分比较 (6)–(7)（`sum_F_le`），
  积分 (8)（`integral_F`）。

## 与论文的差别

* 论文用 `d` 替换 `q`（式 (1)）；这里不做替换，而是直接证明 `|Σ_{k<q} ω^k| ≤ q` 与
  `≤ m − q`（后者由 `Σ_{k<m} ω^k = 0`），两者合起来就是 `≤ d`。
* `f(t) = min{d, m/(2t)}` 写成分段函数 `F`（`t ≤ m/(2d)` 时取 `d`），`t > 0` 时与原式相同
  （`F_eq_min`）；这样 `t = 0` 处不用处理 `m/0`。
* 最后一步 `2 + ln d ≤ (2/ln 2) ln(1 + d)`（`d ≥ 1`）：论文对 `g(x)` 求导；这里改用
  `x ≤ ((1+x)/2)²` 得 `ln x ≤ 2(ln(1+x) − ln 2)`，再用 `0 ≤ ln x`、`ln 2 < 1`。
* `theorem_1` 不需要 `m ≥ 2`（`m = 1` 时只有 `q = 0`，两边都是 0）；`isLeast_constant` 中的
  条件照论文写 `m ≥ 2`。
-/

@[expose] public section

open Finset Real

namespace TephnadzeLemma

/-! ### 定义 -/

/-- `Λ_m(q) = (1/m) Σ_{j=0}^{m-1} |Σ_{k=1}^{q} exp(2πijk/m)|`。 -/
noncomputable def Lambda (m q : ℕ) : ℝ :=
  1 / m * ∑ j ∈ range m, ‖∑ k ∈ Icc 1 q, Complex.exp (2 * π * Complex.I * j * k / m)‖

/-- 单位根 `ω_j = exp(2πij/m)`。 -/
noncomputable def root (m j : ℕ) : ℂ := Complex.exp (Complex.I * ((2 * π * j / m : ℝ) : ℂ))

theorem exp_eq_root_pow (m j k : ℕ) :
    Complex.exp (2 * π * Complex.I * j * k / m) = root m j ^ k := by
  rw [root, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem norm_root (m j : ℕ) : ‖root m j‖ = 1 := by
  rw [root, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem root_zero (m : ℕ) : root m 0 = 1 := by simp [root]

theorem root_pow_self {m : ℕ} (hm : m ≠ 0) (j : ℕ) : root m j ^ m = 1 := by
  rw [root, ← Complex.exp_natCast_mul]
  have : (m : ℂ) * (Complex.I * ((2 * π * j / m : ℝ) : ℂ)) = (j : ℕ) * (2 * π * Complex.I) := by
    push_cast
    field_simp
  rw [this, Complex.exp_nat_mul_two_pi_mul_I]

/-- `|ω_j − 1| = 2 |sin(πj/m)|`。 -/
theorem norm_root_sub_one (m j : ℕ) : ‖root m j - 1‖ = 2 * |sin (π * j / m)| := by
  rw [root, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  congr 3
  ring

theorem sin_pos_of_lt {m j : ℕ} (hj : 0 < j) (hjm : j < m) : 0 < sin (π * j / m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast hj.trans hjm
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hm]
  have : (j : ℝ) < m := by exact_mod_cast hjm
  nlinarith [pi_pos]

theorem root_ne_one {m j : ℕ} (hj : 0 < j) (hjm : j < m) : root m j ≠ 1 := by
  intro h
  have := norm_root_sub_one m j
  rw [h, sub_self, norm_zero] at this
  have := sin_pos_of_lt hj hjm
  rw [abs_of_pos this] at *
  linarith

/-! ### 内层和的三个估计 -/

/-- `Σ_{k=1}^{q} ω^k = ω Σ_{k=0}^{q-1} ω^k`。 -/
theorem sum_Icc_eq (ω : ℂ) (q : ℕ) : ∑ k ∈ Icc 1 q, ω ^ k = ω * ∑ k ∈ range q, ω ^ k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ, mul_add, pow_succ' ω q]

theorem norm_sum_exp_eq (m j q : ℕ) :
    ‖∑ k ∈ Icc 1 q, Complex.exp (2 * π * Complex.I * j * k / m)‖ =
      ‖∑ k ∈ range q, root m j ^ k‖ := by
  simp_rw [exp_eq_root_pow]
  rw [sum_Icc_eq, norm_mul, norm_root, one_mul]

variable {ω : ℂ}

/-- 三角不等式：`|Σ_{k<q} ω^k| ≤ q`。 -/
theorem norm_geom_le_card (hω : ‖ω‖ = 1) (q : ℕ) : ‖∑ k ∈ range q, ω ^ k‖ ≤ q := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hω]

theorem geom_self_eq_zero {m : ℕ} (hω1 : ω ≠ 1) (hωm : ω ^ m = 1) :
    ∑ k ∈ range m, ω ^ k = 0 := by
  rw [geom_sum_eq hω1, hωm, sub_self, zero_div]

/-- 由 `Σ_{k<m} ω^k = 0`：`|Σ_{k<q} ω^k| ≤ m − q`。 -/
theorem norm_geom_le_sub {m q : ℕ} (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) (hωm : ω ^ m = 1) (hq : q ≤ m) :
    ‖∑ k ∈ range q, ω ^ k‖ ≤ ((m - q : ℕ) : ℝ) := by
  have h := sum_range_add_sum_Ico (fun k => ω ^ k) hq
  rw [geom_self_eq_zero hω1 hωm] at h
  rw [eq_neg_of_add_eq_zero_left h, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hω]

/-- 几何级数：`|Σ_{k<q} ω^k| = |ω^q − 1| / |ω − 1| ≤ 2/|ω − 1|`。 -/
theorem norm_geom_le_inv (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) (q : ℕ) :
    ‖∑ k ∈ range q, ω ^ k‖ ≤ 2 / ‖ω - 1‖ := by
  rw [geom_sum_eq hω1, norm_div]
  gcongr
  calc ‖ω ^ q - 1‖ ≤ ‖ω ^ q‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hω, one_pow, norm_one]; norm_num

/-- `1 ≤ j ≤ m − 1` 时 `|Σ_{k<q} ω_j^k| ≤ 1/sin(πj/m)`。 -/
theorem norm_geom_root_le {m j : ℕ} (hj : 0 < j) (hjm : j < m) (q : ℕ) :
    ‖∑ k ∈ range q, root m j ^ k‖ ≤ 1 / sin (π * j / m) := by
  have h := norm_geom_le_inv (norm_root m j) (root_ne_one hj hjm) q
  rwa [norm_root_sub_one, abs_of_pos (sin_pos_of_lt hj hjm), div_mul_cancel_left₀ two_ne_zero,
    ← one_div] at h

/-! ### Jordan 不等式 -/

theorem jordan {m t : ℕ} (hm : 0 < m) (ht : 2 * t ≤ m) : 2 * t / m ≤ sin (π * t / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht' : (2 * t : ℝ) ≤ m := by exact_mod_cast ht
  have h := Real.mul_le_sin (x := π * t / m) (by positivity) (by
    rw [div_le_div_iff₀ hm' two_pos]; nlinarith [pi_pos])
  calc (2 * t / m : ℝ) = 2 / π * (π * t / m) := by field_simp
    _ ≤ _ := h

/-- `1 ≤ j ≤ m − 1` 时 `sin(πj/m) ≥ 2 min(j, m − j)/m`。 -/
theorem jordan' {m j : ℕ} (hjm : j < m) :
    2 * (min j (m - j) : ℕ) / m ≤ sin (π * j / m) := by
  have hm : 0 < m := by omega
  rcases le_total (2 * j) m with h | h
  · rw [min_eq_left (by omega)]
    exact jordan hm h
  · rw [min_eq_right (by omega)]
    have h' := jordan hm (t := m - j) (by omega)
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    calc _ ≤ sin (π * ((m - j : ℕ) : ℝ) / m) := h'
      _ = sin (π * j / m) := by
        rw [Nat.cast_sub hjm.le, ← Real.sin_pi_sub]
        congr 1
        field_simp
        ring

/-! ### 函数 `f(t) = min{d, m/(2t)}` 及其积分 -/

/-- 论文中的 `f(t) = min{d, m/(2t)}`（`f(0) = d`），写成分段形式：`t ≤ m/(2d)` 时取 `d`，
否则取 `m/(2t)`。`t > 0` 时两者相同（`F_eq_min`）。 -/
noncomputable def F (m d t : ℝ) : ℝ := if t ≤ m / (2 * d) then d else m / (2 * t)

theorem F_eq_min {m d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    F m d t = min d (m / (2 * t)) := by
  unfold F
  split_ifs with h
  · rw [min_eq_left]
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  · rw [min_eq_right]
    push Not at h
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at h
    nlinarith

theorem F_nonneg {m d t : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (ht : 0 ≤ t) : 0 ≤ F m d t := by
  unfold F
  split_ifs <;> positivity

/-- `f` 在 `[0, ∞)` 上单调不增。 -/
theorem F_antitoneOn {m d : ℝ} (hm : 0 < m) (hd : 0 < d) : AntitoneOn (F m d) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  simp only [Set.mem_Ici] at ht₁ ht₂
  unfold F
  have hs : 0 ≤ m / (2 * d) := by positivity
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h12.trans h1) h2
  · push Not at h1
    have : 0 < t₂ := lt_of_le_of_lt hs h1
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  · push Not at h2
    have : 0 < t₁ := lt_of_le_of_lt hs h2
    gcongr

/-- `∫_0^{m/2} f = (m/2)(1 + ln d)`（式 (8)）。 -/
theorem integral_F {m d : ℝ} (hm : 0 < m) (hd : 1 ≤ d) :
    ∫ t in (0 : ℝ)..m / 2, F m d t = m / 2 * (1 + log d) := by
  have hd0 : 0 < d := by linarith
  set s := m / (2 * d) with hs
  have hs0 : 0 < s := by positivity
  have hsm : s ≤ m / 2 := by
    rw [hs, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (F m d) MeasureTheory.volume a b :=
    fun a b ha hb => (F_antitoneOn hm hd0).mono (by
      intro t ht
      simp only [Set.mem_Ici]
      rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1]) |>.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 s le_rfl hs0.le)
    (hint s (m / 2) hs0.le (by positivity))]
  have h1 : ∫ t in (0 : ℝ)..s, F m d t = ∫ _t in (0 : ℝ)..s, d := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hs0.le] at ht
    unfold F
    exact ite_eq_left_iff.2 fun h => absurd ht.2 h
  have h2 : ∫ t in s..m / 2, F m d t = ∫ t in s..m / 2, m / 2 * t⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hsm] at ht
    have ht0 : 0 < t := hs0.trans_le ht.1
    simp only [F]
    split_ifs with h
    · have : t = s := le_antisymm h ht.1
      rw [this, hs]
      field_simp
    · field_simp
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hs0 (by positivity), smul_eq_mul, sub_zero]
  have : m / 2 / s = d := by rw [hs]; field_simp
  rw [this, hs]
  field_simp

/-- `Σ_{j=1}^{n} f(j) ≤ ∫_0^{m/2} f`（`n ≤ m/2`；式 (6)–(7)）。 -/
theorem sum_F_le {m d : ℝ} (hm : 0 < m) (hd : 1 ≤ d) (n : ℕ) (hn : (n : ℝ) ≤ m / 2) :
    ∑ j ∈ Ico 1 (n + 1), F m d j ≤ m / 2 * (1 + log d) := by
  have hd0 : 0 < d := by linarith
  have hanti := F_antitoneOn hm hd0
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (F m d) MeasureTheory.volume a b :=
    fun a b ha hb => hanti.mono (by
      intro t ht
      simp only [Set.mem_Ici]
      rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1]) |>.intervalIntegrable
  have h1 : ∑ j ∈ Ico 1 (n + 1), F m d j = ∑ i ∈ range n, F m d (0 + ((i + 1 : ℕ) : ℝ)) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring_nf
  have h2 := (hanti.mono (by
    intro t ht
    simp only [Set.mem_Ici]
    exact ht.1)).sum_le_integral (x₀ := 0) (a := n)
  rw [h1]
  refine h2.trans ?_
  rw [zero_add, ← integral_F hm hd,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 n le_rfl (Nat.cast_nonneg n))
      (hint n (m / 2) (Nat.cast_nonneg n) (by positivity))]
  have : 0 ≤ ∫ t in (n : ℝ)..m / 2, F m d t :=
    intervalIntegral.integral_nonneg hn fun t ht =>
      F_nonneg hm.le hd0.le ((Nat.cast_nonneg n).trans ht.1)
  linarith

/-! ### 把 `j` 与 `m − j` 配对（式 (4)） -/

theorem sum_pair_le (G : ℕ → ℝ) (hG : ∀ t, 0 ≤ G t) {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Ico 1 m, G (min j (m - j)) ≤ 2 * ∑ j ∈ Ico 1 (m / 2 + 1), G j := by
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ m / 2 + 1) (by omega : m / 2 + 1 ≤ m)]
  have hA : ∑ j ∈ Ico 1 (m / 2 + 1), G (min j (m - j)) = ∑ j ∈ Ico 1 (m / 2 + 1), G j :=
    sum_congr rfl fun j hj => by
      rw [mem_Ico] at hj
      rw [min_eq_left (by omega)]
  have hB : ∑ j ∈ Ico (m / 2 + 1) m, G (min j (m - j)) ≤ ∑ j ∈ Ico 1 (m / 2 + 1), G j := by
    have e : ∑ j ∈ Ico (m / 2 + 1) m, G (min j (m - j)) = ∑ j ∈ Ico (m / 2 + 1) m, G (m - j) :=
      sum_congr rfl fun j hj => by
        rw [mem_Ico] at hj
        rw [min_eq_right (by omega)]
    rw [e, sum_Ico_reflect G (m / 2 + 1) (by omega : m ≤ m + 1), show m + 1 - m = 1 by omega,
      show m + 1 - (m / 2 + 1) = m - m / 2 by omega]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
      fun j _ _ => hG j
  rw [hA]
  linarith

/-! ### 上界 -/

/-- 分出 `j = 0` 项：`Λ_m(q) = (1/m)(q + Σ_{j=1}^{m-1} |Σ_{k<q} ω_j^k|)`。 -/
theorem Lambda_eq {m : ℕ} (hm : 0 < m) (q : ℕ) :
    Lambda m q = 1 / m * (q + ∑ j ∈ Ico 1 m, ‖∑ k ∈ range q, root m j ^ k‖) := by
  rw [Lambda, sum_range_eq_add_Ico _ hm]
  simp only [norm_sum_exp_eq, root_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]

/-- 式 (2)–(5)：`1 ≤ j ≤ m − 1` 时 `|Σ_{k<q} ω_j^k| ≤ f(min(j, m − j))`。 -/
theorem norm_le_F {m q j : ℕ} (hqm : q < m) (hj : 0 < j) (hjm : j < m) :
    ‖∑ k ∈ range q, root m j ^ k‖ ≤ F m ((min q (m - q) : ℕ) : ℝ) ((min j (m - j) : ℕ) : ℝ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ht : (0 : ℝ) < ((min j (m - j) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < min j (m - j))
  have h1 : ‖∑ k ∈ range q, root m j ^ k‖ ≤ ((min q (m - q) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min (norm_geom_le_card (norm_root m j) q)
      (norm_geom_le_sub (norm_root m j) (root_ne_one hj hjm) (root_pow_self (by omega) j) hqm.le)
  have h2 : ‖∑ k ∈ range q, root m j ^ k‖ ≤ m / (2 * ((min j (m - j) : ℕ) : ℝ)) := by
    refine (norm_geom_root_le hj hjm q).trans ?_
    have hs := jordan' hjm
    calc 1 / sin (π * j / m) ≤ 1 / (2 * ((min j (m - j) : ℕ) : ℝ) / m) :=
          one_div_le_one_div_of_le (by positivity) hs
      _ = _ := one_div_div _ _
  unfold F
  split_ifs
  · exact h1
  · exact h2

/-- 式 (9) 之前的估计：`1 ≤ q ≤ m − 1` 时 `Λ_m(q) ≤ q/m + 1 + ln d`。 -/
theorem Lambda_le_aux {m q : ℕ} (hq1 : 1 ≤ q) (hqm : q < m) :
    Lambda m q ≤ q / m + 1 + log ((min q (m - q) : ℕ) : ℝ) := by
  have hm2 : 2 ≤ m := by omega
  have hm : (0 : ℝ) < m := by positivity
  have hd1 : (1 : ℝ) ≤ ((min q (m - q) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ min q (m - q))
  rw [Lambda_eq (by omega)]
  have hsum : ∑ j ∈ Ico 1 m, ‖∑ k ∈ range q, root m j ^ k‖ ≤
      2 * (m / 2 * (1 + log ((min q (m - q) : ℕ) : ℝ))) := by
    calc ∑ j ∈ Ico 1 m, ‖∑ k ∈ range q, root m j ^ k‖
        ≤ ∑ j ∈ Ico 1 m, F m ((min q (m - q) : ℕ) : ℝ) ((min j (m - j) : ℕ) : ℝ) :=
          sum_le_sum fun j hj => by
            rw [mem_Ico] at hj
            exact norm_le_F hqm (by omega) hj.2
      _ ≤ 2 * ∑ j ∈ Ico 1 (m / 2 + 1), F m ((min q (m - q) : ℕ) : ℝ) (j : ℝ) :=
          sum_pair_le (fun t => F m ((min q (m - q) : ℕ) : ℝ) (t : ℝ))
            (fun t => F_nonneg hm.le (by positivity) (Nat.cast_nonneg t)) hm2
      _ ≤ _ := by
          gcongr
          exact sum_F_le hm hd1 (m / 2) (Nat.cast_div_le.trans (by norm_num))
  calc 1 / (m : ℝ) * (q + ∑ j ∈ Ico 1 m, ‖∑ k ∈ range q, root m j ^ k‖)
      ≤ 1 / m * (q + 2 * (m / 2 * (1 + log ((min q (m - q) : ℕ) : ℝ)))) := by gcongr
    _ = _ := by field_simp; ring

/-- 式 (9)：`1 ≤ q ≤ m − 1` 时 `Λ_m(q) < 2 + ln d`。 -/
theorem Lambda_lt {m q : ℕ} (hq1 : 1 ≤ q) (hqm : q < m) :
    Lambda m q < 2 + log ((min q (m - q) : ℕ) : ℝ) := by
  have h := Lambda_le_aux hq1 hqm
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have : (q : ℝ) / m < 1 := by
    rw [div_lt_one hm]
    exact_mod_cast hqm
  linarith

/-- `x ≥ 1` 时 `2 + ln x ≤ (2/ln 2) ln(1 + x)`。
（论文用求导证明；这里用 `x ≤ ((1+x)/2)²` 与 `ln 2 < 1`。） -/
theorem two_add_log_le {x : ℝ} (hx : 1 ≤ x) : 2 + log x ≤ 2 / log 2 * log (1 + x) := by
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hl2' : log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ log x := Real.log_nonneg hx
  have h1 : log x ≤ 2 * (log (1 + x) - log 2) := by
    have h := Real.log_le_log hx0 (show x ≤ ((1 + x) / 2) ^ 2 by nlinarith [sq_nonneg (x - 1)])
    rw [Real.log_pow, Real.log_div (by positivity) two_ne_zero] at h
    push_cast at h
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  nlinarith [mul_nonneg hlogx (sub_nonneg.2 hl2'.le)]

/-! ### Theorem 1 -/

/-- **Theorem 1**（上界）：`0 ≤ q ≤ m − 1`、`d = min{q, m − q}` 时
`Λ_m(q) ≤ (2/ln 2) ln(1 + d)`。（论文要求 `m ≥ 2`；`m = 1` 时只有 `q = 0`，不等式两边都是 0，
所以这里不需要这个条件。） -/
theorem theorem_1 {m q : ℕ} (hq : q < m) :
    Lambda m q ≤ 2 / log 2 * log (1 + ((min q (m - q) : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · simp [Lambda]
  · have hd : (1 : ℝ) ≤ ((min q (m - q) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ min q (m - q))
    exact (Lambda_lt hq1 hq).le.trans (two_add_log_le hd)

/-- `q ≥ 1` 时 Theorem 1 的不等式是严格的。 -/
theorem theorem_1_lt {m q : ℕ} (hq1 : 1 ≤ q) (hq : q < m) :
    Lambda m q < 2 / log 2 * log (1 + ((min q (m - q) : ℕ) : ℝ)) := by
  have hd : (1 : ℝ) ≤ ((min q (m - q) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ min q (m - q))
  exact (Lambda_lt hq1 hq).trans_le (two_add_log_le hd)

/-- Tephnadze 原来的估计（常数 `C_T = 7/2`）是 Theorem 1 的推论。 -/
theorem tephnadze {m q : ℕ} (hq : q < m) :
    Lambda m q ≤ 7 / 2 * log (1 + ((min q (m - q) : ℕ) : ℝ)) := by
  refine (theorem_1 hq).trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by
    have : (0 : ℝ) ≤ ((min q (m - q) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)))
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have := Real.log_two_gt_d9
  rw [div_le_iff₀ hl2]
  norm_num at this
  linarith

/-! ### 常数 `2/ln 2` 的最优性（§3） -/

/-- `Λ_m(m − 1) = 2 − 2/m`。 -/
theorem Lambda_pred {m : ℕ} (hm : 2 ≤ m) : Lambda m (m - 1) = 2 - 2 / m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Lambda_eq (by omega), Nat.add_sub_cancel]
  have h : ∀ j ∈ Ico 1 (n + 1), ‖∑ k ∈ range n, root (n + 1) j ^ k‖ = 1 := by
    intro j hj
    rw [mem_Ico] at hj
    have hz := geom_self_eq_zero (root_ne_one (by omega) hj.2) (root_pow_self (by omega) j)
    rw [sum_range_succ] at hz
    rw [eq_neg_of_add_eq_zero_left hz, norm_neg, norm_pow, norm_root, one_pow]
  rw [sum_congr rfl h, sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

/-- **Theorem 1**（最优性）：若 `Λ_m(q) ≤ C ln(1 + d)` 对所有 `m ≥ 2`、`0 ≤ q ≤ m − 1` 成立，
则 `C ≥ 2/ln 2`。 -/
theorem optimal {C : ℝ}
    (hC : ∀ m q : ℕ, 2 ≤ m → q < m → Lambda m q ≤ C * log (1 + ((min q (m - q) : ℕ) : ℝ))) :
    2 / log 2 ≤ C := by
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have h : ∀ m : ℕ, 2 ≤ m → 2 - 2 / (m : ℝ) ≤ C * log 2 := by
    intro m hm
    have := hC m (m - 1) hm (by omega)
    rwa [Lambda_pred hm, show min (m - 1) (m - (m - 1)) = 1 by omega, Nat.cast_one,
      show (1 : ℝ) + 1 = 2 by norm_num] at this
  rw [div_le_iff₀ hl2]
  by_contra hlt
  push Not at hlt
  set ε := 2 - C * log 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (2 / ε))
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) < m := (le_max_left _ _).trans_lt hm
    exact_mod_cast this.le
  have hmε : 2 / ε < m := (le_max_right _ _).trans_lt hm
  have hm0 : (0 : ℝ) < m := by positivity
  have h2 : 2 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm0]
    rw [div_lt_iff₀ hε0] at hmε
    linarith
  have := h m hm2
  linarith

/-- 常数 `2/ln 2` 恰为使不等式对所有 `m`、`q` 成立的最小常数。 -/
theorem isLeast_constant :
    IsLeast {C : ℝ | ∀ m q : ℕ, 2 ≤ m → q < m →
      Lambda m q ≤ C * log (1 + ((min q (m - q) : ℕ) : ℝ))} (2 / log 2) :=
  ⟨fun _ _ _ hq => theorem_1 hq, fun _ hC => optimal hC⟩

end TephnadzeLemma
