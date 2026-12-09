module

public import Mathlib

/-!
# Cusick 数字和不等式只在二进制成立（arXiv:2612.12249）

Dawid Tarłowski，*Cusick's sum-of-digits inequality characterizes base two*，
[arXiv:2612.12249](https://arxiv.org/abs/2612.12249)（v1，2026-12-08）。

记 `s_b(n)` 为 `n` 的 `b` 进制数字和，`Δ_t(n) = s_b(n+t) − s_b(n)`，
`μ_t(d)` 为 `{n : Δ_t(n) = d}` 的渐近密度，`c_t = μ_t(ℕ)` 为 `{n : Δ_t(n) ≥ 0}` 的渐近密度。
Cusick 猜想（已由他人证明）说 `b = 2` 时对一切 `t ≥ 1` 有 `c_t > 1/2`。
论文证明这个性质在任何 `b ≥ 3` 都不成立。

## 本文件的结果（无 `sorry`、无 `native_decide`）

`b ≥ 3` 的部分全部无条件：

* `theorem_1_1`：**Theorem 1.1**，`b ≥ 3` 时 `c_t < 1/2` 与 `c_t > 1/2` 各有无穷多个 `t`。
* `theorem_4_1_three`、`theorem_4_1_four`、`theorem_4_1_ge_five`：**Theorem 4.1** 中
  `b = 3, 4, ≥ 5` 的行（`T_≤`、`T_<` 用 `IsLeast` 表述）；`table_three`、`table_four`：
  证明中的数值表；`mu_three_23`、`mu_four_2`、`mu_four_11`：证明中的三个显式测度。
* `observation_4_2`：**Observation 4.2** 的 `b ≥ 3` 部分；`H_eq_div`：`H_t(x) ∈ ℤ[1/b]`。
* `no_common_median`：`b ≥ 3` 时所有 `μ_t` 没有公共中位数。
* 式 (2.1)（`mu_one_eq`、`mu_one_eq_zero`）、(2.2)（`mu_recursion`）、(2.3)（`H_recursion`）、
  (2.4)（`H_one`）、(2.5)（`H_small`）、(2.6)（`c_small`、`c_pred`）、(3.1)（`c_four_11`）、
  (3.2)（`c_three_23`）、`μ_{bt} = μ_t`（`mu_mul`、`H_mul`）。
* 对一切 `b ≥ 2`、`t`、`x`、`d`，`H_t(x)`、`c_t`、`μ_t(d)` 作为密度存在
  （`hasDensity_H`、`hasDensity_c`、`hasDensity_mu`），且 `c_t = Σ_{0≤d≤s(t)} μ_t(d)`（`c_eq_sum_mu`）。

`b = 2` 的部分以**显式假设**给出：

* `CusickConjecture`：式 (1.2)，`c_t^{(2)} > 1/2`（Spiegelhofer–Wallner 等已证明，本文件未形式化）；
* `CusickLower`：式 (1.3) 的第二部分，`μ_t^{(2)}(−ℕ) ≥ 1/2`（论文引用 [2]、[14]，本文件未形式化）。
* 在这些假设下：`theorem_4_1_two`（`T_≤(2) = T_<(2) = ∞`）、`observation_4_2_two`、
  `common_median_iff`（有公共中位数 ⇔ `b = 2`）。

## 与论文的差别

* 论文用测度递推 (2.2)（引用 [1]、[4]）计算 `c_t`。这里先证明**周期性**：若 `t < b^L`、
  `L ≤ M` 且 `s(t) − (M−L)(b−1) < x`，则 `x ≤ Δ_t(n)` 只依赖于 `n mod b^M`（`ge_iff_mod`；
  证明见 `delta_carry`：进位越过第 `M` 位时 `Δ_t(n)` 足够小）。于是 `{n : Δ_t(n) ≥ x}` 是周期集，
  密度等于一个周期内的计数除以 `b^M`（`hasDensity_of_periodic`）。
* 具体数值（如 `c_23^{(3)} = 110/243`）因此化为有限计数，用结构递归的 `ds`、`cnt` 由内核
  `decide +kernel` 检查（最大周期 `3^7 = 2187`），没有用 `native_decide`。`ds_eq` 证明 `ds` 与
  `Nat.digits` 的数字和相同。
* 递推 (2.2)、(2.3) 在论文中是引用的已知结果；这里给出证明（`hasDensity_tb`，基于按余数分解密度
  的 `hasDensity_residue`）。
* 渐近密度定义为 `|A ∩ [0, N)| / N → δ`（`HasDensity`）；`density` 取极限（`limUnder`），
  上述存在性定理保证本文件用到的极限都存在。
* `T_≤(b)`、`T_<(b)` 用 `IsLeast` 表述；`b ≥ 5` 时 `⌈b/2⌉` 写成自然数除法 `(b+1)/2`。
* 中位数 `IsMedian b t m` 用 `{n : Δ_t(n) ≤ m}`、`{n : Δ_t(n) ≥ m}` 的密度表述。
* 未形式化：`μ_t` 是概率测度（`Σ_d μ_t(d) = 1`）与均值为零（论文第 1 页称为已知或容易）；
  `b = 2` 的 (1.2)、(1.3)（作为假设）。
-/

@[expose] public section

open Finset Filter Topology

namespace CusickBase

/-! ## 1. 数字和 -/

/-- 论文中的 `s_b(n)`：`n` 的 `b` 进制数字和。 -/
def s (b n : ℕ) : ℕ := (Nat.digits b n).sum

@[simp] lemma s_zero (b : ℕ) : s b 0 = 0 := by simp [s]

lemma s_add_mul {b : ℕ} (hb : 2 ≤ b) {d : ℕ} (hd : d < b) (q : ℕ) :
    s b (d + b * q) = d + s b q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · rw [s, Nat.digits_add b (by omega) 0 q hd (Or.inr hq.ne')]; simp [s]
  · rw [s, Nat.digits_add b (by omega) d q hd (Or.inl hd0.ne')]; simp [s]

lemma s_eq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : s b n = n % b + s b (n / b) := by
  conv_lhs => rw [← Nat.mod_add_div n b]
  exact s_add_mul hb (Nat.mod_lt _ (by omega)) _

lemma s_of_lt {b : ℕ} (hb : 2 ≤ b) {d : ℕ} (hd : d < b) : s b d = d := by
  simpa using s_add_mul hb hd 0

lemma s_one {b : ℕ} (hb : 2 ≤ b) : s b 1 = 1 := s_of_lt hb (by omega)

lemma s_mul_pow_add {b : ℕ} (hb : 2 ≤ b) (M q r : ℕ) (hr : r < b ^ M) :
    s b (q * b ^ M + r) = s b q + s b r := by
  induction M generalizing r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ M ih =>
    have hb0 : 0 < b := by omega
    have h1 : q * b ^ (M + 1) + r = r % b + b * (q * b ^ M + r / b) := by
      conv_lhs => rw [← Nat.mod_add_div r b]
      ring
    have h2 : r / b < b ^ M := by
      rw [Nat.div_lt_iff_lt_mul hb0]; rwa [← pow_succ]
    rw [h1, s_add_mul hb (Nat.mod_lt _ hb0), ih _ h2, s_eq hb r]
    ring

lemma s_pow_add {b : ℕ} (hb : 2 ≤ b) {M w : ℕ} (hw : w < b ^ M) :
    s b (b ^ M + w) = 1 + s b w := by
  simpa [s_one hb] using s_mul_pow_add hb M 1 w hw

lemma s_succ_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : s b (n + 1) ≤ s b n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hb0 : 0 < b := by omega
    have hn := Nat.mod_add_div n b
    have hlt := Nat.mod_lt n hb0
    rw [s_eq hb n]
    by_cases h : n % b + 1 < b
    · have : n + 1 = (n % b + 1) + b * (n / b) := by omega
      rw [this, s_add_mul hb h]; omega
    · have hnb : n % b = b - 1 := by omega
      have hpos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp at hnb; omega
        · exact h0
      have : n + 1 = 0 + b * (n / b + 1) := by
        have := Nat.mod_add_div n b; rw [mul_add]; omega
      rw [this, s_add_mul hb hb0]
      have := ih (n / b) (Nat.div_lt_self hpos (by omega))
      omega

lemma s_add_le {b : ℕ} (hb : 2 ≤ b) (x y : ℕ) : s b (x + y) ≤ s b x + s b y := by
  induction h : x + y using Nat.strong_induction_on generalizing x y with
  | _ m ih =>
    have hb0 : 0 < b := by omega
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx hy; simp
    have hx := Nat.mod_add_div x b
    have hy := Nat.mod_add_div y b
    have hxl := Nat.mod_lt x hb0
    have hyl := Nat.mod_lt y hb0
    have hlt : x / b + y / b < m := by
      have h1 : x / b + y / b ≤ (x + y) / b := Nat.div_add_div_le_add_div (x := x) (y := y) (z := b)
      have h2 : (x + y) / b < x + y := Nat.div_lt_self (by omega) (by omega)
      omega
    rw [s_eq hb x, s_eq hb y]
    by_cases hc : x % b + y % b < b
    · have : x + y = (x % b + y % b) + b * (x / b + y / b) := by
        rw [mul_add]; omega
      rw [← h, this, s_add_mul hb hc]
      have := ih _ hlt (x / b) (y / b) rfl
      omega
    · have : x + y = (x % b + y % b - b) + b * (x / b + y / b + 1) := by
        rw [mul_add, mul_add]; omega
      rw [← h, this, s_add_mul hb (by omega)]
      have h1 := ih _ hlt (x / b) (y / b) rfl
      have h2 := s_succ_le hb (x / b + y / b)
      omega

lemma s_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : s b (b ^ k - 1) = k * (b - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ b ^ k := Nat.one_le_pow _ _ (by omega)
    have : b ^ (k + 1) - 1 = (b - 1) + b * (b ^ k - 1) := by
      rw [pow_succ]
      zify [hk, Nat.one_le_iff_ne_zero.mpr (by positivity : b ^ k * b ≠ 0), (by omega : 1 ≤ b)]
      ring
    rw [this, s_add_mul hb (by omega), ih]
    ring

/-! ### 可由内核计算的数字和 -/

/-- 带燃料的数字和（结构递归，内核可直接计算）。 -/
def dsF (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n = 0 then 0 else n % b + dsF b k (n / b)

/-- 可计算版本的数字和，`ds b n = s b n`（`ds_eq`）。 -/
def ds (b n : ℕ) : ℕ := dsF b n n

lemma dsF_eq {b : ℕ} (hb : 2 ≤ b) : ∀ k n, n ≤ k → dsF b k n = s b n := by
  intro k
  induction k with
  | zero => intro n hn; simp [dsF, Nat.le_zero.mp hn]
  | succ k ih =>
    intro n hn
    simp only [dsF]
    split_ifs with h
    · simp [h]
    · rw [ih _ (by
          have := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega : 1 < b); omega),
        s_eq hb n]

lemma ds_eq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : ds b n = s b n := dsF_eq hb n n le_rfl

/-- 结构递归的计数函数（内核可计算），`cnt (decide ∘ p) N = Nat.count p N`。 -/
def cnt (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt f n + if f n then 1 else 0

lemma cnt_eq_count (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    cnt (fun n => decide (p n)) N = Nat.count p N := by
  induction N with
  | zero => simp [cnt]
  | succ N ih => simp [cnt, Nat.count_succ, ih]

/-! ## 2. 渐近密度 -/

open Classical in
/-- `[0, N)` 中属于 `A` 的自然数个数。 -/
noncomputable def countBelow (A : Set ℕ) (N : ℕ) : ℕ := ((range N).filter (· ∈ A)).card

/-- `A` 的渐近密度存在且等于 `δ`：`|A ∩ [0, N)| / N → δ`。 -/
def HasDensity (A : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (countBelow A N : ℝ) / N) atTop (𝓝 δ)

/-- 渐近密度（存在时；不存在时是 `limUnder` 的任意值，本文件只在存在时使用）。 -/
noncomputable def density (A : Set ℕ) : ℝ :=
  limUnder atTop (fun N : ℕ => (countBelow A N : ℝ) / N)

lemma HasDensity.density_eq {A : Set ℕ} {δ : ℝ} (h : HasDensity A δ) : density A = δ :=
  h.limUnder_eq

lemma HasDensity.unique {A : Set ℕ} {δ δ' : ℝ} (h : HasDensity A δ) (h' : HasDensity A δ') :
    δ = δ' := tendsto_nhds_unique h h'

lemma countBelow_eq_count (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    countBelow {n | p n} N = Nat.count p N := by
  classical
  rw [Nat.count_eq_card_filter_range, countBelow]
  congr 1
  ext n; simp

lemma countBelow_congr {A B : Set ℕ} (h : ∀ n, n ∈ A ↔ n ∈ B) (N : ℕ) :
    countBelow A N = countBelow B N := by
  have : A = B := Set.ext h
  subst this; rfl

lemma HasDensity.congr {A B : Set ℕ} {δ : ℝ} (hA : HasDensity A δ) (h : ∀ n, n ∈ A ↔ n ∈ B) :
    HasDensity B δ := by
  have : A = B := Set.ext h
  subst this; exact hA

lemma count_congr' {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ k < n, p k ↔ q k) : Nat.count p n = Nat.count q n :=
  le_antisymm (Nat.count_mono_left fun k hk => (h k hk).1)
    (Nat.count_mono_left fun k hk => (h k hk).2)

/-- 周期为 `P` 的集合（`p n ↔ p (n % P)`）的密度是一个周期内的计数除以 `P`。 -/
theorem hasDensity_of_periodic (p : ℕ → Prop) [DecidablePred p] {P : ℕ} (hP : 0 < P)
    (hp : ∀ n, p n ↔ p (n % P)) : HasDensity {n | p n} (Nat.count p P / P) := by
  have hshift : ∀ N, Nat.count p (P + N) = Nat.count p P + Nat.count p N := by
    intro N
    rw [Nat.count_add]
    congr 1
    apply count_congr'
    intro k _
    rw [hp (P + k), hp k, Nat.add_mod_left]
  have hdecomp : ∀ k j, Nat.count p (k * P + j) = k * Nat.count p P + Nat.count p j := by
    intro k j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * P + j = P + (k * P + j) by ring, hshift, ih]; ring
  unfold HasDensity
  simp_rw [countBelow_eq_count]
  set c := Nat.count p P
  have hbound : ∀ N : ℕ, 0 < N →
      |(Nat.count p N : ℝ) / N - c / P| ≤ P / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hP' : (0 : ℝ) < P := by exact_mod_cast hP
    have hd := hdecomp (N / P) (N % P)
    rw [Nat.div_add_mod'] at hd
    have hj : (Nat.count p (N % P) : ℝ) ≤ P := by
      have := (Nat.count_le (p := p) (n := N % P))
      have h2 := Nat.mod_lt N hP
      exact_mod_cast (by omega : Nat.count p (N % P) ≤ P)
    have hc : (c : ℝ) ≤ P := by exact_mod_cast (Nat.count_le (p := p) (n := P))
    have hNeq : (N : ℝ) = (N / P : ℕ) * P + (N % P : ℕ) := by
      exact_mod_cast (Nat.div_add_mod' N P).symm
    have hmod : ((N % P : ℕ) : ℝ) ≤ P := by exact_mod_cast (Nat.mod_lt N hP).le
    have key : (Nat.count p N : ℝ) / N - c / P
        = ((Nat.count p (N % P) : ℝ) - (N % P : ℕ) * c / P) / N := by
      rw [hd]; push_cast
      field_simp
      rw [hNeq]; ring
    rw [key, abs_div, abs_of_pos hN']
    apply div_le_div_of_nonneg_right _ hN'.le
    have h0 : (0 : ℝ) ≤ Nat.count p (N % P) := by positivity
    have he0 : (0 : ℝ) ≤ (N % P : ℕ) * c / P := by positivity
    have heP : ((N % P : ℕ) : ℝ) * c / P ≤ P := by
      rw [div_le_iff₀ hP']; nlinarith
    rw [abs_le]; constructor <;> linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact hbound N hN
  · exact tendsto_const_div_atTop_nhds_zero_nat (P : ℝ)

/-! ## 3. `Δ_t(n)` 与周期性 -/

/-- 论文中的 `Δ_t^{(b)}(n) = s_b(n + t) − s_b(n)`。 -/
def delta (b t n : ℕ) : ℤ := (s b (n + t) : ℤ) - s b n

lemma delta_le {b : ℕ} (hb : 2 ≤ b) (t n : ℕ) : delta b t n ≤ s b t := by
  have := s_add_le hb n t
  unfold delta; omega

/-- 没有进位越过第 `M` 位时，`Δ_t(n) = Δ_t(n mod b^M)`。 -/
lemma delta_mod_of_lt {b : ℕ} (hb : 2 ≤ b) {t M n : ℕ} (hc : n % b ^ M + t < b ^ M) :
    delta b t n = delta b t (n % b ^ M) := by
  have hn := Nat.div_add_mod' n (b ^ M)
  have hr := Nat.mod_lt n (show 0 < b ^ M by positivity)
  have e1 : n + t = n / b ^ M * b ^ M + (n % b ^ M + t) := by omega
  have hsn : s b n = s b (n / b ^ M) + s b (n % b ^ M) := by
    conv_lhs => rw [← Nat.div_add_mod' n (b ^ M)]
    exact s_mul_pow_add hb M _ _ hr
  unfold delta
  rw [e1, s_mul_pow_add hb M _ _ hc, hsn]
  push_cast; ring

/-- 有进位越过第 `M` 位时（`t < b^L`，`L ≤ M`），`Δ_t(n) ≤ Δ_t(n mod b^M) ≤ s(t) − (M−L)(b−1)`。 -/
lemma delta_carry {b : ℕ} (hb : 2 ≤ b) {t L M n : ℕ} (ht : t < b ^ L) (hLM : L ≤ M)
    (hc : b ^ M ≤ n % b ^ M + t) :
    delta b t n ≤ delta b t (n % b ^ M) ∧
      delta b t (n % b ^ M) ≤ (s b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) := by
  have hb0 : 0 < b := by omega
  set r := n % b ^ M with hr_def
  set q := n / b ^ M
  have hn : q * b ^ M + r = n := Nat.div_add_mod' n (b ^ M)
  have hr : r < b ^ M := Nat.mod_lt n (by positivity)
  have hpow : b ^ M = b ^ (M - L) * b ^ L := by rw [← pow_add, Nat.sub_add_cancel hLM]
  set u := r / b ^ L
  set v := r % b ^ L
  have hr' : u * b ^ L + v = r := Nat.div_add_mod' r (b ^ L)
  have hv : v < b ^ L := Nat.mod_lt r (by positivity)
  have hu : u < b ^ (M - L) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [← hpow]; exact hr
  have hbL : 0 < b ^ L := by positivity
  -- `u = b^(M−L) − 1`
  have hu' : u + 1 = b ^ (M - L) := by
    by_contra hne
    have h2 : u + 2 ≤ b ^ (M - L) := by omega
    have h3 : (u + 2) * b ^ L ≤ b ^ M := by rw [hpow]; exact Nat.mul_le_mul_right _ h2
    have : r + t < (u + 2) * b ^ L := by
      rw [← hr']; nlinarith
    omega
  have hvt : b ^ L ≤ v + t := by
    by_contra hlt
    have : r + t < (u + 1) * b ^ L := by rw [← hr']; nlinarith
    rw [hu', ← hpow] at this; omega
  set w := v + t - b ^ L
  have hw : w < b ^ L := by omega
  have hwM : w < b ^ M := by
    have : b ^ L ≤ b ^ M := Nat.pow_le_pow_right hb0 hLM
    omega
  have hrt : r + t = b ^ M + w := by
    have e1 : v + t = b ^ L + w := by omega
    have e2 : b ^ M = u * b ^ L + b ^ L := by rw [hpow, ← hu']; ring
    omega
  have hsu : s b u = (M - L) * (b - 1) := by
    have : u = b ^ (M - L) - 1 := Nat.eq_sub_of_add_eq hu'
    rw [this, s_pow_sub_one hb]
  have hsr : s b r = s b u + s b v := by rw [← hr', s_mul_pow_add hb L _ _ hv]
  have hsrt : s b (r + t) = 1 + s b w := by rw [hrt, s_pow_add hb hwM]
  have hsvt : s b (v + t) = 1 + s b w := by
    rw [show v + t = b ^ L + w by omega, s_pow_add hb hw]
  have hsub := s_add_le hb v t
  have hnt : n + t = (q + 1) * b ^ M + w := by
    have : (q + 1) * b ^ M = q * b ^ M + b ^ M := by ring
    omega
  have hsnt : s b (n + t) = s b (q + 1) + s b w := by rw [hnt, s_mul_pow_add hb M _ _ hwM]
  have hsn : s b n = s b q + s b r := by rw [← hn, s_mul_pow_add hb M _ _ hr]
  have hq1 := s_succ_le hb q
  have hcast : (((M - L) * (b - 1) : ℕ) : ℤ) = ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ b)]; ring
  unfold delta
  constructor
  · rw [hsnt, hsn, hsrt]; push_cast; omega
  · rw [hsrt, hsr, hsu, ← hcast]; push_cast; omega

/-- 周期性：若 `s(t) − (M−L)(b−1) < d`，则 `d ≤ Δ_t(n)` 只依赖于 `n mod b^M`。 -/
lemma ge_iff_mod {b : ℕ} (hb : 2 ≤ b) {t L M : ℕ} (ht : t < b ^ L) (hLM : L ≤ M) {d : ℤ}
    (hd : (s b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) < d) (n : ℕ) :
    d ≤ delta b t n ↔ d ≤ delta b t (n % b ^ M) := by
  by_cases hc : n % b ^ M + t < b ^ M
  · rw [delta_mod_of_lt hb hc]
  · obtain ⟨h1, h2⟩ := delta_carry hb ht hLM (not_lt.mp hc)
    constructor <;> intro h <;> omega

lemma eq_iff_mod {b : ℕ} (hb : 2 ≤ b) {t L M : ℕ} (ht : t < b ^ L) (hLM : L ≤ M) {d : ℤ}
    (hd : (s b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) < d) (n : ℕ) :
    delta b t n = d ↔ delta b t (n % b ^ M) = d := by
  by_cases hc : n % b ^ M + t < b ^ M
  · rw [delta_mod_of_lt hb hc]
  · obtain ⟨h1, h2⟩ := delta_carry hb ht hLM (not_lt.mp hc)
    constructor <;> intro h <;> omega

/-- 存在满足周期条件的 `L, M`。 -/
lemma exists_period {b : ℕ} (hb : 2 ≤ b) (t : ℕ) (d : ℤ) :
    ∃ L M, t < b ^ L ∧ L ≤ M ∧ (s b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) < d := by
  refine ⟨t, t + ((s b t : ℤ) - d).toNat + 1, Nat.lt_pow_self (by omega), by omega, ?_⟩
  have hb1 : (1 : ℤ) ≤ (b : ℤ) - 1 := by omega
  have : t + ((s b t : ℤ) - d).toNat + 1 - t = ((s b t : ℤ) - d).toNat + 1 := by omega
  rw [this]; push_cast
  have h1 : (s b t : ℤ) - d ≤ ((s b t : ℤ) - d).toNat := Int.self_le_toNat _
  nlinarith

/-! ## 4. `c_t = μ_t(ℕ)` 与 `μ_t(d)` -/

/-- `{n : Δ_t(n) ≥ x}`；论文中 `H_t(x)` 是它的密度。 -/
def geSet (b t : ℕ) (x : ℤ) : Set ℕ := {n | x ≤ delta b t n}

/-- 论文中的 `H_t(x) = μ_t([x, ∞))`。 -/
noncomputable def H (b t : ℕ) (x : ℤ) : ℝ := density (geSet b t x)

/-- 论文中的 `c_t^{(b)} = μ_t^{(b)}(ℕ) = H_t(0)`：使 `s_b(n+t) ≥ s_b(n)` 的 `n` 的密度。 -/
noncomputable def c (b t : ℕ) : ℝ := H b t 0

/-- 论文中的 `μ_t^{(b)}(d)`：`{n : Δ_t(n) = d}` 的密度。 -/
noncomputable def mu (b t : ℕ) (d : ℤ) : ℝ := density {n | delta b t n = d}

lemma hasDensity_ge_count {b : ℕ} (hb : 2 ≤ b) {t L M : ℕ} (ht : t < b ^ L) (hLM : L ≤ M)
    {x : ℤ} (hx : (s b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) < x) :
    HasDensity (geSet b t x) (Nat.count (fun n => x ≤ delta b t n) (b ^ M) / (b ^ M : ℕ)) :=
  hasDensity_of_periodic (fun n => x ≤ delta b t n) (by positivity) (ge_iff_mod hb ht hLM hx)

lemma hasDensity_eq_count {b : ℕ} (hb : 2 ≤ b) {t L M : ℕ} (ht : t < b ^ L) (hLM : L ≤ M)
    {d : ℤ} (hd : (s b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) < d) :
    HasDensity {n | delta b t n = d}
      (Nat.count (fun n => delta b t n = d) (b ^ M) / (b ^ M : ℕ)) :=
  hasDensity_of_periodic (fun n => delta b t n = d) (by positivity) (eq_iff_mod hb ht hLM hd)

/-- 对一切 `b ≥ 2`、`t`、`x`，`H_t(x)` 作为密度存在。 -/
theorem hasDensity_H {b : ℕ} (hb : 2 ≤ b) (t : ℕ) (x : ℤ) : HasDensity (geSet b t x) (H b t x) := by
  obtain ⟨L, M, ht, hLM, hx⟩ := exists_period hb t x
  have h := hasDensity_ge_count hb ht hLM hx
  rwa [H, h.density_eq]

/-- 对一切 `b ≥ 2`、`t`，`c_t` 作为密度存在。 -/
theorem hasDensity_c {b : ℕ} (hb : 2 ≤ b) (t : ℕ) : HasDensity (geSet b t 0) (c b t) :=
  hasDensity_H hb t 0

/-- 对一切 `b ≥ 2`、`t`、`d`，`μ_t(d)` 作为密度存在。 -/
theorem hasDensity_mu {b : ℕ} (hb : 2 ≤ b) (t : ℕ) (d : ℤ) :
    HasDensity {n | delta b t n = d} (mu b t d) := by
  obtain ⟨L, M, ht, hLM, hd⟩ := exists_period hb t d
  have h := hasDensity_eq_count hb ht hLM hd
  rwa [mu, h.density_eq]

/-- `H_t(x)` 用一个周期内的计数表示（内核可计算的形式）。 -/
lemma H_eq_cnt {b : ℕ} (hb : 2 ≤ b) {t L M : ℕ} (ht : t < b ^ L) (hLM : L ≤ M) {x : ℤ}
    (hx : (s b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) < x) :
    H b t x = (cnt (fun n => decide (x + ds b n ≤ ds b (n + t))) (b ^ M) : ℝ) / (b ^ M : ℕ) := by
  rw [H, (hasDensity_ge_count hb ht hLM hx).density_eq, ← cnt_eq_count]
  congr 3
  funext n
  simp only [delta, ds_eq hb]
  congr 1
  apply propext; omega

lemma mu_eq_cnt {b : ℕ} (hb : 2 ≤ b) {t L M : ℕ} (ht : t < b ^ L) (hLM : L ≤ M) {d : ℤ}
    (hd : (s b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) < d) :
    mu b t d = (cnt (fun n => decide ((ds b (n + t) : ℤ) = ds b n + d)) (b ^ M) : ℝ) /
      (b ^ M : ℕ) := by
  rw [mu, (hasDensity_eq_count hb ht hLM hd).density_eq, ← cnt_eq_count]
  congr 3
  funext n
  simp only [delta, ds_eq hb]
  congr 1
  apply propext; omega

/-- `c_t` 用一个周期内的计数表示（内核可计算的形式）。 -/
lemma c_eq_cnt {b : ℕ} (hb : 2 ≤ b) {t L M : ℕ} (ht : t < b ^ L) (hLM : L ≤ M)
    (hM : s b t < (M - L) * (b - 1)) :
    c b t = (cnt (fun n => decide (ds b n ≤ ds b (n + t))) (b ^ M) : ℝ) / (b ^ M : ℕ) := by
  have hx : (s b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) < 0 := by
    have : (((M - L) * (b - 1) : ℕ) : ℤ) = ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ b)]; ring
    omega
  rw [c, H, (hasDensity_ge_count hb ht hLM hx).density_eq, ← cnt_eq_count]
  congr 3
  funext n
  simp only [delta, ds_eq hb]
  congr 1
  apply propext; omega

/-- `H_t(x) ∈ ℤ[1/b]`（论文 Observation 4.2 的证明）。 -/
lemma H_eq_div {b : ℕ} (hb : 2 ≤ b) (t : ℕ) (x : ℤ) : ∃ k M : ℕ, H b t x = k / (b : ℝ) ^ M := by
  obtain ⟨L, M, ht, hLM, hx⟩ := exists_period hb t x
  refine ⟨Nat.count (fun n => x ≤ delta b t n) (b ^ M), M, ?_⟩
  rw [H, (hasDensity_ge_count hb ht hLM hx).density_eq]
  push_cast; rfl

/-! ### 计数的辅助引理 -/

lemma count_const (q : Prop) [Decidable q] (n : ℕ) :
    Nat.count (fun _ => q) n = if q then n else 0 := by
  by_cases h : q <;> simp [h, Nat.count_eq_card_filter_range]

lemma count_block (p : ℕ → Prop) [DecidablePred p] (b k : ℕ) :
    Nat.count p (b * (k + 1)) = Nat.count p (b * k) + Nat.count (fun j => p (b * k + j)) b := by
  rw [mul_add, mul_one, Nat.count_add]

/-- 只依赖 `n / b` 的谓词在 `[0, b k)` 中的计数。 -/
lemma count_div (p : ℕ → Prop) [DecidablePred p] {b : ℕ} (hb : 0 < b) (k : ℕ) :
    Nat.count (fun n => p (n / b)) (b * k) = b * Nat.count p k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [count_block, ih, Nat.count_succ]
    have : Nat.count (fun j => p ((b * k + j) / b)) b = Nat.count (fun _ => p k) b := by
      apply count_congr'
      intro j hj
      rw [show (b * k + j) / b = k by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hj, zero_add]]
    rw [this, count_const]
    split_ifs <;> ring

/-! ### `c_{bt} = c_t` -/

lemma delta_mul {b : ℕ} (hb : 2 ≤ b) (t n : ℕ) : delta b (b * t) n = delta b t (n / b) := by
  have hb0 : 0 < b := by omega
  have hn := Nat.mod_add_div n b
  have e : n + b * t = n % b + b * (n / b + t) := by rw [mul_add]; omega
  unfold delta
  rw [e, s_add_mul hb (Nat.mod_lt _ hb0), s_eq hb n]
  push_cast; ring

/-- 论文中的 `μ_{bt} = μ_t` 在 `H` 上的形式：`H_{bt}(x) = H_t(x)`。 -/
theorem H_mul {b : ℕ} (hb : 2 ≤ b) (t : ℕ) (x : ℤ) : H b (b * t) x = H b t x := by
  have hb0 : 0 < b := by omega
  obtain ⟨L, M, ht, hLM, hx⟩ := exists_period hb t x
  have h1 := hasDensity_ge_count hb ht hLM hx
  set p : ℕ → Prop := fun n => x ≤ delta b t n
  have hp : ∀ n, p n ↔ p (n % b ^ M) := ge_iff_mod hb ht hLM hx
  have hq : ∀ n, p (n / b) ↔ p ((n % (b * b ^ M)) / b) := by
    intro n; rw [Nat.mod_mul_right_div_self]; exact hp _
  have h2 := hasDensity_of_periodic (fun n => p (n / b)) (by positivity) hq
  rw [count_div p hb0] at h2
  have h3 : HasDensity (geSet b (b * t) x) (Nat.count p (b ^ M) / (b ^ M : ℕ)) := by
    have e : ((b * Nat.count p (b ^ M) : ℕ) : ℝ) / ((b * b ^ M : ℕ) : ℝ)
        = (Nat.count p (b ^ M) : ℝ) / (b ^ M : ℕ) := by
      push_cast
      rw [mul_div_mul_left _ _ (by positivity)]
    rw [e] at h2
    refine h2.congr fun n => ?_
    simp [geSet, delta_mul hb, p]
  rw [H, H, h3.density_eq, h1.density_eq]

theorem c_mul {b : ℕ} (hb : 2 ≤ b) (t : ℕ) : c b (b * t) = c b t := H_mul hb t 0

theorem c_pow_mul {b : ℕ} (hb : 2 ≤ b) (k t : ℕ) : c b (b ^ k * t) = c b t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_comm (b ^ k) b, mul_assoc, c_mul hb, ih]

/-! ### 式 (2.6)：`c_m` 对 `1 ≤ m ≤ b − 1` 的值 -/

/-- 加 1 时数字和的变化：末位不是 `b − 1` 时恰好加 1。 -/
lemma s_succ_of_ne {b : ℕ} (hb : 2 ≤ b) {q : ℕ} (hq : q % b ≠ b - 1) : s b (q + 1) = s b q + 1 := by
  have hb0 : 0 < b := by omega
  have h := Nat.mod_add_div q b
  have hl := Nat.mod_lt q hb0
  have e : q + 1 = (q % b + 1) + b * (q / b) := by omega
  rw [e, s_add_mul hb (by omega), s_eq hb q]; ring

/-- 末位是 `b − 1` 时，加 1 至少使数字和减少 `b − 2`。 -/
lemma s_succ_of_eq {b : ℕ} (hb : 2 ≤ b) {q : ℕ} (hq : q % b = b - 1) :
    s b (q + 1) + (b - 1) ≤ s b q + 1 := by
  have hb0 : 0 < b := by omega
  have h := Nat.mod_add_div q b
  have e : q + 1 = 0 + b * (q / b + 1) := by rw [mul_add]; omega
  rw [e, s_add_mul hb hb0, s_eq hb q, hq]
  have := s_succ_le hb (q / b)
  omega

/-- `1 ≤ t ≤ b − 2` 时：`s(n+t) ≥ s(n)` 当且仅当个位加 `t` 不进位。 -/
lemma delta_nonneg_iff_small {b t : ℕ} (hb : 2 ≤ b) (ht : t + 2 ≤ b) (n : ℕ) :
    0 ≤ delta b t n ↔ n % b + t < b := by
  have hb0 : 0 < b := by omega
  have h := Nat.mod_add_div n b
  have hl := Nat.mod_lt n hb0
  unfold delta
  rw [s_eq hb n]
  constructor
  · intro hd
    by_contra hc
    have e : n + t = (n % b + t - b) + b * (n / b + 1) := by rw [mul_add]; omega
    rw [e, s_add_mul hb (by omega)] at hd
    have := s_succ_le hb (n / b)
    omega
  · intro hc
    have e : n + t = (n % b + t) + b * (n / b) := by omega
    rw [e, s_add_mul hb hc]
    push_cast; omega

/-- 式 (2.6) 第一行：`1 ≤ m ≤ b − 2` 时 `c_m = (b − m)/b`。 -/
theorem c_small {b m : ℕ} (hb : 2 ≤ b) (hm : m + 2 ≤ b) : c b m = ((b : ℝ) - m) / b := by
  have hb0 : 0 < b := by omega
  have hper : ∀ n, (n % b + m < b) ↔ ((n % b) % b + m < b) := by intro n; rw [Nat.mod_mod]
  have h := hasDensity_of_periodic (fun n => n % b + m < b) hb0 hper
  have hcount : Nat.count (fun n => n % b + m < b) b = b - m := by
    rw [Nat.count_eq_card_filter_range]
    have : (range b).filter (fun n => n % b + m < b) = range (b - m) := by
      ext n; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h2⟩; rw [Nat.mod_eq_of_lt h1] at h2; omega
      · intro h1; refine ⟨by omega, ?_⟩; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [this, card_range]
  rw [hcount, Nat.cast_sub (by omega)] at h
  have h' : HasDensity (geSet b m 0) (((b : ℝ) - m) / b) :=
    h.congr fun n => by simp [geSet, delta_nonneg_iff_small hb hm]
  exact h'.density_eq

/-- `t = b − 1` 时：`s(n + b − 1) ≥ s(n)` 当且仅当个位是 0，或十位（第二位）不是 `b − 1`。 -/
lemma delta_nonneg_iff_pred {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 ≤ delta b (b - 1) n ↔ (n % b = 0 ∨ (n / b) % b ≠ b - 1) := by
  have hb0 : 0 < b := by omega
  have h := Nat.mod_add_div n b
  have hl := Nat.mod_lt n hb0
  unfold delta
  rw [s_eq hb n]
  by_cases hd : n % b = 0
  · have e : n + (b - 1) = (b - 1) + b * (n / b) := by omega
    rw [e, s_add_mul hb (by omega)]
    simp only [hd, true_or, iff_true]
    push_cast; omega
  · have e : n + (b - 1) = (n % b - 1) + b * (n / b + 1) := by rw [mul_add]; omega
    rw [e, s_add_mul hb (by omega)]
    simp only [hd, false_or]
    by_cases hq : (n / b) % b = b - 1
    · have := s_succ_of_eq hb hq
      simp only [hq, ne_eq, not_true_eq_false, iff_false, not_le]
      push_cast; omega
    · have := s_succ_of_ne hb hq
      simp only [ne_eq, hq, not_false_eq_true, iff_true]
      push_cast; omega

/-- 式 (2.6) 第二行：`c_{b−1} = 1 − (b − 1)/b²`。 -/
theorem c_pred {b : ℕ} (hb : 2 ≤ b) : c b (b - 1) = 1 - ((b : ℝ) - 1) / (b : ℝ) ^ 2 := by
  have hb0 : 0 < b := by omega
  set p : ℕ → Prop := fun n => n % b = 0 ∨ (n / b) % b ≠ b - 1
  have hper : ∀ n, p n ↔ p (n % (b * b)) := by
    intro n; simp only [p, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have h := hasDensity_of_periodic p (by positivity) hper
  have hblock : ∀ k, k < b → Nat.count (fun j => p (b * k + j)) b =
      if k = b - 1 then 1 else b := by
    intro k hk
    have : ∀ j < b, p (b * k + j) ↔ (j = 0 ∨ k ≠ b - 1) := by
      intro j hj
      have e1 : (b * k + j) % b = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      have e2 : (b * k + j) / b = k := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hj, zero_add]
      simp only [p, e1, e2, Nat.mod_eq_of_lt hk]
    rw [count_congr' this]
    split_ifs with hk'
    · simp only [hk', ne_eq, not_true_eq_false, or_false]
      rw [Nat.count_eq_card_filter_range]
      have : (range b).filter (fun j => j = 0) = {0} := by
        ext j; simp only [mem_filter, mem_range, mem_singleton]; constructor
        · exact fun h => h.2
        · intro h; exact ⟨by omega, h⟩
      rw [this, card_singleton]
    · simp only [ne_eq, hk', not_false_eq_true, or_true]
      rw [count_const]; simp
  have hpre : ∀ k, k ≤ b - 1 → Nat.count p (b * k) = b * k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [count_block, ih (by omega), hblock k (by omega)]
      split_ifs with hh
      · omega
      · ring
  have hcount : Nat.count p (b * b) = b * (b - 1) + 1 := by
    have e : b = (b - 1) + 1 := by omega
    conv_lhs => rw [show b * b = b * ((b - 1) + 1) by rw [← e]]
    rw [count_block, hpre _ le_rfl, hblock _ (by omega)]
    simp
  rw [hcount] at h
  have h' : HasDensity (geSet b (b - 1) 0) (1 - ((b : ℝ) - 1) / (b : ℝ) ^ 2) := by
    have e : ((b * (b - 1) + 1 : ℕ) : ℝ) / ((b * b : ℕ) : ℝ) = 1 - ((b : ℝ) - 1) / (b : ℝ) ^ 2 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ b)]
      field_simp; ring
    rw [e] at h
    exact h.congr fun n => by simp [geSet, p, delta_nonneg_iff_pred hb]
  exact h'.density_eq

/-! ## 5. 密度的单调性与补集 -/

lemma countBelow_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) : countBelow A N ≤ countBelow B N := by
  classical
  unfold countBelow
  apply card_le_card
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

lemma HasDensity.mono {A B : Set ℕ} {a b : ℝ} (hAB : A ⊆ B) (hA : HasDensity A a)
    (hB : HasDensity B b) : a ≤ b :=
  le_of_tendsto_of_tendsto' hA hB fun N =>
    div_le_div_of_nonneg_right (by exact_mod_cast countBelow_mono hAB N) (Nat.cast_nonneg _)

lemma countBelow_compl (A : Set ℕ) (N : ℕ) : countBelow Aᶜ N + countBelow A N = N := by
  classical
  unfold countBelow
  have h := card_filter_add_card_filter_not (s := range N) (fun x => x ∈ A)
  rw [card_range] at h
  rw [add_comm]
  convert h using 3
  ext; simp

lemma HasDensity.compl {A : Set ℕ} {a : ℝ} (hA : HasDensity A a) : HasDensity Aᶜ (1 - a) := by
  unfold HasDensity at *
  have h : Tendsto (fun N : ℕ => 1 - (countBelow A N : ℝ) / N) atTop (𝓝 (1 - a)) :=
    tendsto_const_nhds.sub hA
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have e := countBelow_compl A N
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [eq_div_iff hN', sub_mul, div_mul_cancel₀ _ hN', one_mul]
  have : (countBelow Aᶜ N : ℝ) + countBelow A N = N := by exact_mod_cast e
  linarith

lemma H_mono {b : ℕ} (hb : 2 ≤ b) (t : ℕ) {x y : ℤ} (hxy : x ≤ y) : H b t y ≤ H b t x :=
  HasDensity.mono (show geSet b t y ⊆ geSet b t x from fun _ hn => le_trans hxy hn)
    (hasDensity_H hb t y) (hasDensity_H hb t x)

/-! ## 6. 具体数值（内核计算，不用 `native_decide`） -/

lemma c_three {t : ℕ} (ht : t ≤ 23) :
    c 3 t = (cnt (fun n => decide (ds 3 n ≤ ds 3 (n + t))) (3 ^ 6) : ℝ) / (3 ^ 6 : ℕ) := by
  have hs : ∀ t < 24, ds 3 t < 6 := by decide
  apply c_eq_cnt (L := 3) (by norm_num) (by norm_num; omega : t < 3 ^ 3) (by norm_num)
  rw [← ds_eq (by norm_num)]
  have := hs t (by omega)
  norm_num; omega

lemma c_four {t : ℕ} (ht : t ≤ 11) :
    c 4 t = (cnt (fun n => decide (ds 4 n ≤ ds 4 (n + t))) (4 ^ 4) : ℝ) / (4 ^ 4 : ℕ) := by
  have hs : ∀ t < 12, ds 4 t < 6 := by decide
  apply c_eq_cnt (L := 2) (by norm_num) (by norm_num; omega : t < 4 ^ 2) (by norm_num)
  rw [← ds_eq (by norm_num)]
  have := hs t (by omega)
  norm_num; omega

/-- 一个周期（`3^6 = 729`）内的计数：`t = 1, …, 22` 时都超过一半。 -/
lemma cnt_three_gt : ∀ t < 23, 1 ≤ t →
    3 ^ 6 < 2 * cnt (fun n => decide (ds 3 n ≤ ds 3 (n + t))) (3 ^ 6) := by
  decide +kernel

lemma cnt_three_23 : cnt (fun n => decide (ds 3 n ≤ ds 3 (n + 23))) (3 ^ 6) = 330 := by
  decide +kernel

/-- 一个周期（`4^4 = 256`）内的计数：`t = 1, …, 10` 时都至少一半。 -/
lemma cnt_four_ge : ∀ t < 11, 1 ≤ t →
    4 ^ 4 ≤ 2 * cnt (fun n => decide (ds 4 n ≤ ds 4 (n + t))) (4 ^ 4) := by
  decide +kernel

lemma cnt_four_1 : cnt (fun n => decide (ds 4 n ≤ ds 4 (n + 1))) (4 ^ 4) = 192 := by
  decide +kernel

lemma cnt_four_2 : cnt (fun n => decide (ds 4 n ≤ ds 4 (n + 2))) (4 ^ 4) = 128 := by
  decide +kernel

lemma cnt_four_11 : cnt (fun n => decide (ds 4 n ≤ ds 4 (n + 11))) (4 ^ 4) = 104 := by
  decide +kernel

/-- 式 (3.2)：`c_23^{(3)} = 110/243`。 -/
theorem c_three_23 : c 3 23 = 110 / 243 := by
  rw [c_three le_rfl, cnt_three_23]; norm_num

/-- 式 (3.1)：`c_11^{(4)} = 13/32`。 -/
theorem c_four_11 : c 4 11 = 13 / 32 := by
  rw [c_four (by norm_num), cnt_four_11]; norm_num

theorem c_four_2 : c 4 2 = 1 / 2 := by
  rw [c_four (by norm_num), cnt_four_2]; norm_num

theorem c_three_gt {t : ℕ} (h1 : 1 ≤ t) (h2 : t < 23) : 1 / 2 < c 3 t := by
  rw [c_three (by omega)]
  have := cnt_three_gt t h2 h1
  rw [lt_div_iff₀ (by positivity)]
  have h' : ((3 ^ 6 : ℕ) : ℝ) <
      2 * (cnt (fun n => decide (ds 3 n ≤ ds 3 (n + t))) (3 ^ 6) : ℕ) := by
    exact_mod_cast this
  norm_num at h' ⊢; linarith

theorem c_four_ge {t : ℕ} (h1 : 1 ≤ t) (h2 : t < 11) : 1 / 2 ≤ c 4 t := by
  rw [c_four (by omega)]
  have := cnt_four_ge t h2 h1
  rw [le_div_iff₀ (by positivity)]
  have h' : ((4 ^ 4 : ℕ) : ℝ) ≤
      2 * (cnt (fun n => decide (ds 4 n ≤ ds 4 (n + t))) (4 ^ 4) : ℕ) := by
    exact_mod_cast this
  norm_num at this h' ⊢; linarith

/-! ## 7. 主要结果 -/

/-- `c_1^{(b)} = (b − 1)/b`（式 (2.6) 的 `m = 1`；对 `b ≥ 3`）。 -/
theorem c_one {b : ℕ} (hb : 3 ≤ b) : c b 1 = ((b : ℝ) - 1) / b := by
  have := c_small (m := 1) (by omega) (by omega : 1 + 2 ≤ b)
  simpa using this

lemma c_one_gt {b : ℕ} (hb : 3 ≤ b) : 1 / 2 < c b 1 := by
  rw [c_one hb]
  have : (3 : ℝ) ≤ b := by exact_mod_cast hb
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- 对每个 `b ≥ 3`，存在 `t ≥ 1` 使 `c_t < 1/2`。 -/
lemma exists_c_lt {b : ℕ} (hb : 3 ≤ b) : ∃ t, 1 ≤ t ∧ c b t < 1 / 2 := by
  rcases (by omega : b = 3 ∨ b = 4 ∨ 5 ≤ b) with rfl | rfl | h5
  · exact ⟨23, by norm_num, by rw [c_three_23]; norm_num⟩
  · exact ⟨11, by norm_num, by rw [c_four_11]; norm_num⟩
  · refine ⟨b - 2, by omega, ?_⟩
    rw [c_small (by omega) (by omega), Nat.cast_sub (by omega)]
    have : (5 : ℝ) ≤ b := by exact_mod_cast h5
    rw [div_lt_iff₀ (by linarith)]; push_cast; linarith

lemma infinite_of_c {b : ℕ} (hb : 2 ≤ b) {t0 : ℕ} (ht0 : 1 ≤ t0) (P : ℝ → Prop)
    (h : P (c b t0)) : {t | 1 ≤ t ∧ P (c b t)}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => b ^ k * t0)
  · intro k l hkl
    exact Nat.pow_right_injective hb (Nat.eq_of_mul_eq_mul_right ht0 hkl)
  · intro k
    refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    simpa [c_pow_mul hb] using h

/-- **Theorem 1.1**：对每个 `b ≥ 3`，`c_t^{(b)} = μ_t^{(b)}(ℕ)` 中有无穷多项严格小于 `1/2`，
也有无穷多项严格大于 `1/2`。 -/
theorem theorem_1_1 {b : ℕ} (hb : 3 ≤ b) :
    {t | 1 ≤ t ∧ c b t < 1 / 2}.Infinite ∧ {t | 1 ≤ t ∧ 1 / 2 < c b t}.Infinite := by
  obtain ⟨t0, ht0, hc⟩ := exists_c_lt hb
  exact ⟨infinite_of_c (by omega) ht0 (· < 1 / 2) hc,
    infinite_of_c (by omega) le_rfl (1 / 2 < ·) (c_one_gt hb)⟩

/-- 式 (1.2)：Cusick 猜想（`b = 2` 时对一切 `t ≥ 1` 有 `c_t^{(2)} > 1/2`）。
已由 Spiegelhofer–Wallner 等证明，但本文件**没有**形式化它，只作为显式假设使用。 -/
def CusickConjecture : Prop := ∀ t, 1 ≤ t → 1 / 2 < c 2 t

/-- 式 (1.3) 的第二部分：`μ_t^{(2)}(−ℕ) ≥ 1/2`（论文引用 [2]、[14]）。
本文件**没有**形式化它，只作为显式假设使用。 -/
def CusickLower : Prop := ∀ t, 1 ≤ t → 1 / 2 ≤ density {n | delta 2 t n ≤ 0}

/-- **Theorem 4.1**，`b = 3`：`T_≤(3) = T_<(3) = 23`。 -/
theorem theorem_4_1_three :
    IsLeast {t | 1 ≤ t ∧ c 3 t ≤ 1 / 2} 23 ∧ IsLeast {t | 1 ≤ t ∧ c 3 t < 1 / 2} 23 := by
  refine ⟨⟨⟨by norm_num, by rw [c_three_23]; norm_num⟩, ?_⟩,
    ⟨⟨by norm_num, by rw [c_three_23]; norm_num⟩, ?_⟩⟩
  · rintro t ⟨h1, h2⟩; by_contra h; have := c_three_gt h1 (by omega); linarith
  · rintro t ⟨h1, h2⟩; by_contra h; have := c_three_gt h1 (by omega); linarith

/-- **Theorem 4.1**，`b = 4`：`T_≤(4) = 2`，`T_<(4) = 11`。 -/
theorem theorem_4_1_four :
    IsLeast {t | 1 ≤ t ∧ c 4 t ≤ 1 / 2} 2 ∧ IsLeast {t | 1 ≤ t ∧ c 4 t < 1 / 2} 11 := by
  refine ⟨⟨⟨by norm_num, by rw [c_four_2]⟩, ?_⟩,
    ⟨⟨by norm_num, by rw [c_four_11]; norm_num⟩, ?_⟩⟩
  · rintro t ⟨h1, h2⟩
    by_contra h
    have ht : t = 1 := by omega
    subst ht
    have := c_one_gt (b := 4) (by norm_num); linarith
  · rintro t ⟨h1, h2⟩; by_contra h; have := c_four_ge h1 (by omega); linarith

/-- **Theorem 4.1**，`b ≥ 5`：`T_≤(b) = ⌈b/2⌉`，`T_<(b) = ⌊b/2⌋ + 1`
（自然数除法下 `⌈b/2⌉ = (b + 1)/2`）。 -/
theorem theorem_4_1_ge_five {b : ℕ} (hb : 5 ≤ b) :
    IsLeast {t | 1 ≤ t ∧ c b t ≤ 1 / 2} ((b + 1) / 2) ∧
      IsLeast {t | 1 ≤ t ∧ c b t < 1 / 2} (b / 2 + 1) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have key : ∀ t, 1 ≤ t → t + 2 ≤ b → c b t = ((b : ℝ) - t) / b :=
    fun t _ ht => c_small (by omega) ht
  -- `c_t ≤ 1/2 ⇔ b ≤ 2t`，`c_t < 1/2 ⇔ b < 2t`（对 `t ≤ b − 2`）
  have hle : ∀ t, t + 2 ≤ b → (((b : ℝ) - t) / b ≤ 1 / 2 ↔ b ≤ 2 * t) := by
    intro t _
    rw [div_le_iff₀ hb']
    constructor
    · intro h; have : (b : ℝ) ≤ 2 * t := by linarith
      exact_mod_cast this
    · intro h; have : (b : ℝ) ≤ 2 * t := by exact_mod_cast h
      linarith
  have hlt : ∀ t, t + 2 ≤ b → (((b : ℝ) - t) / b < 1 / 2 ↔ b < 2 * t) := by
    intro t _
    rw [div_lt_iff₀ hb']
    constructor
    · intro h; have : (b : ℝ) < 2 * t := by linarith
      exact_mod_cast this
    · intro h; have : (b : ℝ) < 2 * t := by exact_mod_cast h
      linarith
  refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ⟨⟨by omega, ?_⟩, ?_⟩⟩
  · rw [key _ (by omega) (by omega), hle _ (by omega)]; omega
  · rintro t ⟨h1, h2⟩
    by_contra h
    rw [key _ h1 (by omega), hle _ (by omega)] at h2; omega
  · rw [key _ (by omega) (by omega), hlt _ (by omega)]; omega
  · rintro t ⟨h1, h2⟩
    by_contra h
    rw [key _ h1 (by omega), hlt _ (by omega)] at h2; omega

/-- **Theorem 4.1**，`b = 2`（在 Cusick 猜想的假设下）：没有 `t ≥ 1` 使 `c_t ≤ 1/2`，
即 `T_≤(2) = T_<(2) = ∞`。 -/
theorem theorem_4_1_two (h : CusickConjecture) : {t | 1 ≤ t ∧ c 2 t ≤ 1 / 2} = ∅ := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  exact h t

/-- **Observation 4.2**，`b ≥ 3`（无条件）：存在 `t ≥ 1` 使 `c_t = 1/2`，当且仅当 `b` 是偶数
（此时 `b ≥ 4`）。 -/
theorem observation_4_2 {b : ℕ} (hb : 3 ≤ b) :
    (∃ t, 1 ≤ t ∧ c b t = 1 / 2) ↔ (Even b ∧ 4 ≤ b) := by
  constructor
  · rintro ⟨t, _, ht⟩
    obtain ⟨k, M, hk⟩ := H_eq_div (b := b) (by omega) t 0
    rw [c] at ht
    rw [hk] at ht
    have hpos : (0 : ℝ) < (b : ℝ) ^ M := by positivity
    have e : (2 * k : ℝ) = (b : ℝ) ^ M := by
      rw [div_eq_iff hpos.ne'] at ht; linarith
    have e' : 2 * k = b ^ M := by exact_mod_cast e
    have heven : Even (b ^ M) := ⟨k, by omega⟩
    have hb2 : Even b := (Nat.even_pow.mp heven).1
    exact ⟨hb2, by obtain ⟨r, hr⟩ := hb2; omega⟩
  · rintro ⟨⟨r, hr⟩, h4⟩
    refine ⟨r, by omega, ?_⟩
    rw [c_small (by omega) (by omega)]
    have : (b : ℝ) = r + r := by exact_mod_cast hr
    rw [this]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    field_simp; ring

/-- **Observation 4.2**，`b = 2`（在 Cusick 猜想的假设下）：没有 `t ≥ 1` 使 `c_t = 1/2`。 -/
theorem observation_4_2_two (h : CusickConjecture) : ¬ ∃ t, 1 ≤ t ∧ c 2 t = 1 / 2 := by
  rintro ⟨t, ht, he⟩
  have := h t ht; linarith

/-- 论文中的中位数：`m` 是 `μ_t` 的中位数，当且仅当 `μ_t((−∞, m]) ≥ 1/2` 且
`μ_t([m, ∞)) ≥ 1/2`（`μ_t` 的值用相应集合的密度表示）。 -/
def IsMedian (b t : ℕ) (m : ℝ) : Prop :=
  1 / 2 ≤ density {n | (delta b t n : ℝ) ≤ m} ∧ 1 / 2 ≤ density {n | m ≤ (delta b t n : ℝ)}

/-- `b ≥ 3` 时（无条件）：所有 `μ_t^{(b)}`（`t ≥ 1`）没有公共中位数。 -/
theorem no_common_median {b : ℕ} (hb : 3 ≤ b) : ¬ ∃ m : ℝ, ∀ t, 1 ≤ t → IsMedian b t m := by
  rintro ⟨m, hm⟩
  have hb2 : 2 ≤ b := by omega
  rcases le_or_gt 0 m with h0 | h0
  · obtain ⟨t0, ht0, hc⟩ := exists_c_lt hb
    have h2 := (hm t0 ht0).2
    have e : {n | m ≤ (delta b t0 n : ℝ)} = geSet b t0 ⌈m⌉ := by
      ext n; simp [geSet, Int.ceil_le]
    rw [e] at h2
    have hmono : H b t0 ⌈m⌉ ≤ c b t0 := H_mono hb2 t0 (Int.ceil_nonneg h0)
    change 1 / 2 ≤ H b t0 ⌈m⌉ at h2
    linarith
  · have h1 := (hm 1 le_rfl).1
    have e : {n | (delta b 1 n : ℝ) ≤ m} = (geSet b 1 (⌊m⌋ + 1))ᶜ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, geSet, not_le]
      rw [← Int.le_floor]; omega
    rw [e] at h1
    have hA := (hasDensity_H hb2 1 (⌊m⌋ + 1)).compl
    have hB := (hasDensity_c hb2 1).compl
    have hsub : (geSet b 1 (⌊m⌋ + 1))ᶜ ⊆ (geSet b 1 0)ᶜ := by
      intro n hn
      simp only [geSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn ⊢
      have : ⌊m⌋ < 0 := Int.floor_lt.mpr (by simpa using h0)
      omega
    have hle := hA.mono hsub hB
    rw [hA.density_eq] at h1
    rw [c_one hb] at hle
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    have : 1 - ((b : ℝ) - 1) / b = 1 / b := by field_simp; ring
    have : (1 : ℝ) / b < 1 / 2 := by rw [div_lt_div_iff₀] <;> linarith
    linarith

/-- 论文 Theorem 1.1 之后的等价：（在 `b = 2` 的已知结果 (1.2)、(1.3) 作为假设的前提下）
对 `b ≥ 2`，所有 `μ_t^{(b)}`（`t ≥ 1`）有公共中位数当且仅当 `b = 2`。
`b ≥ 3` 一侧（`no_common_median`）不依赖假设。 -/
theorem common_median_iff {b : ℕ} (hb : 2 ≤ b) (h12 : CusickConjecture) (h13 : CusickLower) :
    (∃ m : ℝ, ∀ t, 1 ≤ t → IsMedian b t m) ↔ b = 2 := by
  constructor
  · intro h
    by_contra hne
    exact no_common_median (by omega) h
  · rintro rfl
    refine ⟨0, fun t ht => ⟨?_, ?_⟩⟩
    · have e : {n | (delta 2 t n : ℝ) ≤ 0} = {n | delta 2 t n ≤ 0} := by
        ext n; simp
      rw [e]; exact h13 t ht
    · have e : {n | (0 : ℝ) ≤ (delta 2 t n : ℝ)} = geSet 2 t 0 := by
        ext n; simp [geSet]
      rw [e]
      exact (h12 t ht).le

/-! ## 8. 按余数分解的密度（用于测度的递推） -/

lemma HasDensity.empty : HasDensity (∅ : Set ℕ) 0 := by
  unfold HasDensity
  have : ∀ N, countBelow (∅ : Set ℕ) N = 0 := by
    intro N
    classical
    simp [countBelow]
  simp only [this, Nat.cast_zero, zero_div]
  exact tendsto_const_nhds

lemma HasDensity.univ : HasDensity (Set.univ : Set ℕ) 1 := by
  unfold HasDensity
  have : ∀ N, countBelow (Set.univ : Set ℕ) N = N := by
    intro N
    classical
    simp [countBelow]
  simp only [this]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [div_self (by exact_mod_cast hN.ne')]

lemma countBelow_union {A B : Set ℕ} (h : Disjoint A B) (N : ℕ) :
    countBelow (A ∪ B) N = countBelow A N + countBelow B N := by
  classical
  unfold countBelow
  rw [← card_union_of_disjoint]
  · congr 1; ext n; simp [and_or_left]
  · rw [disjoint_filter]
    intro n _ hA hB
    exact Set.disjoint_left.mp h hA hB

lemma HasDensity.union {A B : Set ℕ} {a b : ℝ} (hA : HasDensity A a) (hB : HasDensity B b)
    (h : Disjoint A B) : HasDensity (A ∪ B) (a + b) := by
  unfold HasDensity at *
  simp_rw [countBelow_union h, Nat.cast_add, add_div]
  exact hA.add hB

/-- `{n : n ≡ v (mod P), ⌊n/P⌋ ∈ U}` 的密度是 `U` 的密度除以 `P`。 -/
lemma hasDensity_residue_one {P v : ℕ} (hP : 0 < P) (hv : v < P) {U : Set ℕ} {δ : ℝ}
    (hU : HasDensity U δ) : HasDensity {n | n % P = v ∧ n / P ∈ U} (δ / P) := by
  set c := P - 1 - v
  set g : ℕ → ℕ := fun N => (N + c) / P with hg_def
  have hlt : ∀ m N, m < g N ↔ P * m + v < N := by
    intro m N
    rw [hg_def]; dsimp only
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hP]
    have hc : c + v + 1 = P := by omega
    constructor <;> intro h <;> nlinarith [hc]
  have hcount : ∀ N, countBelow {n | n % P = v ∧ n / P ∈ U} N = countBelow U (g N) := by
    intro N
    classical
    unfold countBelow
    apply card_nbij' (fun n => n / P) (fun m => P * m + v)
    · intro n hn
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn ⊢
      obtain ⟨hn, hmod, hU'⟩ := hn
      have e : P * (n / P) + v = n := by rw [← hmod]; exact Nat.div_add_mod n P
      exact ⟨(hlt _ _).2 (by omega), hU'⟩
    · intro m hm
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hm ⊢
      obtain ⟨hm, hmU⟩ := hm
      have e1 : (P * m + v) % P = v := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      have e2 : (P * m + v) / P = m := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hv, zero_add]
      exact ⟨(hlt _ _).1 hm, e1, by rw [e2]; exact hmU⟩
    · intro n hn
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
      obtain ⟨_, hmod, _⟩ := hn
      simp only
      rw [← hmod]; exact Nat.div_add_mod n P
    · intro m _
      simp only
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hv, zero_add]
  have hg : Tendsto g atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro k
    refine ⟨k * P, fun N hN => ?_⟩
    rw [hg_def]; dsimp only
    rw [Nat.le_div_iff_mul_le hP]; omega
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hratio : Tendsto (fun N : ℕ => (g N : ℝ) / N) atTop (𝓝 (1 / P)) := by
    have hbd : ∀ N : ℕ, 0 < N → |(g N : ℝ) / N - 1 / P| ≤ ((P + c : ℕ) : ℝ) / P / N := by
      intro N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : P * g N ≤ N + c := by
        rw [hg_def]; dsimp only; exact Nat.mul_div_le (N + c) P
      have h2 : N + c < P * (g N + 1) := by
        rw [hg_def]; dsimp only
        have := Nat.lt_mul_div_succ (N + c) hP; linarith
      have h1' : (P : ℝ) * g N ≤ N + c := by exact_mod_cast h1
      have h2' : (N : ℝ) + c < P * (g N + 1) := by exact_mod_cast h2
      have key : (g N : ℝ) / N - 1 / P = ((P : ℝ) * g N - N) / (P * N) := by field_simp
      rw [key, abs_div, abs_of_pos (mul_pos hP' hN'), div_div]
      apply div_le_div_of_nonneg_right _ (mul_pos hP' hN').le
      push_cast
      rw [abs_le]
      constructor <;> nlinarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact hbd N hN
    · exact tendsto_const_div_atTop_nhds_zero_nat _
  unfold HasDensity at *
  have hmain := (hU.comp hg).mul hratio
  rw [mul_one_div] at hmain
  refine hmain.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with N hgN hN
  simp only [Function.comp_apply, hcount]
  have : (g N : ℝ) ≠ 0 := by exact_mod_cast hgN.ne'
  field_simp

/-- 按 `n mod P` 分解：若对每个 `v < P`，`{m | ψ v m}` 的密度为 `a v`，
则 `{n | ψ (n mod P) ⌊n/P⌋}` 的密度为 `(Σ_{v<P} a v)/P`。 -/
theorem hasDensity_residue {P : ℕ} (hP : 0 < P) (ψ : ℕ → ℕ → Prop) (a : ℕ → ℝ)
    (h : ∀ v < P, HasDensity {m | ψ v m} (a v)) :
    HasDensity {n | ψ (n % P) (n / P)} ((∑ v ∈ range P, a v) / P) := by
  have key : ∀ k ≤ P, HasDensity {n | n % P < k ∧ ψ (n % P) (n / P)}
      ((∑ v ∈ range k, a v) / P) := by
    intro k hk
    induction k with
    | zero =>
      simp only [not_lt_zero, false_and, Set.ofPred_false, range_zero, sum_empty, zero_div]
      exact HasDensity.empty
    | succ k ih =>
      have hk' : k < P := by omega
      have hT := hasDensity_residue_one hP hk' (h k hk')
      have hU := (ih (by omega)).union hT (by
        rw [Set.disjoint_left]
        rintro n ⟨h1, _⟩ ⟨h2, _⟩; omega)
      rw [sum_range_succ, add_div]
      refine hU.congr fun n => ?_
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, by rw [h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        rcases (by omega : n % P < k ∨ n % P = k) with h3 | h3
        · exact Or.inl ⟨h3, h2⟩
        · exact Or.inr ⟨h3, by rw [← h3]; exact h2⟩
  refine (key P le_rfl).congr fun n => ?_
  simp [Nat.mod_lt n hP]

/-! ## 9. 递推 (2.2)、(2.3) 与 `μ_1`（式 (2.1)） -/

/-- `Δ_{tb+r₀}(r + bq)` 用 `Δ_t(q)` 或 `Δ_{t+1}(q)` 表示（递推 (2.2) 的组合内容）。 -/
lemma delta_tb {b : ℕ} (hb : 2 ≤ b) (t : ℕ) {r0 r : ℕ} (hr0 : r0 < b) (hr : r < b) (q : ℕ) :
    delta b (t * b + r0) (r + b * q) =
      if r + r0 < b then (r0 : ℤ) + delta b t q else (r0 : ℤ) - b + delta b (t + 1) q := by
  unfold delta
  rw [s_add_mul hb hr]
  split_ifs with h
  · rw [show r + b * q + (t * b + r0) = (r + r0) + b * (q + t) by ring, s_add_mul hb h]
    push_cast; ring
  · rw [show r + b * q + (t * b + r0) = (r + r0 - b) + b * (q + (t + 1)) by
        rw [mul_add, mul_add]; nlinarith [Nat.sub_add_cancel (not_lt.mp h)],
      s_add_mul hb (by omega)]
    push_cast [Nat.cast_sub (show b ≤ r + r0 by omega)]; ring

/-- 递推的一般形式：对任意关于 `Δ` 值的性质 `Q`。 -/
lemma hasDensity_tb {b : ℕ} (hb : 2 ≤ b) (t : ℕ) {r0 : ℕ} (hr0 : r0 < b) (Q : ℤ → Prop)
    {A B : ℝ} (hA : HasDensity {q | Q ((r0 : ℤ) + delta b t q)} A)
    (hB : HasDensity {q | Q ((r0 : ℤ) - b + delta b (t + 1) q)} B) :
    HasDensity {n | Q (delta b (t * b + r0) n)} ((b - r0) / b * A + r0 / b * B) := by
  have hb0 : 0 < b := by omega
  have h := hasDensity_residue hb0
    (fun r q => if r + r0 < b then Q ((r0 : ℤ) + delta b t q)
      else Q ((r0 : ℤ) - b + delta b (t + 1) q))
    (fun r => if r + r0 < b then A else B) (by
      intro v _
      split_ifs
      · exact hA
      · exact hB)
  have hsum : (∑ v ∈ range b, if v + r0 < b then A else B) = (b - r0) * A + r0 * B := by
    rw [sum_ite]
    simp only [sum_const, nsmul_eq_mul]
    have h1 : (range b).filter (fun v => v + r0 < b) = range (b - r0) := by
      ext v; simp only [mem_filter, mem_range]; omega
    have h2 : (range b).filter (fun v => ¬ v + r0 < b) = Ico (b - r0) b := by
      ext v; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [h1, h2, card_range, Nat.card_Ico, show b - (b - r0) = r0 by omega, Nat.cast_sub hr0.le]
  rw [hsum] at h
  have e : ((b : ℝ) - r0) * A + r0 * B = ((b : ℝ) - r0) * A + r0 * B := rfl
  have h' : ((↑b - ↑r0) * A + ↑r0 * B) / (b : ℝ) = (b - r0) / b * A + r0 / b * B := by ring
  rw [h'] at h
  refine h.congr fun n => ?_
  simp only [Set.mem_ofPred_eq]
  have hn := Nat.mod_add_div n b
  conv_rhs => rw [← hn, delta_tb hb t hr0 (Nat.mod_lt n hb0)]
  split_ifs <;> rfl

/-- **式 (2.2)**：`μ_{tb+r₀}(d) = (b−r₀)/b · μ_t(d − r₀) + r₀/b · μ_{t+1}(d + b − r₀)`
（论文引用 [1]、[4] 的已知递推；这里给出证明）。 -/
theorem mu_recursion {b : ℕ} (hb : 2 ≤ b) (t : ℕ) {r0 : ℕ} (hr0 : r0 < b) (d : ℤ) :
    mu b (t * b + r0) d = (b - r0) / b * mu b t (d - r0) + r0 / b * mu b (t + 1) (d + b - r0) := by
  have h := hasDensity_tb hb t hr0 (· = d)
    ((hasDensity_mu hb t (d - r0)).congr fun q => by simp only [Set.mem_ofPred_eq]; omega)
    ((hasDensity_mu hb (t + 1) (d + b - r0)).congr fun q => by simp only [Set.mem_ofPred_eq]; omega)
  exact h.density_eq

/-- **式 (2.3)**：`H_{tb+r₀}(x) = (b−r₀)/b · H_t(x − r₀) + r₀/b · H_{t+1}(x + b − r₀)`。 -/
theorem H_recursion {b : ℕ} (hb : 2 ≤ b) (t : ℕ) {r0 : ℕ} (hr0 : r0 < b) (x : ℤ) :
    H b (t * b + r0) x = (b - r0) / b * H b t (x - r0) + r0 / b * H b (t + 1) (x + b - r0) := by
  have h := hasDensity_tb hb t hr0 (x ≤ ·)
    ((hasDensity_H hb t (x - r0)).congr fun q => by simp only [geSet, Set.mem_ofPred_eq]; omega)
    ((hasDensity_H hb (t + 1) (x + b - r0)).congr fun q => by
      simp only [geSet, Set.mem_ofPred_eq]; omega)
  exact h.density_eq

/-- `μ_0 = δ_0`。 -/
lemma mu_zero_t {b : ℕ} (d : ℤ) : mu b 0 d = if d = 0 then 1 else 0 := by
  have : ∀ n, delta b 0 n = 0 := fun n => by simp [delta]
  split_ifs with h
  · subst h
    exact (HasDensity.univ.congr fun n => by simp [this]).density_eq
  · exact (HasDensity.empty.congr fun n => by simp [this, Ne.symm h]).density_eq

/-- **式 (2.1)**：`μ_1 = Σ_{j≥0} (b−1)/b^{j+1} · δ_{1−(b−1)j}`，即
`μ_1(1 − (b−1)j) = (b−1)/b^{j+1}`。 -/
theorem mu_one_eq {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    mu b 1 (1 - ((b : ℤ) - 1) * j) = ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hrec : ∀ d : ℤ, mu b 1 d =
      (b - 1) / b * (if d - 1 = 0 then 1 else 0) + 1 / b * mu b 1 (d + b - 1) := by
    intro d
    have := mu_recursion hb 0 (r0 := 1) (by omega) d
    simp only [zero_mul, zero_add, Nat.cast_one, mu_zero_t] at this
    exact this
  induction j with
  | zero =>
    rw [hrec]
    have hzero : mu b 1 (1 - ((b : ℤ) - 1) * ((0 : ℕ) : ℤ) + b - 1) = 0 := by
      apply (HasDensity.empty.congr _).density_eq
      intro n
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
      have := delta_le hb 1 n
      rw [s_one hb] at this
      push_cast; omega
    rw [hzero]; simp
  | succ j ih =>
    rw [hrec]
    have e : 1 - ((b : ℤ) - 1) * ((j + 1 : ℕ) : ℤ) + b - 1 = 1 - ((b : ℤ) - 1) * (j : ℤ) := by
      push_cast; ring
    rw [e, ih]
    split_ifs with hh
    · exfalso; push_cast at hh; nlinarith
    · field_simp
      ring

/-- `Δ_1(n)` 总是 `1 − (b−1)j` 的形式。 -/
lemma delta_one_form {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∃ j : ℕ, delta b 1 n = 1 - ((b : ℤ) - 1) * j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hb0 : 0 < b := by omega
    have hn := Nat.mod_add_div n b
    have h := delta_tb hb 0 (r0 := 1) (by omega) (Nat.mod_lt n hb0) (n / b)
    simp only [zero_mul, zero_add, hn] at h
    rw [h]
    split_ifs with hc
    · exact ⟨0, by simp [delta]⟩
    · have hpos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp at hc; omega
        · exact h0
      obtain ⟨j, hj⟩ := ih (n / b) (Nat.div_lt_self hpos (by omega))
      exact ⟨j + 1, by rw [hj]; push_cast; ring⟩

/-- 式 (2.1) 的另一半：`d` 不是 `1 − (b−1)j` 的形式时 `μ_1(d) = 0`。 -/
theorem mu_one_eq_zero {b : ℕ} (hb : 2 ≤ b) {d : ℤ} (hd : ∀ j : ℕ, d ≠ 1 - ((b : ℤ) - 1) * j) :
    mu b 1 d = 0 := by
  apply (HasDensity.empty.congr _).density_eq
  intro n
  simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
  obtain ⟨j, hj⟩ := delta_one_form hb n
  rw [hj]; exact (hd j).symm

/-- `e ≤ 1` 时 `μ_1(e − (b−1)) = μ_1(e)/b`。 -/
lemma mu_one_shift {b : ℕ} (hb : 2 ≤ b) {e : ℤ} (he : e ≤ 1) :
    mu b 1 (e - ((b : ℤ) - 1)) = mu b 1 e / b := by
  by_cases h : ∃ j : ℕ, e = 1 - ((b : ℤ) - 1) * j
  · obtain ⟨j, rfl⟩ := h
    have e' : 1 - ((b : ℤ) - 1) * j - ((b : ℤ) - 1) = 1 - ((b : ℤ) - 1) * ((j + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e', mu_one_eq hb, mu_one_eq hb, pow_succ]
    have : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    field_simp
  · push Not at h
    rw [mu_one_eq_zero hb h, zero_div]
    apply mu_one_eq_zero hb
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · push_cast at hj; omega
    · apply h (j - 1)
      have : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by push_cast [Nat.cast_sub hj0]; ring
      rw [this]; linarith

/-! ## 10. Theorem 4.1 证明中的三个显式测度 -/

/-- 越过第 `L` 位进位时的修正量 `A_v = s(v + t − b^L) − s(v)`。 -/
def carryShift (b t L v : ℕ) : ℤ := (s b (v + t - b ^ L) : ℤ) - s b v

/-- `Δ_t(n)` 按 `n mod b^L` 分解（`t < b^L`）。 -/
lemma delta_split {b : ℕ} (hb : 2 ≤ b) {t L : ℕ} (ht : t < b ^ L) (n : ℕ) :
    delta b t n = if n % b ^ L + t < b ^ L then delta b t (n % b ^ L)
      else carryShift b t L (n % b ^ L) + delta b 1 (n / b ^ L) := by
  split_ifs with hc
  · exact delta_mod_of_lt hb hc
  · set v := n % b ^ L
    set u := n / b ^ L
    have hn : u * b ^ L + v = n := Nat.div_add_mod' n (b ^ L)
    have hv : v < b ^ L := Nat.mod_lt n (by positivity)
    set w := v + t - b ^ L
    have hw : w < b ^ L := by omega
    have hnt : n + t = (u + 1) * b ^ L + w := by
      have : (u + 1) * b ^ L = u * b ^ L + b ^ L := by ring
      omega
    unfold delta carryShift
    rw [hnt, s_mul_pow_add hb L _ _ hw, ← hn, s_mul_pow_add hb L _ _ hv]
    push_cast; ring

/-- `μ_t(d)` 按 `n mod b^L` 分解。 -/
theorem mu_split {b : ℕ} (hb : 2 ≤ b) {t L : ℕ} (ht : t < b ^ L) (d : ℤ) :
    mu b t d = (∑ v ∈ range (b ^ L), if v + t < b ^ L then (if delta b t v = d then 1 else 0)
      else mu b 1 (d - carryShift b t L v)) / (b ^ L : ℕ) := by
  have h := hasDensity_residue (P := b ^ L) (by positivity)
    (fun v u => if v + t < b ^ L then delta b t v = d else delta b 1 u = d - carryShift b t L v)
    (fun v => if v + t < b ^ L then (if delta b t v = d then 1 else 0)
      else mu b 1 (d - carryShift b t L v)) (by
      intro v _
      split_ifs with h1 h2
      · exact HasDensity.univ.congr fun u => by simp [h2]
      · exact HasDensity.empty.congr fun u => by simp [h2]
      · exact hasDensity_mu hb 1 _)
  refine (h.congr fun n => ?_).density_eq
  simp only [Set.mem_ofPred_eq]
  rw [delta_split hb ht n]
  split_ifs <;> omega

/-- 尾部的几何衰减：若 `n mod b^L` 不进位时 `Δ_t > d₀`，进位时 `d₀ ≤ 1 + A_v`，
则对 `d ≤ d₀` 有 `μ_t(d − (b−1)) = μ_t(d)/b`。 -/
theorem mu_tail_shift {b : ℕ} (hb : 2 ≤ b) {t L : ℕ} (ht : t < b ^ L) {d0 : ℤ}
    (h1 : ∀ v < b ^ L, v + t < b ^ L → d0 < delta b t v)
    (h2 : ∀ v < b ^ L, b ^ L ≤ v + t → d0 ≤ 1 + carryShift b t L v) {d : ℤ} (hd : d ≤ d0) :
    mu b t (d - ((b : ℤ) - 1)) = mu b t d / b := by
  rw [mu_split hb ht, mu_split hb ht, div_right_comm]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro v hv
  rw [mem_range] at hv
  split_ifs with hc hd1 hd2 hd2
  · have := h1 v hv hc; omega
  · have := h1 v hv hc; omega
  · have := h1 v hv hc; omega
  · simp
  · rw [show d - ((b : ℤ) - 1) - carryShift b t L v = (d - carryShift b t L v) - ((b : ℤ) - 1) by
      ring]
    apply mu_one_shift hb
    have := h2 v hv (by omega); omega

theorem mu_tail {b : ℕ} (hb : 2 ≤ b) {t L : ℕ} (ht : t < b ^ L) {d0 : ℤ}
    (h1 : ∀ v < b ^ L, v + t < b ^ L → d0 < delta b t v)
    (h2 : ∀ v < b ^ L, b ^ L ≤ v + t → d0 ≤ 1 + carryShift b t L v) (j : ℕ) :
    mu b t (d0 - ((b : ℤ) - 1) * j) = mu b t d0 / (b : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show d0 - ((b : ℤ) - 1) * ((j + 1 : ℕ) : ℤ) = (d0 - ((b : ℤ) - 1) * j) - ((b : ℤ) - 1) by
      push_cast; ring]
    rw [mu_tail_shift hb ht h1 h2 (by nlinarith [(by omega : (1 : ℤ) ≤ b)]), ih, pow_succ, div_div]

/-- `b ≥ 3` 时 `Δ_t(n) ≡ t (mod b − 1)`（数字和与原数模 `b − 1` 同余）。 -/
lemma delta_modEq {b : ℕ} (hb : 3 ≤ b) (t n : ℕ) : ((b - 1 : ℕ) : ℤ) ∣ delta b t n - t := by
  have hmod : b % (b - 1) = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 = (k + 2) + 1 by ring, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 := (Nat.modEq_iff_dvd.mp (Nat.modEq_digits_sum (b - 1) b hmod (n + t)))
  have h2 := (Nat.modEq_iff_dvd.mp (Nat.modEq_digits_sum (b - 1) b hmod n))
  have : delta b t n - t = ((s b (n + t) : ℤ) - (n + t : ℕ)) - ((s b n : ℤ) - n) := by
    unfold delta; push_cast; ring
  rw [this]
  exact dvd_sub h1 h2

/-- 某个 `n` 取到 `Δ_t(n) = d` 时，`d ≤ s(t)` 且 `d ≡ t (mod b − 1)`；否则 `μ_t(d) = 0`。 -/
lemma mu_eq_zero_of {b : ℕ} (hb : 3 ≤ b) {t : ℕ} {d : ℤ}
    (h : ¬ (d ≤ s b t ∧ ((b - 1 : ℕ) : ℤ) ∣ d - t)) : mu b t d = 0 := by
  apply (HasDensity.empty.congr _).density_eq
  intro n
  simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
  intro hn
  exact h ⟨hn ▸ delta_le (by omega) t n, hn ▸ delta_modEq hb t n⟩

lemma delta_eq_ds {b : ℕ} (hb : 2 ≤ b) (t v : ℕ) :
    delta b t v = (ds b (v + t) : ℤ) - ds b v := by
  simp [delta, ds_eq hb]

lemma carryShift_eq_ds {b : ℕ} (hb : 2 ≤ b) (t L v : ℕ) :
    carryShift b t L v = (ds b (v + t - b ^ L) : ℤ) - ds b v := by
  simp [carryShift, ds_eq hb]

/-- 用于原子：`μ_t(d)` 等于一个周期内的计数（`mu_eq_cnt` 的数值形式）。 -/
lemma mu_val {b t L M : ℕ} (hb : 2 ≤ b) (ht : t < b ^ L) (hLM : L ≤ M) {d : ℤ}
    (hd : (ds b t : ℤ) - ((M - L : ℕ) : ℤ) * ((b : ℤ) - 1) < d) {K : ℕ}
    (hK : cnt (fun n => decide ((ds b (n + t) : ℤ) = ds b n + d)) (b ^ M) = K) :
    mu b t d = (K : ℝ) / (b ^ M : ℕ) := by
  rw [mu_eq_cnt hb ht hLM (by rwa [← ds_eq hb]), hK]

/-- **`μ_23^{(3)}`**：`2/27·δ_5 + 14/81·δ_3 + 50/243·δ_1 + Σ_{j≥0} 266/729·3^{−j}·δ_{−1−2j}`。 -/
theorem mu_three_23 :
    (mu 3 23 5 = 2 / 27 ∧ mu 3 23 3 = 14 / 81 ∧ mu 3 23 1 = 50 / 243) ∧
    (∀ j : ℕ, mu 3 23 (-1 - 2 * j) = 266 / 729 / 3 ^ j) ∧
    (∀ d : ℤ, d ≠ 5 → d ≠ 3 → d ≠ 1 → (∀ j : ℕ, d ≠ -1 - 2 * j) → mu 3 23 d = 0) := by
  have hb : (2 : ℕ) ≤ 3 := by norm_num
  have ht : 23 < 3 ^ 3 := by norm_num
  have hm1 : mu 3 23 (-1) = 266 / 729 := by
    rw [mu_val (L := 3) (M := 7) hb ht (by norm_num) (by decide) (K := 798) (by decide +kernel)]
    norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [mu_val (L := 3) (M := 4) hb ht (by norm_num) (by decide) (K := 6) (by decide +kernel)]
    norm_num
  · rw [mu_val (L := 3) (M := 5) hb ht (by norm_num) (by decide) (K := 42) (by decide +kernel)]
    norm_num
  · rw [mu_val (L := 3) (M := 6) hb ht (by norm_num) (by decide) (K := 150) (by decide +kernel)]
    norm_num
  · intro j
    have d1 : ∀ v < 3 ^ 3, v + 23 < 3 ^ 3 → (-1 : ℤ) < (ds 3 (v + 23) : ℤ) - ds 3 v := by
      decide
    have d2 : ∀ v < 3 ^ 3, 3 ^ 3 ≤ v + 23 →
        (-1 : ℤ) ≤ 1 + ((ds 3 (v + 23 - 3 ^ 3) : ℤ) - ds 3 v) := by
      decide
    have h := mu_tail (b := 3) (L := 3) hb ht (d0 := -1)
      (fun v hv hc => by rw [delta_eq_ds hb]; exact d1 v hv hc)
      (fun v hv hc => by rw [carryShift_eq_ds hb]; exact d2 v hv hc) j
    rw [show (-1 : ℤ) - ((3 : ℕ) - 1 : ℤ) * j = -1 - 2 * j by push_cast; ring, hm1] at h
    rw [h]; norm_num
  · intro d h5 h3 h1 hj
    apply mu_eq_zero_of (by norm_num)
    rintro ⟨hle, hdvd⟩
    rw [← ds_eq hb, show ds 3 23 = 5 by decide] at hle
    norm_num at hdvd
    obtain ⟨k, hk⟩ := hdvd
    apply hj ((-1 - d) / 2).toNat
    omega

/-- **`μ_2^{(4)}`**：`1/2·δ_2 + Σ_{j≥0} 3/8·4^{−j}·δ_{−1−3j}`。 -/
theorem mu_four_2 :
    mu 4 2 2 = 1 / 2 ∧
    (∀ j : ℕ, mu 4 2 (-1 - 3 * j) = 3 / 8 / 4 ^ j) ∧
    (∀ d : ℤ, d ≠ 2 → (∀ j : ℕ, d ≠ -1 - 3 * j) → mu 4 2 d = 0) := by
  have hb : (2 : ℕ) ≤ 4 := by norm_num
  have ht : 2 < 4 ^ 1 := by norm_num
  have hm1 : mu 4 2 (-1) = 3 / 8 := by
    rw [mu_val (L := 1) (M := 3) hb ht (by norm_num) (by decide) (K := 24) (by decide +kernel)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mu_val (L := 1) (M := 2) hb ht (by norm_num) (by decide) (K := 8) (by decide +kernel)]
    norm_num
  · intro j
    have d1 : ∀ v < 4 ^ 1, v + 2 < 4 ^ 1 → (-1 : ℤ) < (ds 4 (v + 2) : ℤ) - ds 4 v := by
      decide
    have d2 : ∀ v < 4 ^ 1, 4 ^ 1 ≤ v + 2 →
        (-1 : ℤ) ≤ 1 + ((ds 4 (v + 2 - 4 ^ 1) : ℤ) - ds 4 v) := by
      decide
    have h := mu_tail (b := 4) (L := 1) hb ht (d0 := -1)
      (fun v hv hc => by rw [delta_eq_ds hb]; exact d1 v hv hc)
      (fun v hv hc => by rw [carryShift_eq_ds hb]; exact d2 v hv hc) j
    rw [show (-1 : ℤ) - ((4 : ℕ) - 1 : ℤ) * j = -1 - 3 * j by push_cast; ring, hm1] at h
    rw [h]; norm_num
  · intro d h2 hj
    apply mu_eq_zero_of (by norm_num)
    rintro ⟨hle, hdvd⟩
    rw [← ds_eq hb, show ds 4 2 = 2 by decide] at hle
    norm_num at hdvd
    obtain ⟨k, hk⟩ := hdvd
    apply hj ((-1 - d) / 3).toNat
    omega

/-- **`μ_11^{(4)}`**：`1/8·δ_5 + 9/32·δ_2 + Σ_{j≥0} 57/128·4^{−j}·δ_{−1−3j}`。 -/
theorem mu_four_11 :
    (mu 4 11 5 = 1 / 8 ∧ mu 4 11 2 = 9 / 32) ∧
    (∀ j : ℕ, mu 4 11 (-1 - 3 * j) = 57 / 128 / 4 ^ j) ∧
    (∀ d : ℤ, d ≠ 5 → d ≠ 2 → (∀ j : ℕ, d ≠ -1 - 3 * j) → mu 4 11 d = 0) := by
  have hb : (2 : ℕ) ≤ 4 := by norm_num
  have ht : 11 < 4 ^ 2 := by norm_num
  have hm1 : mu 4 11 (-1) = 57 / 128 := by
    rw [mu_val (L := 2) (M := 5) hb ht (by norm_num) (by decide) (K := 456) (by decide +kernel)]
    norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mu_val (L := 2) (M := 3) hb ht (by norm_num) (by decide) (K := 8) (by decide +kernel)]
    norm_num
  · rw [mu_val (L := 2) (M := 4) hb ht (by norm_num) (by decide) (K := 72) (by decide +kernel)]
    norm_num
  · intro j
    have d1 : ∀ v < 4 ^ 2, v + 11 < 4 ^ 2 → (-1 : ℤ) < (ds 4 (v + 11) : ℤ) - ds 4 v := by
      decide
    have d2 : ∀ v < 4 ^ 2, 4 ^ 2 ≤ v + 11 →
        (-1 : ℤ) ≤ 1 + ((ds 4 (v + 11 - 4 ^ 2) : ℤ) - ds 4 v) := by
      decide
    have h := mu_tail (b := 4) (L := 2) hb ht (d0 := -1)
      (fun v hv hc => by rw [delta_eq_ds hb]; exact d1 v hv hc)
      (fun v hv hc => by rw [carryShift_eq_ds hb]; exact d2 v hv hc) j
    rw [show (-1 : ℤ) - ((4 : ℕ) - 1 : ℤ) * j = -1 - 3 * j by push_cast; ring, hm1] at h
    rw [h]; norm_num
  · intro d h5 h2 hj
    apply mu_eq_zero_of (by norm_num)
    rintro ⟨hle, hdvd⟩
    rw [← ds_eq hb, show ds 4 11 = 5 by decide] at hle
    norm_num at hdvd
    obtain ⟨k, hk⟩ := hdvd
    apply hj ((-1 - d) / 3).toNat
    omega

/-- `c_t` 与 `μ_t` 的关系：`c_t = μ_t(ℕ) = Σ_{0 ≤ d ≤ s(t)} μ_t(d)`。 -/
theorem c_eq_sum_mu {b : ℕ} (hb : 2 ≤ b) (t : ℕ) :
    c b t = ∑ d ∈ range (s b t + 1), mu b t d := by
  have key : ∀ k : ℕ, HasDensity {n | 0 ≤ delta b t n ∧ delta b t n < (k : ℤ)}
      (∑ d ∈ range k, mu b t d) := by
    intro k
    induction k with
    | zero =>
      refine HasDensity.empty.congr fun n => ?_
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, Nat.cast_zero, false_iff, not_and,
        not_lt]
      exact id
    | succ k ih =>
      rw [sum_range_succ]
      refine (ih.union (hasDensity_mu hb t k) ?_).congr fun n => ?_
      · rw [Set.disjoint_left]; rintro n ⟨_, h1⟩ h2
        simp only [Set.mem_ofPred_eq] at h2; omega
      · simp only [Set.mem_union, Set.mem_ofPred_eq]; push_cast; omega
  have h' : HasDensity (geSet b t 0) (∑ d ∈ range (s b t + 1), mu b t d) :=
    (key (s b t + 1)).congr fun n => by
      simp only [geSet, Set.mem_ofPred_eq]
      have := delta_le hb t n
      push_cast; omega
  rw [c, H, h'.density_eq]

/-! ## 11. 式 (2.4)、(2.5)，`μ_{bt} = μ_t`，Theorem 4.1 证明中的数值表 -/

/-- `μ_{bt} = μ_t`（式 (2.2) 取 `r₀ = 0`）。 -/
theorem mu_mul {b : ℕ} (hb : 2 ≤ b) (t : ℕ) (d : ℤ) : mu b (b * t) d = mu b t d := by
  have h := mu_recursion hb t (r0 := 0) (by omega) d
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [mul_comm, show t * b = t * b + 0 by rfl, h]
  simp [hb']

/-- `H_0(x) = 1_{x ≤ 0}`。 -/
lemma H_zero_t {b : ℕ} (x : ℤ) : H b 0 x = if x ≤ 0 then 1 else 0 := by
  have : ∀ n, delta b 0 n = 0 := fun n => by simp [delta]
  split_ifs with h
  · exact (HasDensity.univ.congr fun n => by simp [geSet, this, h]).density_eq
  · exact (HasDensity.empty.congr fun n => by simp [geSet, this]; omega).density_eq

/-- **式 (2.5)**：`1 ≤ m < b` 时 `H_m(x) = (b−m)/b · 1_{x ≤ m} + m/b · H_1(x + b − m)`。 -/
theorem H_small {b m : ℕ} (hb : 2 ≤ b) (hm : m < b) (x : ℤ) :
    H b m x = (b - m) / b * (if x ≤ m then 1 else 0) + m / b * H b 1 (x + b - m) := by
  have h := H_recursion hb 0 hm x
  simp only [zero_mul, zero_add, H_zero_t] at h
  rw [h]
  congr 2
  simp only [sub_nonpos]

/-- **式 (2.4)**：`x ≤ 1` 时 `H_1(x) = 1 − b^{−1−⌊(1−x)/(b−1)⌋}`；`x > 1` 时 `H_1(x) = 0`。 -/
theorem H_one {b : ℕ} (hb : 2 ≤ b) (x : ℤ) :
    H b 1 x = if x ≤ 1 then 1 - 1 / (b : ℝ) ^ (((1 - x) / ((b : ℤ) - 1)).toNat + 1) else 0 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbig : ∀ y : ℤ, 1 < y → H b 1 y = 0 := by
    intro y hy
    apply (HasDensity.empty.congr fun n => ?_).density_eq
    simp only [Set.mem_empty_iff_false, geSet, Set.mem_ofPred_eq, false_iff, not_le]
    have := delta_le hb 1 n
    rw [s_one hb] at this; omega
  have hrec : ∀ y : ℤ, y ≤ 1 → H b 1 y = (b - 1) / b + 1 / b * H b 1 (y + b - 1) := by
    intro y hy
    have h := H_small hb (m := 1) (by omega) y
    simp only [Nat.cast_one, hy, ↓reduceIte, mul_one] at h
    exact h
  have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
  have key : ∀ k : ℕ, ∀ y : ℤ, y ≤ 1 → (1 - y) / ((b : ℤ) - 1) = k →
      H b 1 y = 1 - 1 / (b : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro y hy hk
      rw [hrec y hy, hbig]
      · field_simp; ring
      · have h1 := Int.lt_ediv_add_one_mul_self (1 - y) hb1
        rw [hk] at h1; push_cast at h1; linarith
    | succ k ih =>
      intro y hy hk
      have e : (1 - (y + b - 1)) / ((b : ℤ) - 1) = k := by
        have : 1 - y = (1 - (y + b - 1)) + 1 * ((b : ℤ) - 1) := by ring
        rw [this, Int.add_mul_ediv_right _ _ hb1.ne'] at hk
        push_cast at hk; linarith
      have hy' : y + b - 1 ≤ 1 := by
        have h1 := Int.ediv_mul_le (1 - y) hb1.ne'
        rw [hk] at h1; push_cast at h1; nlinarith
      rw [hrec y hy, ih _ hy' e]
      field_simp; ring
  split_ifs with hx
  · exact key _ x hx (Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hb1.le)).symm
  · exact hbig x (by omega)

lemma c_three_of {t : ℕ} (ht : t ≤ 23) {K : ℕ}
    (hK : cnt (fun n => decide (ds 3 n ≤ ds 3 (n + t))) (3 ^ 6) = K) :
    c 3 t = (K : ℝ) / 729 := by
  rw [c_three ht, hK]; norm_num

lemma c_four_of {t : ℕ} (ht : t ≤ 11) {K : ℕ}
    (hK : cnt (fun n => decide (ds 4 n ≤ ds 4 (n + t))) (4 ^ 4) = K) :
    c 4 t = (K : ℝ) / 256 := by
  rw [c_four ht, hK]; norm_num

/-- Theorem 4.1 证明中 `b = 3` 的数值表（`t` 不是 3 的倍数，`t ≤ 23`）。 -/
theorem table_three :
    c 3 1 = 2 / 3 ∧ c 3 2 = 7 / 9 ∧ c 3 4 = 19 / 27 ∧ c 3 5 = 14 / 27 ∧
    c 3 7 = 14 / 27 ∧ c 3 8 = 61 / 81 ∧ c 3 10 = 20 / 27 ∧ c 3 11 = 16 / 27 ∧
    c 3 13 = 44 / 81 ∧ c 3 14 = 157 / 243 ∧ c 3 16 = 163 / 243 ∧ c 3 17 = 122 / 243 ∧
    c 3 19 = 16 / 27 ∧ c 3 20 = 53 / 81 ∧ c 3 22 = 157 / 243 ∧ c 3 23 = 110 / 243 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c_three_of (K := 486) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 567) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 513) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 378) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 378) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 549) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 540) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 432) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 396) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 471) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 489) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 366) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 432) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 477) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_three_of (K := 471) (by norm_num) (by decide +kernel)]; norm_num
  · exact c_three_23

/-- Theorem 4.1 证明中 `b = 4` 的数值表（`t` 不是 4 的倍数，`t ≤ 11`）。 -/
theorem table_four :
    c 4 1 = 3 / 4 ∧ c 4 2 = 1 / 2 ∧ c 4 3 = 13 / 16 ∧ c 4 5 = 9 / 16 ∧ c 4 6 = 23 / 32 ∧
    c 4 7 = 39 / 64 ∧ c 4 9 = 23 / 32 ∧ c 4 10 = 9 / 16 ∧ c 4 11 = 13 / 32 := by
  refine ⟨?_, c_four_2, ?_, ?_, ?_, ?_, ?_, ?_, c_four_11⟩
  · rw [c_four_of (K := 192) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_four_of (K := 208) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_four_of (K := 144) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_four_of (K := 184) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_four_of (K := 156) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_four_of (K := 184) (by norm_num) (by decide +kernel)]; norm_num
  · rw [c_four_of (K := 144) (by norm_num) (by decide +kernel)]; norm_num

end CusickBase
