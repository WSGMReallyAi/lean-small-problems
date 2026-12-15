module

public import Mathlib

/-!
# 消去半群的幂半群（arXiv:2611.40845）

Lingxi Li、Salvatore Tringali、Chen Wang，*On cancellativity and power semigroups*，
[arXiv:2611.40845](https://arxiv.org/abs/2611.40845)。本文件对照 **v2**（2026-12-14）；
v1（2026-11-30）的结果也保留着（v1 的编号见下表）。

半群 `S` 的**大幂半群** `P(S)` 是 `S` 的全体非空子集，乘法为逐点乘积 `XY = {xy}`；
`P_fin(S)` 是其中的有限子集。v2 的主要结果：

* **Theorem 3.2**：`H`、`K` 为半群，**其中之一**可消去，`D`、`E` 分别是 `P(H)`、`P(K)` 的
  覆盖、遗传、并封闭子半群，则 `H`、`K` 都可消去，并且任一同构 `D → E` 由某个同构
  `H → K` 在单点集上诱导。
* **Corollary 3.3**：`P(H) ≅ P(K)`（或 `P_fin(H) ≅ P_fin(K)`）且 `H`、`K` 之一可消去时，
  两者都可消去，且同构把单点集双射到单点集；特别地 `H ≅ K`。这回答了
  García-Sánchez 与 Tringali（Proc. AMS 153 (2025)）提出的问题。

## 本文件的结果（无 `sorry`、无 `native_decide`）

按 v2 的编号（括号里是 v1 的编号）：

* Example 1.5（v1 Example 1.3）：`example_1_3_le`、`example_1_3_lt`、
  `example_1_5_covering_le`、`example_1_5_covering_lt`、`example_1_5_lt_aleph0`、
  `example_1_5_le_max`。
* Example 1.6（v1 Example 1.4）：`example_1_4`、`example_1_6_real`、
  `example_1_6_Icc_mem_univ_not_mem`。
* Proposition 2.2 的式 (1)（v1 Lemma 2.1 是 `C` 至少两个元素的情形）：`prop_2_2`，
  `lemma_2_1`。末句中成立的方向：`prop_2_2_eq_singleton`；另一方向的反例：
  `prop_2_2_converse_counterexample`（见下一节）。
* Proposition 2.3，一般 `m ≤ n`（v1 Lemma 2.2 只做了 `n = 4`）：`prop_2_3_v2`、
  `card_fibSet`、`withOne_pow_injective`；v1 的 `mul_eq_iff`、`encard_sol_eq_two`。
* Proposition 2.4（v1 Proposition 3.1）：`prop_3_1`。
* Lemma 3.1（v1 没有）：`lemma_3_1`。
* Theorem 3.2，只需一边可消去：`theorem_3_2_v2`。v1 的 Theorem 3.2（两边都可消去）：
  `theorem_3_2`、`theorem_3_2_iff`。
* Corollary 3.3，只需一边可消去：`cor_3_3_large_v2`、`cor_3_3_finitary_v2`。
  v1 的版本：`cor_3_3_large`、`cor_3_3_finitary`。
* v1 的 Proposition 2.3（条件 (6) 刻画单点集，v2 已删去）：`prop_2_3`（加了假设 `{a} ∈ D`）。

## v2 Proposition 2.2 末句的问题

v2 写"`C` 是单点集当且仅当 `N_D(A, BC) = 2`"。由式 (1)，`N_D(A, BC) ≤ 2` 推出 `C` 是单点集
（`prop_2_2_eq_singleton`），Lemma 3.1 只用到这个方向。反方向不成立，因为前提只有
`N_D(A, B) ≥ 2`：`S = (ℤ, +)`、`D = P_fin(ℤ)`、`A = {0, 1}`、`B = {0, …, 4}`、`C = {0}` 时
`A + Z = B` 有三个解，`N_D(A, B + C) = 3 ≠ 2`（`prop_2_2_converse_counterexample`）。

## 与论文证明的差别

* **Lemma 3.1 Case 2**（`v` 有限阶）：论文先用式 (7) 证 `v` 左可消去，再"取对偶"得到右可消去，
  然后 `e = vᵏ` 是 `K` 的单位元。这里不取对偶：只证 `v` 左可消去，得到 `e` 是 `K` 的**左**
  单位元；于是 `{e}` 是 `E` 的左单位元，`I = Φ⁻¹({e})` 是 `D` 的左单位元，再用 `H` 的消去律
  证明 `I` 是 `D` 的双边单位元，从而 `{e}` 是 `E` 的双边单位元、`e` 是 `K` 的单位元。
  之后与论文相同：`{v}` 可逆，`Φ⁻¹({v})` 可逆，由 Proposition 2.4 是单点集。
* **Lemma 3.1 Case 1** 只用到 Proposition 2.3 中 `n − m = 3` 的情形，这里直接用
  `union_mul_eq_iff` 计算（不依赖 `prop_2_3_v2`）。
* **Proposition 2.3**：论文对 Fibonacci 计数引用 Comtet；这里自己证明（`card_fibSet`，按
  `N − 2 ∈ J` 与否把解分成两类，递推）。陈述对任意幺半群 `M`（论文的 `Ŝ`）给出，假设
  `n ↦ aⁿ` 单射；`S` 不是幺半群时 `Ŝ = WithOne S`，`withOne_pow_injective` 说明 `a` 在 `S`
  中无限阶即可满足这个假设。
* "覆盖"（`⋃ D = S`）写成 `∀ x, ∃ X ∈ D, x ∈ X`；与遗传性合起来等价于 `D` 含所有单点集。
* v1 的 `theorem_3_2`（两边都可消去）证明方式不同：对 `x ∈ H` 按阶分情形，无限阶时用条件 (6)
  （取 `A = {x, x²}`），有限阶时用可逆性。v2 的 `theorem_3_2_v2` 通过 `lemma_3_1` 得到两边
  都可消去后调用它。
* 半群中没有 `a⁰`，这里用 `apow a n c = aⁿ c`（`n ≥ 0`）表示幂，`a` 的阶无限即
  `n ↦ aⁿ⁺¹ = apow a n a` 单射。
-/

@[expose] public section

open Pointwise

namespace PowerSemigroup

/-! ### 定义 -/

section Defs

variable (S : Type*) [Semigroup S]

/-- 大幂半群 `P(S)`：`S` 的全体非空子集。 -/
def large : Subsemigroup (Set S) where
  carrier := {X | X.Nonempty}
  mul_mem' := fun hX hY => Set.Nonempty.mul hX hY

/-- 有限幂半群 `P_fin(S)`：`S` 的全体非空有限子集。 -/
def finitary : Subsemigroup (Set S) where
  carrier := {X | X.Nonempty ∧ X.Finite}
  mul_mem' := fun hX hY => ⟨Set.Nonempty.mul hX.1 hY.1, Set.Finite.mul hX.2 hY.2⟩

variable {S}

theorem mem_large {X : Set S} : X ∈ large S ↔ X.Nonempty := Iff.rfl

theorem mem_finitary {X : Set S} : X ∈ finitary S ↔ X.Nonempty ∧ X.Finite := Iff.rfl

/-- `D` 是 `P(S)` 的**遗传、并封闭**子半群：成员都非空，对二元并封闭，并且含有其成员的
所有非空子集。 -/
structure IsHereditaryUnionClosed (D : Subsemigroup (Set S)) : Prop where
  nonempty : ∀ X ∈ D, X.Nonempty
  union_mem : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D
  subset_mem : ∀ X ∈ D, ∀ Y : Set S, Y.Nonempty → Y ⊆ X → Y ∈ D

/-- `aⁿ c`（`n ≥ 0`）。半群里没有 `a⁰`，所以把 `c` 作为参数。 -/
def apow (a : S) : ℕ → S → S
  | 0, c => c
  | n + 1, c => a * apow a n c

end Defs

/-! ### 同构不变量（对任意带乘法的类型） -/

section Invariants

variable {M N : Type*} [Mul M] [Mul N]

/-- 方程 `A * X = B` 的解集（论文中 `N_D(A, B)` 是它的基数）。 -/
def sol (A B : M) : Set M := {X | A * X = B}

/-- `X` 是可逆元：`M` 有单位元 `I`，且 `X` 关于 `I` 有逆。 -/
def IsUnitLike (X : M) : Prop :=
  ∃ I : M, (∀ Z, I * Z = Z ∧ Z * I = Z) ∧ ∃ Y, X * Y = I ∧ Y * X = I

/-- 论文 Proposition 2.3 的条件 (6)：存在 `A` 使 `N(A, A³) = N(A, A³C) = 2`。 -/
def Cond6 (C : M) : Prop :=
  ∃ A : M, (sol A (A * A * A)).encard = 2 ∧ (sol A (A * A * A * C)).encard = 2

theorem image_sol (Φ : M ≃* N) (A B : M) : Φ '' sol A B = sol (Φ A) (Φ B) := by
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    simp only [sol, Set.mem_ofPred_eq] at hX ⊢
    rw [← map_mul, hX]
  · intro hY
    refine ⟨Φ.symm Y, ?_, by simp⟩
    simp only [sol, Set.mem_ofPred_eq] at hY ⊢
    apply Φ.injective
    rw [map_mul, MulEquiv.apply_symm_apply, hY]

theorem encard_sol_map (Φ : M ≃* N) (A B : M) :
    (sol (Φ A) (Φ B)).encard = (sol A B).encard := by
  rw [← image_sol Φ, Φ.injective.encard_image]

theorem IsUnitLike.map (Φ : M ≃* N) {X : M} (h : IsUnitLike X) : IsUnitLike (Φ X) := by
  obtain ⟨I, hI, Y, h1, h2⟩ := h
  refine ⟨Φ I, fun Z => ?_, Φ Y, by rw [← map_mul, h1], by rw [← map_mul, h2]⟩
  obtain ⟨Z, rfl⟩ := Φ.surjective Z
  exact ⟨by rw [← map_mul, (hI Z).1], by rw [← map_mul, (hI Z).2]⟩

theorem Cond6.map (Φ : M ≃* N) {C : M} (h : Cond6 C) : Cond6 (Φ C) := by
  obtain ⟨A, h1, h2⟩ := h
  refine ⟨Φ A, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, encard_sol_map]
    exact h1
  · rw [← map_mul, ← map_mul, ← map_mul, encard_sol_map]
    exact h2

end Invariants

/-! ### 幂 -/

section Pow

variable {S : Type*} [Semigroup S]

@[simp] theorem apow_zero (a c : S) : apow a 0 c = c := rfl

theorem apow_succ (a c : S) (n : ℕ) : apow a (n + 1) c = a * apow a n c := rfl

theorem apow_add (a c : S) (m n : ℕ) : apow a (m + n) c = apow a m (apow a n c) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega, apow_succ, ih, apow_succ]

theorem apow_mul (a c d : S) (m : ℕ) : apow a m c * d = apow a m (c * d) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [apow_succ, apow_succ, mul_assoc, ih]

theorem apow_mul_apow (a c : S) (m n : ℕ) :
    apow a m a * apow a n c = apow a (m + n + 1) c := by
  rw [apow_mul, ← apow_succ, ← apow_add, Nat.add_assoc]

theorem singleton_apow_mem {D : Subsemigroup (Set S)} {a c : S} (ha : {a} ∈ D) (hc : {c} ∈ D)
    (n : ℕ) : {apow a n c} ∈ D := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [apow_succ, ← Set.singleton_mul_singleton]
    exact D.mul_mem ha ih

variable [IsCancelMul S]

/-- `a` 无限阶时，`n ↦ aⁿ c` 单射。 -/
theorem apow_injective {a : S} (hinj : Function.Injective fun n => apow a n a) (c : S) :
    Function.Injective fun n => apow a n c := by
  -- 若 `a^(k+1) z = z`，左乘 `a` 并右消去 `z` 得 `a^(k+2) = a`，与单射矛盾。
  have key : ∀ k : ℕ, ∀ z : S, apow a (k + 1) z ≠ z := by
    intro k z h
    have h1 : apow a (k + 1) z = apow a k a * z := by
      rw [apow_mul, show a * z = apow a 1 z from rfl, ← apow_add]
    have h2 : (a * apow a k a) * z = a * z := by rw [mul_assoc, ← h1, h]
    have h3 : apow a (k + 1) a = apow a 0 a := mul_right_cancel h2
    exact absurd (hinj h3) (by omega)
  intro m n hmn
  simp only at hmn
  rcases lt_trichotomy m n with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = (k + 1) + m := ⟨n - m - 1, by omega⟩
    rw [apow_add] at hmn
    exact absurd hmn.symm (key k _)
  · exact h
  · obtain ⟨k, rfl⟩ : ∃ k, m = (k + 1) + n := ⟨m - n - 1, by omega⟩
    rw [apow_add] at hmn
    exact absurd hmn (key k _)

/-- `x` 有限阶时，`x` 的某个幂 `e` 是整个半群的单位元，且 `x` 关于 `e` 可逆，逆元也是 `x`
的幂。 -/
theorem exists_identity_of_not_injective {x : S} (h : ¬ Function.Injective fun n => apow x n x) :
    ∃ k j : ℕ, (∀ y, apow x k x * y = y ∧ y * apow x k x = y) ∧
      x * apow x j x = apow x k x ∧ apow x j x * x = apow x k x := by
  have : ∃ m n, m < n ∧ apow x m x = apow x n x := by
    by_contra hne
    push Not at hne
    apply h
    intro m n hmn
    simp only at hmn
    by_contra h'
    rcases lt_or_gt_of_ne h' with h'' | h''
    · exact hne m n h'' hmn
    · exact hne n m h'' hmn.symm
  obtain ⟨m, n, hmn, hpow⟩ := this
  obtain ⟨k, rfl⟩ : ∃ k, n = (k + 1) + m := ⟨n - m - 1, by omega⟩
  -- `e = x^(k+1)`，`z = x^(m+1)`，`e z = z`
  have hez : apow x k x * apow x m x = apow x m x := by
    rw [apow_mul, show x * apow x m x = apow x 1 (apow x m x) from rfl,
      ← apow_add x _ k 1, ← apow_add x x (k + 1) m, ← hpow]
  have hee : apow x k x * apow x k x = apow x k x :=
    mul_right_cancel (b := apow x m x) (by rw [mul_assoc, hez, hez])
  have hleft : ∀ y, apow x k x * y = y := fun y =>
    mul_left_cancel (a := apow x k x) (by rw [← mul_assoc, hee])
  have hright : ∀ y, y * apow x k x = y := fun y =>
    mul_right_cancel (b := apow x k x) (by rw [mul_assoc, hee])
  refine ⟨k, ?_⟩
  cases k with
  | zero =>
    -- `e = x`，于是 `x` 自身就是单位元，逆元取 `x`
    exact ⟨0, fun y => ⟨hleft y, hright y⟩, hee, hee⟩
  | succ j =>
    refine ⟨j, fun y => ⟨hleft y, hright y⟩, rfl, ?_⟩
    rw [apow_mul, show x * x = apow x 1 x from rfl, ← apow_add]

end Pow

/-! ### Lemma 2.1 -/

section Cancel

variable {S : Type*} [Semigroup S] [IsCancelMul S] {D : Subsemigroup (Set S)}

/-- Lemma 2.1 证明的核心：`AZ = AW = B`、`Z ⊆ W`、`y ∈ W \ Z` 时，
`Q_c = WC \ {yc}` 也满足 `A Q_c = BC`。 -/
theorem mul_diff_singleton_eq {A B C W Z : Set S} {y c : S} (hW : A * W = B) (hZ : A * Z = B)
    (hZW : Z ⊆ W) (hyW : y ∈ W) (hyZ : y ∉ Z) (hc : c ∈ C) :
    A * ((W * C) \ {y * c}) = B * C := by
  apply Set.Subset.antisymm
  · calc A * ((W * C) \ {y * c}) ⊆ A * (W * C) := Set.mul_subset_mul subset_rfl Set.sdiff_subset
      _ = B * C := by rw [← mul_assoc, hW]
  · intro t ht
    rw [← hW, mul_assoc] at ht
    obtain ⟨a, ha, q, hq, rfl⟩ := Set.mem_mul.1 ht
    by_cases hqy : q = y * c
    · subst hqy
      have hay : a * y ∈ A * Z := by rw [hZ, ← hW]; exact Set.mul_mem_mul ha hyW
      obtain ⟨a', ha', z, hz, hazy⟩ := Set.mem_mul.1 hay
      refine Set.mem_mul.2 ⟨a', ha', z * c, ⟨Set.mul_mem_mul (hZW hz) hc, ?_⟩, ?_⟩
      · intro h
        have hzy : z = y := mul_right_cancel (Set.mem_singleton_iff.1 h)
        exact hyZ (hzy ▸ hz)
      · rw [← mul_assoc, hazy, mul_assoc]
    · exact Set.mul_mem_mul ha ⟨hq, hqy⟩

/-- **Lemma 2.1.** 设 `S` 为消去半群，`D` 是 `P(S)` 的遗传、并封闭子半群，
`A, B, C ∈ D` 且 `|C| ≥ 2`。若 `N_D(A, B) ≥ 2`，则 `N_D(A, BC) ≥ 3`。 -/
theorem lemma_2_1 (hD : IsHereditaryUnionClosed D) {A B C : D} (hAB : 1 < (sol A B).encard)
    {c₁ c₂ : S} (hc₁ : c₁ ∈ (C : Set S)) (hc₂ : c₂ ∈ (C : Set S)) (hc : c₁ ≠ c₂) :
    2 < (sol A (B * C)).encard := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := Set.one_lt_encard_iff.1 hAB
  have hX' : (A : Set S) * X = B := by simpa using congrArg Subtype.val (show A * X = B from hX)
  have hY' : (A : Set S) * Y = B := by simpa using congrArg Subtype.val (show A * Y = B from hY)
  set W : Set S := (X : Set S) ∪ Y with hW_def
  have hWD : W ∈ D := hD.union_mem _ X.property _ Y.property
  have hW : (A : Set S) * W = B := by rw [hW_def, Set.mul_union, hX', hY', Set.union_self]
  obtain ⟨Z, hZ, hZW, y, hyW, hyZ, hZD⟩ :
      ∃ Z : Set S, (A : Set S) * Z = B ∧ Z ⊆ W ∧ ∃ y ∈ W, y ∉ Z ∧ Z ∈ D := by
    by_cases h : (Y : Set S) ⊆ X
    · have : ¬ (X : Set S) ⊆ Y := fun h' => hXY (Subtype.ext (Set.Subset.antisymm h' h))
      obtain ⟨y, hyX, hyY⟩ := Set.not_subset.1 this
      exact ⟨Y, hY', Set.subset_union_right, y, Or.inl hyX, hyY, Y.property⟩
    · obtain ⟨y, hyY, hyX⟩ := Set.not_subset.1 h
      exact ⟨X, hX', Set.subset_union_left, y, Or.inr hyY, hyX, X.property⟩
  obtain ⟨z, hz⟩ := hD.nonempty _ hZD
  have hQD : W * (C : Set S) ∈ D := D.mul_mem hWD C.property
  -- `Q_c = WC \ {yc}` 属于 `D`
  have hQc : ∀ c ∈ (C : Set S), (W * (C : Set S)) \ {y * c} ∈ D := by
    intro c hc
    refine hD.subset_mem _ hQD _ ⟨z * c, Set.mul_mem_mul (hZW hz) hc, ?_⟩ Set.sdiff_subset
    intro h
    have hzy : z = y := mul_right_cancel (Set.mem_singleton_iff.1 h)
    exact hyZ (hzy ▸ hz)
  let q₀ : D := ⟨W * (C : Set S), hQD⟩
  let q₁ : D := ⟨(W * (C : Set S)) \ {y * c₁}, hQc c₁ hc₁⟩
  let q₂ : D := ⟨(W * (C : Set S)) \ {y * c₂}, hQc c₂ hc₂⟩
  have hs₀ : q₀ ∈ sol A (B * C) := by
    change A * q₀ = B * C
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, q₀]
    rw [← mul_assoc, hW]
  have hs₁ : q₁ ∈ sol A (B * C) := by
    change A * q₁ = B * C
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, q₁]
    exact mul_diff_singleton_eq hW hZ hZW hyW hyZ hc₁
  have hs₂ : q₂ ∈ sol A (B * C) := by
    change A * q₂ = B * C
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, q₂]
    exact mul_diff_singleton_eq hW hZ hZW hyW hyZ hc₂
  have hyc : y * c₁ ≠ y * c₂ := fun h => hc (mul_left_cancel h)
  have m₁ : y * c₁ ∈ W * (C : Set S) := Set.mul_mem_mul hyW hc₁
  have m₂ : y * c₂ ∈ W * (C : Set S) := Set.mul_mem_mul hyW hc₂
  have h01 : q₀ ≠ q₁ := by
    intro h
    have := congrArg (fun q : D => y * c₁ ∈ (q : Set S)) h
    simp only [q₀, q₁, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false, and_false,
      eq_iff_iff, iff_false] at this
    exact this m₁
  have h02 : q₀ ≠ q₂ := by
    intro h
    have := congrArg (fun q : D => y * c₂ ∈ (q : Set S)) h
    simp only [q₀, q₂, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false, and_false,
      eq_iff_iff, iff_false] at this
    exact this m₂
  have h12 : q₁ ≠ q₂ := by
    intro h
    have := congrArg (fun q : D => y * c₂ ∈ (q : Set S)) h
    simp only [q₁, q₂, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false, and_false,
      eq_iff_iff, iff_false] at this
    exact this ⟨m₂, hyc.symm⟩
  have hsub : ({q₀, q₁, q₂} : Set D) ⊆ sol A (B * C) := by
    intro q hq
    rcases hq with rfl | rfl | rfl
    · exact hs₀
    · exact hs₁
    · exact hs₂
  have h3 : ({q₀, q₁, q₂} : Set D).encard = 3 :=
    Set.encard_eq_three.2 ⟨q₀, q₁, q₂, h01, h02, h12, rfl⟩
  calc (2 : ℕ∞) < 3 := by norm_num
    _ = _ := h3.symm
    _ ≤ _ := Set.encard_le_encard hsub

/-! ### Lemma 2.2（`n = 4`） -/

/-- **Lemma 2.2，`n = 4`**（集合层面）。若 `n ↦ aⁿ b` 单射，则
`{a, a²} X = {ab, a²b, a³b, a⁴b}` 恰有两个解 `X = {b, a²b}` 与 `X = {b, ab, a²b}`。 -/
theorem mul_eq_iff {a b : S} (hinj : Function.Injective fun n => apow a n b) (X : Set S) :
    ({a, a * a} : Set S) * X = {apow a 1 b, apow a 2 b, apow a 3 b, apow a 4 b} ↔
      X = {apow a 0 b, apow a 2 b} ∨ X = {apow a 0 b, apow a 1 b, apow a 2 b} := by
  have hf : ∀ {m n : ℕ}, apow a m b = apow a n b → m = n := fun h => hinj h
  have h1 : ∀ n, a * apow a n b = apow a (n + 1) b := fun n => rfl
  have h2 : ∀ n, a * a * apow a n b = apow a (n + 2) b := fun n => by rw [mul_assoc]; rfl
  have h1' : a * b = apow a 1 b := rfl
  have h2' : a * a * b = apow a 2 b := by rw [mul_assoc]; rfl
  constructor
  · intro h
    have hmem : ∀ t, t ∈ ({a, a * a} : Set S) * X ↔
        t = apow a 1 b ∨ t = apow a 2 b ∨ t = apow a 3 b ∨ t = apow a 4 b := by
      intro t; rw [h]; simp
    -- `X ⊆ {b, ab, a²b, a³b}`
    have hX4 : ∀ x ∈ X, x = apow a 0 b ∨ x = apow a 1 b ∨ x = apow a 2 b ∨ x = apow a 3 b := by
      intro x hx
      rcases (hmem _).1 (Set.mul_mem_mul (Set.mem_insert a _) hx) with e | e | e | e
      · exact Or.inl (mul_left_cancel (e.trans (h1 0).symm))
      · exact Or.inr (Or.inl (mul_left_cancel (e.trans (h1 1).symm)))
      · exact Or.inr (Or.inr (Or.inl (mul_left_cancel (e.trans (h1 2).symm))))
      · exact Or.inr (Or.inr (Or.inr (mul_left_cancel (e.trans (h1 3).symm))))
    -- `a³b ∉ X`
    have h3 : apow a 3 b ∉ X := by
      intro hx
      rcases (hmem _).1 (Set.mul_mem_mul (Set.mem_insert_of_mem a rfl) hx) with e | e | e | e <;>
        rw [h2] at e <;> exact absurd (hf e) (by omega)
    have hX : ∀ x ∈ X, x = apow a 0 b ∨ x = apow a 1 b ∨ x = apow a 2 b := by
      intro x hx
      rcases hX4 x hx with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd (e ▸ hx) h3
    -- `a²b ∈ X`
    have h2X : apow a 2 b ∈ X := by
      obtain ⟨s, hs, x, hx, e⟩ :=
        Set.mem_mul.1 ((hmem (apow a 4 b)).2 (Or.inr (Or.inr (Or.inr rfl))))
      rcases hs with rfl | rfl <;> rcases hX x hx with rfl | rfl | rfl
      all_goals first
        | exact hx
        | (rw [h1] at e; exact absurd (hf e) (by omega))
        | (rw [h2] at e; exact absurd (hf e) (by omega))
        | (rw [h1'] at e; exact absurd (hf e) (by omega))
        | (rw [h2'] at e; exact absurd (hf e) (by omega))
    -- `b ∈ X`
    have h0X : apow a 0 b ∈ X := by
      obtain ⟨s, hs, x, hx, e⟩ := Set.mem_mul.1 ((hmem (apow a 1 b)).2 (Or.inl rfl))
      rcases hs with rfl | rfl <;> rcases hX x hx with rfl | rfl | rfl
      all_goals first
        | exact hx
        | (rw [h1] at e; exact absurd (hf e) (by omega))
        | (rw [h2] at e; exact absurd (hf e) (by omega))
    by_cases h1X : apow a 1 b ∈ X
    · right
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact hX x
      · rintro (rfl | rfl | rfl) <;> assumption
    · left
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases hX x hx with e | e | e
        · exact Or.inl e
        · exact absurd (e ▸ hx) h1X
        · exact Or.inr e
      · rintro (rfl | rfl) <;> assumption
  · rintro (rfl | rfl)
    · ext t
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, (rfl | rfl), x, (rfl | rfl), rfl⟩
        · exact Or.inl (h1 0)
        · exact Or.inr (Or.inr (Or.inl (h1 2)))
        · exact Or.inr (Or.inl (h2 0))
        · exact Or.inr (Or.inr (Or.inr (h2 2)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨a, Or.inl rfl, apow a 0 b, Or.inl rfl, h1 0⟩
        · exact ⟨a * a, Or.inr rfl, apow a 0 b, Or.inl rfl, h2 0⟩
        · exact ⟨a, Or.inl rfl, apow a 2 b, Or.inr rfl, h1 2⟩
        · exact ⟨a * a, Or.inr rfl, apow a 2 b, Or.inr rfl, h2 2⟩
    · ext t
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, (rfl | rfl), x, (rfl | rfl | rfl), rfl⟩
        · exact Or.inl (h1 0)
        · exact Or.inr (Or.inl (h1 1))
        · exact Or.inr (Or.inr (Or.inl (h1 2)))
        · exact Or.inr (Or.inl (h2 0))
        · exact Or.inr (Or.inr (Or.inl (h2 1)))
        · exact Or.inr (Or.inr (Or.inr (h2 2)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨a, Or.inl rfl, apow a 0 b, Or.inl rfl, h1 0⟩
        · exact ⟨a, Or.inl rfl, apow a 1 b, Or.inr (Or.inl rfl), h1 1⟩
        · exact ⟨a, Or.inl rfl, apow a 2 b, Or.inr (Or.inr rfl), h1 2⟩
        · exact ⟨a * a, Or.inr rfl, apow a 2 b, Or.inr (Or.inr rfl), h2 2⟩

omit [IsCancelMul S] in
/-- 两个单点集的并属于 `D`。 -/
theorem pair_mem {x y : S} (hD : IsHereditaryUnionClosed D) (hx : {x} ∈ D) (hy : {y} ∈ D) :
    ({x, y} : Set S) ∈ D := by
  rw [Set.insert_eq]
  exact hD.union_mem _ hx _ hy

/-- **Lemma 2.2，`n = 4`**（`D` 中的计数）。若 `a` 无限阶，`{a}, {b} ∈ D`，则方程
`{a, a²} X = {ab, a²b, a³b, a⁴b}` 在 `D` 中恰有两个解。 -/
theorem encard_sol_eq_two (hD : IsHereditaryUnionClosed D) {a b : S}
    (hinj : Function.Injective fun n => apow a n a) (ha : {a} ∈ D) (hb : {b} ∈ D) {A T : D}
    (hA : (A : Set S) = {a, a * a})
    (hT : (T : Set S) = {apow a 1 b, apow a 2 b, apow a 3 b, apow a 4 b}) :
    (sol A T).encard = 2 := by
  have hm : ∀ n, {apow a n b} ∈ D := singleton_apow_mem ha hb
  have hX₁ : ({apow a 0 b, apow a 2 b} : Set S) ∈ D := pair_mem hD (hm 0) (hm 2)
  have hX₂ : ({apow a 0 b, apow a 1 b, apow a 2 b} : Set S) ∈ D := by
    rw [Set.insert_eq]
    exact hD.union_mem _ (hm 0) _ (pair_mem hD (hm 1) (hm 2))
  have hb' := apow_injective hinj b
  rw [Set.encard_eq_two]
  refine ⟨⟨_, hX₁⟩, ⟨_, hX₂⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fun q : D => apow a 1 b ∈ (q : Set S)) h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, eq_iff_iff,
      iff_true] at this
    rcases this with e | e
    · exact absurd (hb' e) (by omega)
    · exact absurd (hb' e) (by omega)
  · ext X
    simp only [sol, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← Subtype.coe_inj, MulMemClass.coe_mul, hA, hT, mul_eq_iff hb', Subtype.ext_iff,
      Subtype.ext_iff]

/-! ### Proposition 2.3 -/

/-- Proposition 2.3 "⇒" 的核心：若 `a` 无限阶、`{a} ∈ D`，则每个单点集 `{y} ∈ D` 满足
条件 (6)，取 `A = {a, a²}`。 -/
theorem cond6_of_injective (hD : IsHereditaryUnionClosed D) {X : D} {a y : S}
    (hX : (X : Set S) = {y}) (ha : {a} ∈ D) (hinj : Function.Injective fun n => apow a n a) :
    Cond6 X := by
  have hy : {y} ∈ D := hX ▸ X.property
  have hm : ∀ n, {apow a n a} ∈ D := singleton_apow_mem ha ha
  have hAD : ({a, a * a} : Set S) ∈ D := pair_mem hD ha (hm 1)
  let A : D := ⟨{a, a * a}, hAD⟩
  have hAval : (A : Set S) = {a, a * a} := rfl
  have ex1 : ∀ m, apow a m a * a = apow a (m + 1) a := fun m => by
    rw [apow_mul, show a * a = apow a 1 a from rfl, ← apow_add]
  have ex2 : ∀ m, apow a m a * (a * a) = apow a (m + 2) a := fun m => by
    rw [apow_mul, show a * (a * a) = apow a 2 a from rfl, ← apow_add]
  -- `{a, a²}² = {a², a³, a⁴}`
  have hA2 : ((A * A : D) : Set S) = {apow a 1 a, apow a 2 a, apow a 3 a} := by
    rw [MulMemClass.coe_mul, hAval]
    ext t
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    have e10 : a * a * a = apow a 2 a := by simp only [mul_assoc]; rfl
    have e11 : a * a * (a * a) = apow a 3 a := by simp only [mul_assoc]; rfl
    constructor
    · rintro ⟨s, (rfl | rfl), u, (rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl e10)
      · exact Or.inr (Or.inr e11)
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, Or.inl rfl, a, Or.inl rfl, rfl⟩
      · exact ⟨a, Or.inl rfl, a * a, Or.inr rfl, rfl⟩
      · exact ⟨a * a, Or.inr rfl, a * a, Or.inr rfl, e11⟩
  -- `{a^(k+1), a^(k+2), a^(k+3)} {a, a²} = {a^(k+2), …, a^(k+5)}`
  have hmulA : ∀ k : ℕ, ({apow a k a, apow a (k + 1) a, apow a (k + 2) a} : Set S) * {a, a * a}
      = {apow a (k + 1) a, apow a (k + 2) a, apow a (k + 3) a, apow a (k + 4) a} := by
    intro k
    ext t
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, (rfl | rfl | rfl), u, (rfl | rfl), rfl⟩ <;> simp [ex1, ex2, add_assoc]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨apow a k a, Or.inl rfl, a, Or.inl rfl, ex1 k⟩
      · exact ⟨apow a (k + 1) a, Or.inr (Or.inl rfl), a, Or.inl rfl, ex1 (k + 1)⟩
      · exact ⟨apow a (k + 2) a, Or.inr (Or.inr rfl), a, Or.inl rfl, ex1 (k + 2)⟩
      · exact ⟨apow a (k + 2) a, Or.inr (Or.inr rfl), a * a, Or.inr rfl, ex2 (k + 2)⟩
  have hA3 : ((A * A * A : D) : Set S) = {apow a 2 a, apow a 3 a, apow a 4 a, apow a 5 a} := by
    rw [MulMemClass.coe_mul, hA2, hAval]
    exact hmulA 1
  have hb₂ : {apow a 1 a * y} ∈ D := by
    rw [← Set.singleton_mul_singleton]; exact D.mul_mem (hm 1) hy
  refine ⟨A, ?_, ?_⟩
  · refine encard_sol_eq_two hD hinj ha (hm 1) hAval ?_
    rw [hA3]
    simp only [← apow_add, Nat.reduceAdd]
  · refine encard_sol_eq_two hD hinj ha hb₂ hAval ?_
    rw [MulMemClass.coe_mul, hA3, hX, Set.mul_singleton]
    simp only [Set.image_insert_eq, Set.image_singleton, ← apow_mul, ← apow_add, Nat.reduceAdd]

/-- 满足条件 (6) 的 `C ∈ D` 是单点集（Proposition 2.3 "⇐"，由 Lemma 2.1 得到）。 -/
theorem eq_singleton_of_cond6 (hD : IsHereditaryUnionClosed D) {C : D} (h : Cond6 C) :
    ∃ y, (C : Set S) = {y} := by
  obtain ⟨A, h1, h2⟩ := h
  rcases (hD.nonempty _ C.property).exists_eq_singleton_or_nontrivial with hs | hnt
  · exact hs
  · obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := hnt
    have := lemma_2_1 hD (A := A) (B := A * A * A) (C := C) (by rw [h1]; norm_num) hc₁ hc₂ hc
    rw [h2] at this
    norm_num at this

/-- **Proposition 2.3.** 设 `S` 为消去半群，`D` 是 `P(S)` 的遗传、并封闭子半群，`a ∈ S`
无限阶且 `{a} ∈ D`（论文假设 `S` 有无限阶元，并在使用时默认 `S = ⋃ D`）。则 `Y ∈ D` 是
单点集当且仅当存在 `A ∈ D` 使 `N_D(A, A³) = N_D(A, A³Y) = 2`。 -/
theorem prop_2_3 (hD : IsHereditaryUnionClosed D) {a : S} (ha : {a} ∈ D)
    (hinj : Function.Injective fun n => apow a n a) (Y : D) :
    (∃ y, (Y : Set S) = {y}) ↔ Cond6 Y := by
  constructor
  · rintro ⟨y, hy⟩
    exact cond6_of_injective hD hy ha hinj
  · exact eq_singleton_of_cond6 hD

/-! ### 可逆元（Proposition 3.1 的论证） -/

/-- 遗传子半群中的可逆元是单点集（只用到右消去律）。 -/
theorem eq_singleton_of_isUnitLike (hD : IsHereditaryUnionClosed D) {X : D}
    (h : IsUnitLike X) : ∃ y, (X : Set S) = {y} := by
  obtain ⟨I, hI, Y, hXY, -⟩ := h
  have hsing : ∀ e ∈ (I : Set S), ({e} : Set S) ∈ D := fun e he =>
    hD.subset_mem _ I.property _ (Set.singleton_nonempty e) (Set.singleton_subset_iff.2 he)
  -- `I` 至多一个元素
  have hIsub : ∀ e ∈ (I : Set S), ∀ e' ∈ (I : Set S), e = e' := by
    intro e he e' he'
    have h1 : (I : Set S) * {e'} = {e'} := by
      simpa using congrArg Subtype.val (hI ⟨{e'}, hsing e' he'⟩).1
    have h2 : ({e} : Set S) * I = {e} := by
      simpa using congrArg Subtype.val (hI ⟨{e}, hsing e he⟩).2
    have a1 : e * e' ∈ ({e'} : Set S) := h1 ▸ Set.mul_mem_mul he (Set.mem_singleton e')
    have a2 : e * e' ∈ ({e} : Set S) := h2 ▸ Set.mul_mem_mul (Set.mem_singleton e) he'
    exact (Set.mem_singleton_iff.1 a2).symm.trans (Set.mem_singleton_iff.1 a1)
  obtain ⟨x, hx⟩ := hD.nonempty _ X.property
  refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun x' hx' => ?_⟩⟩
  obtain ⟨y, hy⟩ := hD.nonempty _ Y.property
  have hXY' : (X : Set S) * Y = I := by simpa using congrArg Subtype.val hXY
  have m1 : x' * y ∈ (I : Set S) := hXY' ▸ Set.mul_mem_mul hx' hy
  have m2 : x * y ∈ (I : Set S) := hXY' ▸ Set.mul_mem_mul hx hy
  exact mul_right_cancel (hIsub _ m1 _ m2)

/-- 若 `x` 有限阶且 `{x} ∈ D`，则 `{x}` 是 `D` 的可逆元：`x` 的某个幂 `e` 是单位元，
`{e}` 是 `D` 的单位元。 -/
theorem isUnitLike_of_not_injective {X : D} {x : S} (hX : (X : Set S) = {x})
    (h : ¬ Function.Injective fun n => apow x n x) : IsUnitLike X := by
  have hx : {x} ∈ D := hX ▸ X.property
  have hm : ∀ n, {apow x n x} ∈ D := singleton_apow_mem hx hx
  obtain ⟨k, j, hid, h1, h2⟩ := exists_identity_of_not_injective h
  refine ⟨⟨{apow x k x}, hm k⟩, fun Z => ⟨?_, ?_⟩, ⟨{apow x j x}, hm j⟩, ?_, ?_⟩
  · apply Subtype.ext
    simp only [MulMemClass.coe_mul]
    ext t
    simp [(hid _).1]
  · apply Subtype.ext
    simp only [MulMemClass.coe_mul]
    ext t
    simp [(hid _).2]
  · apply Subtype.ext
    simp only [MulMemClass.coe_mul, hX, Set.singleton_mul_singleton, h1]
  · apply Subtype.ext
    simp only [MulMemClass.coe_mul, hX, Set.singleton_mul_singleton, h2]

end Cancel

/-! ### Proposition 3.1 -/

section Prop31

variable {S : Type*} [Semigroup S]

/-- **Proposition 3.1.** 设 `D` 是 `P(S)` 的遗传子半群，`⋃ D = S`，且 `D` 有单位元 `I`。
则 `I = {e}`，`e` 是 `S` 的单位元；`D` 的可逆元恰是 `S` 的可逆元构成的单点集。
（不需要消去律。） -/
theorem prop_3_1 {D : Subsemigroup (Set S)} (hne : ∀ X ∈ D, X.Nonempty)
    (hher : ∀ X ∈ D, ∀ Y : Set S, Y.Nonempty → Y ⊆ X → Y ∈ D) (hcov : ∀ s : S, ∃ X ∈ D, s ∈ X)
    {I : D} (hI : ∀ Z : D, I * Z = Z ∧ Z * I = Z) :
    ∃ e : S, (I : Set S) = {e} ∧ (∀ s, e * s = s ∧ s * e = s) ∧
      ∀ X : D, (∃ Y : D, X * Y = I ∧ Y * X = I) ↔
        ∃ u : S, (X : Set S) = {u} ∧ ∃ v, u * v = e ∧ v * u = e := by
  have hsing : ∀ s : S, ({s} : Set S) ∈ D := fun s => by
    obtain ⟨X, hX, hs⟩ := hcov s
    exact hher X hX _ (Set.singleton_nonempty s) (Set.singleton_subset_iff.2 hs)
  obtain ⟨e, he⟩ := hne _ I.property
  have hid : ∀ e' ∈ (I : Set S), ∀ s, e' * s = s ∧ s * e' = s := by
    intro e' he' s
    have h1 : (I : Set S) * {s} = {s} := by
      simpa using congrArg Subtype.val (hI ⟨{s}, hsing s⟩).1
    have h2 : ({s} : Set S) * I = {s} := by
      simpa using congrArg Subtype.val (hI ⟨{s}, hsing s⟩).2
    exact ⟨Set.mem_singleton_iff.1 (h1 ▸ Set.mul_mem_mul he' (Set.mem_singleton s)),
      Set.mem_singleton_iff.1 (h2 ▸ Set.mul_mem_mul (Set.mem_singleton s) he')⟩
  have hIe : (I : Set S) = {e} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨he, fun e' he' => ?_⟩
    rw [← (hid e he e').1, (hid e' he' e).2]
  refine ⟨e, hIe, hid e he, fun X => ⟨?_, ?_⟩⟩
  · rintro ⟨Y, hXY, hYX⟩
    have hXY' : (X : Set S) * Y = {e} := by rw [← hIe]; simpa using congrArg Subtype.val hXY
    have hYX' : (Y : Set S) * X = {e} := by rw [← hIe]; simpa using congrArg Subtype.val hYX
    obtain ⟨x, hx⟩ := hne _ X.property
    obtain ⟨y, hy⟩ := hne _ Y.property
    have hxy : ∀ x' ∈ (X : Set S), x' * y = e := fun x' hx' =>
      Set.mem_singleton_iff.1 (hXY' ▸ Set.mul_mem_mul hx' hy)
    have hyx : ∀ x' ∈ (X : Set S), y * x' = e := fun x' hx' =>
      Set.mem_singleton_iff.1 (hYX' ▸ Set.mul_mem_mul hy hx')
    refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun x' hx' => ?_⟩, y, hxy x hx, hyx x hx⟩
    -- 逆元唯一：`x' = x' e = x' (y x) = (x' y) x = e x = x`
    calc x' = x' * e := ((hid e he x').2).symm
      _ = x' * (y * x) := by rw [hyx x hx]
      _ = (x' * y) * x := (mul_assoc _ _ _).symm
      _ = x := by rw [hxy x' hx', (hid e he x).1]
  · rintro ⟨u, hu, v, huv, hvu⟩
    refine ⟨⟨{v}, hsing v⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · simp only [MulMemClass.coe_mul, hu, Set.singleton_mul_singleton, huv, hIe]
    · simp only [MulMemClass.coe_mul, hu, Set.singleton_mul_singleton, hvu, hIe]

end Prop31

/-! ### Theorem 3.2 与 Corollary 3.3 -/

section Main

variable {H K : Type*} [Semigroup H] [Semigroup K] [IsCancelMul H] [IsCancelMul K]
  {D : Subsemigroup (Set H)} {E : Subsemigroup (Set K)}

/-- **Theorem 3.2.** 设 `H`、`K` 为消去半群，`D`、`E` 分别是 `P(H)`、`P(K)` 的遗传、
并封闭子半群。则任一同构 `Φ : D ≃* E` 把单点集映成单点集。 -/
theorem theorem_3_2 (hD : IsHereditaryUnionClosed D) (hE : IsHereditaryUnionClosed E)
    (Φ : D ≃* E) (X : D) (hX : ∃ x, (X : Set H) = {x}) : ∃ y, (Φ X : Set K) = {y} := by
  obtain ⟨x, hx⟩ := hX
  by_cases hinj : Function.Injective fun n => apow x n x
  · have hx' : {x} ∈ D := hx ▸ X.property
    exact eq_singleton_of_cond6 hE ((cond6_of_injective hD hx hx' hinj).map Φ)
  · exact eq_singleton_of_isUnitLike hE ((isUnitLike_of_not_injective hx hinj).map Φ)

/-- Theorem 3.2 的双向形式：`Φ` 在单点集与单点集之间建立双射。 -/
theorem theorem_3_2_iff (hD : IsHereditaryUnionClosed D) (hE : IsHereditaryUnionClosed E)
    (Φ : D ≃* E) (X : D) : (∃ x, (X : Set H) = {x}) ↔ ∃ y, (Φ X : Set K) = {y} := by
  refine ⟨theorem_3_2 hD hE Φ X, fun h => ?_⟩
  have := theorem_3_2 hE hD Φ.symm (Φ X) h
  rwa [MulEquiv.symm_apply_apply] at this

/-- 若 `D`、`E` 含所有单点集，则任一同构 `D ≃* E` 在单点集上由某个同构 `H ≃* K` 诱导。 -/
theorem exists_mulEquiv (hD : IsHereditaryUnionClosed D) (hE : IsHereditaryUnionClosed E)
    (hDs : ∀ x : H, ({x} : Set H) ∈ D) (hEs : ∀ y : K, ({y} : Set K) ∈ E) (Φ : D ≃* E) :
    ∃ f : H ≃* K, ∀ x : H, ((Φ ⟨{x}, hDs x⟩ : E) : Set K) = {f x} := by
  have hf : ∀ x : H, ∃ y, ((Φ ⟨{x}, hDs x⟩ : E) : Set K) = {y} := fun x =>
    theorem_3_2 hD hE Φ _ ⟨x, rfl⟩
  have hg : ∀ y : K, ∃ x, ((Φ.symm ⟨{y}, hEs y⟩ : D) : Set H) = {x} := fun y =>
    theorem_3_2 hE hD Φ.symm _ ⟨y, rfl⟩
  choose f hf using hf
  choose g hg using hg
  have hg' : ∀ y, Φ.symm ⟨{y}, hEs y⟩ = ⟨{g y}, hDs (g y)⟩ := fun y => Subtype.ext (hg y)
  have hf' : ∀ x, Φ ⟨{x}, hDs x⟩ = ⟨{f x}, hEs (f x)⟩ := fun x => Subtype.ext (hf x)
  have fg : ∀ y, f (g y) = y := by
    intro y
    have := congrArg Φ (hg' y)
    rw [MulEquiv.apply_symm_apply, hf'] at this
    exact (Set.singleton_eq_singleton_iff.1 (congrArg Subtype.val this)).symm
  have gf : ∀ x, g (f x) = x := by
    intro x
    have := congrArg Φ.symm (hf' x)
    rw [MulEquiv.symm_apply_apply, hg'] at this
    exact (Set.singleton_eq_singleton_iff.1 (congrArg Subtype.val this)).symm
  refine ⟨{ toFun := f, invFun := g, left_inv := gf, right_inv := fg, map_mul' := ?_ }, hf⟩
  intro x x'
  have hmul : (⟨{x * x'}, hDs _⟩ : D) = ⟨{x}, hDs x⟩ * ⟨{x'}, hDs x'⟩ :=
    Subtype.ext (by simp)
  have := congrArg Subtype.val (congrArg Φ hmul)
  rw [map_mul, MulMemClass.coe_mul, hf, hf, hf, Set.singleton_mul_singleton] at this
  exact Set.singleton_eq_singleton_iff.1 this

theorem isHereditaryUnionClosed_large (S : Type*) [Semigroup S] :
    IsHereditaryUnionClosed (large S) where
  nonempty := fun _ h => h
  union_mem := fun _ hX _ _ => Set.Nonempty.mono Set.subset_union_left hX
  subset_mem := fun _ _ _ hY _ => hY

theorem isHereditaryUnionClosed_finitary (S : Type*) [Semigroup S] :
    IsHereditaryUnionClosed (finitary S) where
  nonempty := fun _ h => h.1
  union_mem := fun _ hX _ hY => ⟨Set.Nonempty.mono Set.subset_union_left hX.1, hX.2.union hY.2⟩
  subset_mem := fun _ hX _ hY hYX => ⟨hY, hX.2.subset hYX⟩

/-- **Corollary 3.3（大幂半群）.** 消去半群 `H`、`K` 的任一同构 `P(H) ≃* P(K)` 在单点集上
由某个同构 `H ≃* K` 诱导；特别地 `H ≅ K`。 -/
theorem cor_3_3_large (Φ : large H ≃* large K) :
    ∃ f : H ≃* K, ∀ x : H,
      ((Φ ⟨{x}, Set.singleton_nonempty x⟩ : large K) : Set K) = {f x} :=
  exists_mulEquiv (isHereditaryUnionClosed_large H) (isHereditaryUnionClosed_large K)
    (fun x => Set.singleton_nonempty x) (fun y => Set.singleton_nonempty y) Φ

/-- **Corollary 3.3（有限幂半群）.** 同上，对 `P_fin`。 -/
theorem cor_3_3_finitary (Φ : finitary H ≃* finitary K) :
    ∃ f : H ≃* K, ∀ x : H,
      ((Φ ⟨{x}, Set.singleton_nonempty x, Set.finite_singleton x⟩ : finitary K) : Set K) =
        {f x} :=
  exists_mulEquiv (isHereditaryUnionClosed_finitary H) (isHereditaryUnionClosed_finitary K)
    (fun x => ⟨Set.singleton_nonempty x, Set.finite_singleton x⟩)
    (fun y => ⟨Set.singleton_nonempty y, Set.finite_singleton y⟩) Φ

/-- 消去半群类是"globally determined"的：`P(H) ≅ P(K)` 推出 `H ≅ K`。 -/
theorem globally_determined (h : Nonempty (large H ≃* large K)) : Nonempty (H ≃* K) :=
  let ⟨Φ⟩ := h
  ⟨(cor_3_3_large Φ).choose⟩

end Main

/-! ## v2：Proposition 2.2 的一般形式 -/

section Prop22

variable {S : Type*} [Semigroup S] [IsCancelMul S] {D : Subsemigroup (Set S)}

/-- **Proposition 2.2 (v2)，式 (1).** 设 `S` 为消去半群，`D` 是 `P(S)` 的遗传、并封闭子半群。
若 `N_D(A, B) ≥ 2`，则对任意 `C ∈ D` 有 `N_D(A, BC) ≥ |C| + 1`（`|C|` 可以是无穷）。 -/
theorem prop_2_2 (hD : IsHereditaryUnionClosed D) {A B : D} (hAB : 1 < (sol A B).encard)
    (C : D) : (C : Set S).encard + 1 ≤ (sol A (B * C)).encard := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := Set.one_lt_encard_iff.1 hAB
  have hX' : (A : Set S) * X = B := by simpa using congrArg Subtype.val (show A * X = B from hX)
  have hY' : (A : Set S) * Y = B := by simpa using congrArg Subtype.val (show A * Y = B from hY)
  set W : Set S := (X : Set S) ∪ Y with hW_def
  have hWD : W ∈ D := hD.union_mem _ X.property _ Y.property
  have hW : (A : Set S) * W = B := by rw [hW_def, Set.mul_union, hX', hY', Set.union_self]
  obtain ⟨Z, hZ, hZW, y, hyW, hyZ, hZD⟩ :
      ∃ Z : Set S, (A : Set S) * Z = B ∧ Z ⊆ W ∧ ∃ y ∈ W, y ∉ Z ∧ Z ∈ D := by
    by_cases h : (Y : Set S) ⊆ X
    · have : ¬ (X : Set S) ⊆ Y := fun h' => hXY (Subtype.ext (Set.Subset.antisymm h' h))
      obtain ⟨y, hyX, hyY⟩ := Set.not_subset.1 this
      exact ⟨Y, hY', Set.subset_union_right, y, Or.inl hyX, hyY, Y.property⟩
    · obtain ⟨y, hyY, hyX⟩ := Set.not_subset.1 h
      exact ⟨X, hX', Set.subset_union_left, y, Or.inr hyY, hyX, X.property⟩
  obtain ⟨z, hz⟩ := hD.nonempty _ hZD
  have hQD : W * (C : Set S) ∈ D := D.mul_mem hWD C.property
  have hQc : ∀ c ∈ (C : Set S), (W * (C : Set S)) \ {y * c} ∈ D := by
    intro c hc
    refine hD.subset_mem _ hQD _ ⟨z * c, Set.mul_mem_mul (hZW hz) hc, ?_⟩ Set.sdiff_subset
    intro h
    have hzy : z = y := mul_right_cancel (Set.mem_singleton_iff.1 h)
    exact hyZ (hzy ▸ hz)
  let q₀ : D := ⟨W * (C : Set S), hQD⟩
  classical
  let f : S → D := fun c =>
    if hc : c ∈ (C : Set S) then ⟨(W * (C : Set S)) \ {y * c}, hQc c hc⟩ else q₀
  have hf : ∀ c (hc : c ∈ (C : Set S)), f c = ⟨(W * (C : Set S)) \ {y * c}, hQc c hc⟩ :=
    fun c hc => by simp [f, hc]
  have hfinj : Set.InjOn f (C : Set S) := by
    intro c₁ hc₁ c₂ hc₂ h
    by_contra hc
    have hyc : y * c₁ ≠ y * c₂ := fun h' => hc (mul_left_cancel h')
    have := congrArg (fun q : D => y * c₂ ∈ (q : Set S)) h
    simp only [hf c₁ hc₁, hf c₂ hc₂, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
      and_false, eq_iff_iff, iff_false] at this
    exact this ⟨Set.mul_mem_mul hyW hc₂, hyc.symm⟩
  have hq₀ : q₀ ∉ f '' (C : Set S) := by
    rintro ⟨c, hc, h⟩
    have := congrArg (fun q : D => y * c ∈ (q : Set S)) h
    simp only [hf c hc, q₀, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
      and_false, eq_iff_iff, false_iff] at this
    exact this (Set.mul_mem_mul hyW hc)
  have hsub : insert q₀ (f '' (C : Set S)) ⊆ sol A (B * C) := by
    rintro q (rfl | ⟨c, hc, rfl⟩)
    · change A * q₀ = B * C
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, q₀]
      rw [← mul_assoc, hW]
    · change A * f c = B * C
      rw [hf c hc]
      apply Subtype.ext
      simp only [MulMemClass.coe_mul]
      exact mul_diff_singleton_eq hW hZ hZW hyW hyZ hc
  calc (C : Set S).encard + 1 = (insert q₀ (f '' (C : Set S))).encard := by
        rw [Set.encard_insert_of_notMem hq₀, hfinj.encard_image]
    _ ≤ _ := Set.encard_le_encard hsub

/-- Proposition 2.2 末句中**成立**的方向：`N_D(A, B) ≥ 2` 且 `N_D(A, BC) ≤ 2` 时 `C` 是
单点集（Lemma 3.1 只用到这个方向）。 -/
theorem prop_2_2_eq_singleton (hD : IsHereditaryUnionClosed D) {A B C : D}
    (hAB : 1 < (sol A B).encard) (hABC : (sol A (B * C)).encard ≤ 2) :
    ∃ c, (C : Set S) = {c} := by
  rcases (hD.nonempty _ C.property).exists_eq_singleton_or_nontrivial with hs | hnt
  · exact hs
  · obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := hnt
    have := lemma_2_1 hD hAB hc₁ hc₂ hc
    exact absurd (lt_of_lt_of_le this hABC) (lt_irrefl _)

end Prop22

/-- v2 的 Proposition 2.2 末句写的是"`C` 是单点集**当且仅当** `N_D(A, BC) = 2`"。
"仅当"方向不成立：取 `S = (ℤ, +)`（写成乘法 `Multiplicative ℤ`）、`D = P_fin(ℤ)`、
`A = {0, 1}`、`B = {0, 1, 2, 3, 4}`、`C = {0}`，则 `A + Z = B` 有三个解
`{0, 1, 3}`、`{0, 2, 3}`、`{0, 1, 2, 3}`，所以 `N_D(A, B) ≥ 2`、`C` 是单点集，
但 `N_D(A, B + C) ≥ 3 ≠ 2`。 -/
theorem prop_2_2_converse_counterexample :
    ∃ A B C : finitary (Multiplicative ℤ), 1 < (sol A B).encard ∧
      (∃ c, (C : Set (Multiplicative ℤ)) = {c}) ∧ (sol A (B * C)).encard ≠ 2 := by
  let o : ℤ → Multiplicative ℤ := Multiplicative.ofAdd
  let mk : Finset (Multiplicative ℤ) → finitary (Multiplicative ℤ) := fun s =>
    if h : s.Nonempty then ⟨(s : Set _), Finset.coe_nonempty.2 h, s.finite_toSet⟩
    else ⟨{1}, Set.singleton_nonempty _, Set.finite_singleton _⟩
  have hmk : ∀ s : Finset (Multiplicative ℤ), s.Nonempty →
      ((mk s : finitary _) : Set (Multiplicative ℤ)) = (s : Set _) := fun s h => by
    simp [mk, h]
  have hmul : ∀ s t : Finset (Multiplicative ℤ), s.Nonempty → t.Nonempty →
      mk s * mk t = mk (s * t) := fun s t hs ht => by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, hmk s hs, hmk t ht, hmk _ (hs.mul ht), Finset.coe_mul]
  have hinj : ∀ s t : Finset (Multiplicative ℤ), s.Nonempty → t.Nonempty → mk s = mk t →
      s = t := fun s t hs ht h => by
    have := congrArg Subtype.val h
    simp only [hmk s hs, hmk t ht, Finset.coe_inj] at this
    exact this
  let sA : Finset (Multiplicative ℤ) := {o 0, o 1}
  let sB : Finset (Multiplicative ℤ) := {o 0, o 1, o 2, o 3, o 4}
  let sC : Finset (Multiplicative ℤ) := {o 0}
  let z₁ : Finset (Multiplicative ℤ) := {o 0, o 1, o 3}
  let z₂ : Finset (Multiplicative ℤ) := {o 0, o 2, o 3}
  let z₃ : Finset (Multiplicative ℤ) := {o 0, o 1, o 2, o 3}
  have nA : sA.Nonempty := ⟨o 0, by decide⟩
  have nB : sB.Nonempty := ⟨o 0, by decide⟩
  have nC : sC.Nonempty := ⟨o 0, by decide⟩
  have n₁ : z₁.Nonempty := ⟨o 0, by decide⟩
  have n₂ : z₂.Nonempty := ⟨o 0, by decide⟩
  have n₃ : z₃.Nonempty := ⟨o 0, by decide⟩
  have hBC : mk sB * mk sC = mk sB := by rw [hmul _ _ nB nC]; exact congrArg mk (by decide)
  have h₁ : mk sA * mk z₁ = mk sB := by rw [hmul _ _ nA n₁]; exact congrArg mk (by decide)
  have h₂ : mk sA * mk z₂ = mk sB := by rw [hmul _ _ nA n₂]; exact congrArg mk (by decide)
  have h₃ : mk sA * mk z₃ = mk sB := by rw [hmul _ _ nA n₃]; exact congrArg mk (by decide)
  have d₁₂ : mk z₁ ≠ mk z₂ := fun h => absurd (hinj _ _ n₁ n₂ h) (by decide)
  have d₁₃ : mk z₁ ≠ mk z₃ := fun h => absurd (hinj _ _ n₁ n₃ h) (by decide)
  have d₂₃ : mk z₂ ≠ mk z₃ := fun h => absurd (hinj _ _ n₂ n₃ h) (by decide)
  have three : 2 < (sol (mk sA) (mk sB)).encard := by
    have hsub : ({mk z₁, mk z₂, mk z₃} : Set _) ⊆ sol (mk sA) (mk sB) := by
      rintro q (rfl | rfl | rfl)
      · exact h₁
      · exact h₂
      · exact h₃
    calc (2 : ℕ∞) < 3 := by norm_num
      _ = _ := (Set.encard_eq_three.2 ⟨_, _, _, d₁₂, d₁₃, d₂₃, rfl⟩).symm
      _ ≤ _ := Set.encard_le_encard hsub
  refine ⟨mk sA, mk sB, mk sC, lt_trans (by norm_num) three, ⟨o 0, ?_⟩, ?_⟩
  · rw [hmk _ nC]; simp [sC]
  · rw [hBC]
    exact ne_of_gt three

/-! ## v2：Lemma 3.1、Theorem 3.2、Corollary 3.3（只需一边可消去） -/

section Lemma31Aux

variable {M N : Type*} [Mul M] [Mul N]

/-- 式 (7) 的条件：存在 `Q, R` 使 `N(Q, R) ≥ 2` 且 `N(Q, RC) ≤ 2`。 -/
def Cond7 (C : M) : Prop :=
  ∃ Q R : M, 1 < (sol Q R).encard ∧ (sol Q (R * C)).encard ≤ 2

theorem Cond7.map (Φ : M ≃* N) {C : M} (h : Cond7 C) : Cond7 (Φ C) := by
  obtain ⟨Q, R, h1, h2⟩ := h
  refine ⟨Φ Q, Φ R, ?_, ?_⟩
  · rw [encard_sol_map]; exact h1
  · rw [← map_mul, encard_sol_map]; exact h2

theorem isLeftRegular_map (Φ : M ≃* N) {X : M} (h : IsLeftRegular X) : IsLeftRegular (Φ X) := by
  intro Y Z hYZ
  have h' : X * Φ.symm Y = X * Φ.symm Z := by
    apply Φ.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact hYZ
  simpa using congrArg Φ (h h')

theorem isRightRegular_map (Φ : M ≃* N) {X : M} (h : IsRightRegular X) :
    IsRightRegular (Φ X) := by
  intro Y Z hYZ
  have h' : Φ.symm Y * X = Φ.symm Z * X := by
    apply Φ.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact hYZ
  simpa using congrArg Φ (h h')

end Lemma31Aux

section SetAux

variable {S : Type*} [Semigroup S] {D : Subsemigroup (Set S)}

/-- 覆盖（`⋃ D = S`）且遗传时，`D` 含所有单点集。 -/
theorem singleton_mem_of_covering (hD : IsHereditaryUnionClosed D)
    (hcov : ∀ x : S, ∃ X ∈ D, x ∈ X) (x : S) : ({x} : Set S) ∈ D := by
  obtain ⟨X, hX, hx⟩ := hcov x
  exact hD.subset_mem X hX _ (Set.singleton_nonempty x) (Set.singleton_subset_iff.2 hx)

theorem insert_mem (hD : IsHereditaryUnionClosed D) {x : S} {X : Set S} (hx : {x} ∈ D)
    (hX : X ∈ D) : insert x X ∈ D := by
  rw [Set.insert_eq]
  exact hD.union_mem _ hx _ hX

/-- 有限阶元的某个幂是幂等元（任意半群，不需要消去律）。 -/
theorem exists_idempotent_apow {x : S} (h : ¬ Function.Injective fun n => apow x n x) :
    ∃ k, apow x k x * apow x k x = apow x k x := by
  have : ∃ m n, m < n ∧ apow x m x = apow x n x := by
    by_contra hne
    push Not at hne
    apply h
    intro m n hmn
    simp only at hmn
    by_contra h'
    rcases lt_or_gt_of_ne h' with h'' | h''
    · exact hne m n h'' hmn
    · exact hne n m h'' hmn.symm
  obtain ⟨m, n, hmn, hpow⟩ := this
  obtain ⟨p, rfl⟩ : ∃ p, n = m + (p + 1) := ⟨n - m - 1, by omega⟩
  -- `i ≥ m` 时 `x^(i+1+p+1) = x^(i+1)`
  have hper : ∀ i, apow x (i + m + (p + 1)) x = apow x (i + m) x := by
    intro i
    rw [Nat.add_assoc, apow_add, ← hpow, ← apow_add]
  have hper' : ∀ t i, apow x (i + m + t * (p + 1)) x = apow x (i + m) x := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      rw [show i + m + (t + 1) * (p + 1) = (i + m + t * (p + 1)) + (p + 1) by ring,
        show i + m + t * (p + 1) = (i + t * (p + 1)) + m by ring, hper, ← ih i]
      congr 1
      ring
  refine ⟨(m + 1) * (p + 1) - 1, ?_⟩
  have hk : (m + 1) * (p + 1) - 1 = ((m + 1) * (p + 1) - 1 - m) + m := by
    have : m + 1 ≤ (m + 1) * (p + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [apow_mul_apow]
  have : (m + 1) * (p + 1) - 1 + ((m + 1) * (p + 1) - 1) + 1 =
      ((m + 1) * (p + 1) - 1 - m) + m + (m + 1) * (p + 1) := by
    have : m + 1 ≤ (m + 1) * (p + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [this, hper' (m + 1), ← hk]

/-- `X ∪ aX = {b, ab, a²b, a³b}`（`n ↦ aⁿ b` 单射）恰有两个解 `{b, a²b}`、`{b, ab, a²b}`。
这是 Proposition 2.3 中 `n − m = 3` 的情形，不需要消去律。 -/
theorem union_mul_eq_iff {a b : S} (hinj : Function.Injective fun n => apow a n b) (X : Set S) :
    X ∪ {a} * X = {apow a 0 b, apow a 1 b, apow a 2 b, apow a 3 b} ↔
      X = {apow a 0 b, apow a 2 b} ∨ X = {apow a 0 b, apow a 1 b, apow a 2 b} := by
  have hf : ∀ {m n : ℕ}, apow a m b = apow a n b → m = n := fun h => hinj h
  have hs : ∀ n, a * apow a n b = apow a (n + 1) b := fun n => rfl
  constructor
  · intro h
    have hmem : ∀ t, (t ∈ X ∨ ∃ x ∈ X, a * x = t) ↔
        t = apow a 0 b ∨ t = apow a 1 b ∨ t = apow a 2 b ∨ t = apow a 3 b := by
      intro t
      have := congrArg (t ∈ ·) h
      simp only [Set.mem_union, Set.mem_mul, Set.mem_singleton_iff, exists_eq_left,
        Set.mem_insert_iff, eq_iff_iff] at this
      exact this
    have hX : ∀ x ∈ X, x = apow a 0 b ∨ x = apow a 1 b ∨ x = apow a 2 b ∨ x = apow a 3 b :=
      fun x hx => (hmem x).1 (Or.inl hx)
    have h3 : apow a 3 b ∉ X := by
      intro hx
      rcases (hmem _).1 (Or.inr ⟨_, hx, rfl⟩) with e | e | e | e <;>
        (rw [hs] at e; exact absurd (hf e) (by omega))
    have h0 : apow a 0 b ∈ X := by
      rcases (hmem _).2 (Or.inl rfl) with hx | ⟨x, hx, e⟩
      · exact hx
      · rcases hX x hx with e' | e' | e' | e' <;>
          (rw [e', hs] at e; exact absurd (hf e) (by omega))
    have h2 : apow a 2 b ∈ X := by
      rcases (hmem _).2 (Or.inr (Or.inr (Or.inr rfl))) with hx | ⟨x, hx, e⟩
      · exact absurd hx h3
      · rcases hX x hx with e' | e' | e' | e'
        · rw [e', hs] at e; exact absurd (hf e) (by omega)
        · rw [e', hs] at e; exact absurd (hf e) (by omega)
        · exact e' ▸ hx
        · exact absurd (e' ▸ hx) h3
    have hX' : ∀ x ∈ X, x = apow a 0 b ∨ x = apow a 1 b ∨ x = apow a 2 b := fun x hx => by
      rcases hX x hx with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd (e ▸ hx) h3
    by_cases h1X : apow a 1 b ∈ X
    · right
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact hX' x
      · rintro (rfl | rfl | rfl) <;> assumption
    · left
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases hX' x hx with e | e | e
        · exact Or.inl e
        · exact absurd (e ▸ hx) h1X
        · exact Or.inr e
      · rintro (rfl | rfl) <;> assumption
  · rintro (rfl | rfl)
    · ext t
      simp only [Set.mem_union, Set.mem_mul, Set.mem_singleton_iff, exists_eq_left,
        Set.mem_insert_iff]
      constructor
      · rintro ((rfl | rfl) | ⟨x, (rfl | rfl), rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨_, Or.inl rfl, rfl⟩
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨_, Or.inr rfl, rfl⟩
    · ext t
      simp only [Set.mem_union, Set.mem_mul, Set.mem_singleton_iff, exists_eq_left,
        Set.mem_insert_iff]
      constructor
      · rintro ((rfl | rfl | rfl) | ⟨x, (rfl | rfl | rfl), rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr ⟨_, Or.inr (Or.inr rfl), rfl⟩

/-- `e` 幂等时，`X ∪ eX = {r, er}` 的非空解只有 `{r}` 与 `{r, er}`。 -/
theorem union_mul_idem {e r : S} (he : e * e = e) {X : Set S} (hX : X.Nonempty)
    (h : X ∪ {e} * X = {r, e * r}) : X = {r} ∨ X = {r, e * r} := by
  have hsub : X ⊆ {r, e * r} := h ▸ Set.subset_union_left
  have hr : r ∈ X := by
    by_contra hr
    have hmem : r ∈ X ∪ {e} * X := h ▸ Set.mem_insert r _
    rcases hmem with h' | h'
    · exact hr h'
    · obtain ⟨s, hs, x, hx, hex⟩ := Set.mem_mul.1 h'
      rw [Set.mem_singleton_iff] at hs
      subst hs
      rcases Set.mem_insert_iff.1 (hsub hx) with rfl | hx'
      · exact hr hx
      · rw [Set.mem_singleton_iff] at hx'
        subst hx'
        have her : s * r = r := by rw [← hex, ← mul_assoc, he]
        obtain ⟨z, hz⟩ := hX
        rcases Set.mem_insert_iff.1 (hsub hz) with rfl | hz'
        · exact hr hz
        · rw [Set.mem_singleton_iff, her] at hz'
          exact hr (hz' ▸ hz)
  by_cases her : e * r ∈ X
  · right
    exact Set.Subset.antisymm hsub (Set.insert_subset hr (Set.singleton_subset_iff.2 her))
  · left
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.singleton_subset_iff.2 hr)
    rcases Set.mem_insert_iff.1 (hsub hx) with rfl | hx'
    · rfl
    · rw [Set.mem_singleton_iff] at hx'
      exact absurd (hx' ▸ hx) her

theorem union_mul_idem_one {e r : S} : ({r} : Set S) ∪ {e} * {r} = {r, e * r} := by
  rw [Set.singleton_mul_singleton, Set.insert_eq]

theorem union_mul_idem_two {e r : S} (he : e * e = e) :
    ({r, e * r} : Set S) ∪ {e} * {r, e * r} = {r, e * r} := by
  ext t
  simp only [Set.mem_union, Set.mem_mul, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨x, (rfl | rfl), rfl⟩)
    · exact h
    · exact Or.inr rfl
    · exact Or.inr (by rw [← mul_assoc, he])
  · intro h
    exact Or.inl h

end SetAux

section Lemma31

variable {H K : Type*} [Semigroup H] [Semigroup K]
  {D : Subsemigroup (Set H)} {E : Subsemigroup (Set K)}

/-- `{x}` 在 `D` 中左正则（`x` 左可消去时）。 -/
theorem isLeftRegular_singleton [IsLeftCancelMul H] {X : D} {x : H}
    (hX : (X : Set H) = {x}) : IsLeftRegular X := by
  intro Y Z h
  have h' : ({x} : Set H) * Y = {x} * Z := by
    have := congrArg Subtype.val h
    simp only [MulMemClass.coe_mul, hX] at this
    exact this
  rw [Set.singleton_mul, Set.singleton_mul] at h'
  exact Subtype.ext ((Set.image_injective.2 (mul_right_injective x)) h')

theorem isRightRegular_singleton [IsRightCancelMul H] {X : D} {x : H}
    (hX : (X : Set H) = {x}) : IsRightRegular X := by
  intro Y Z h
  have h' : (Y : Set H) * {x} = Z * {x} := by
    have := congrArg Subtype.val h
    simp only [MulMemClass.coe_mul, hX] at this
    exact this
  rw [Set.mul_singleton, Set.mul_singleton] at h'
  exact Subtype.ext ((Set.image_injective.2 (mul_left_injective x)) h')

/-- 方程 `Y ∪ qY = T`（`Y ∈ E`）的解集。 -/
def usol (E : Subsemigroup (Set K)) (q : K) (T : Set K) : Set E :=
  {Y | (Y : Set K) ∪ {q} * Y = T}

/-- 式 (8) 与 `A` 的可消去性：`(A ∪ Aq) Y = A T ⟺ Y ∪ qY = T`。 -/
theorem sol_union_eq_usol (hE : IsHereditaryUnionClosed E) {A : E} (hA : IsLeftRegular A)
    {q : K} (hq : {q} ∈ E) (hQ : (A : Set K) ∪ A * {q} ∈ E) (T : E) :
    sol (⟨(A : Set K) ∪ A * {q}, hQ⟩ : E) (A * T) = usol E q T := by
  ext Y
  have hZ : (Y : Set K) ∪ {q} * Y ∈ E := hE.union_mem _ Y.property _ (E.mul_mem hq Y.property)
  have key : (⟨(A : Set K) ∪ A * {q}, hQ⟩ : E) * Y = A * ⟨_, hZ⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul]
    rw [Set.union_mul, Set.mul_union, mul_assoc]
  simp only [sol, usol, Set.mem_ofPred_eq]
  rw [key]
  constructor
  · intro h
    have := hA h
    exact congrArg Subtype.val this
  · intro h
    exact congrArg (A * ·) (Subtype.ext h)

variable [IsCancelMul H]

/-- 论文 Lemma 3.1 证明的第一段：若 `{v}` 满足式 (7)，则 `Φ⁻¹({v})` 是单点集。 -/
theorem symm_singleton_of_cond7 (hD : IsHereditaryUnionClosed D) (Φ : D ≃* E) {V : E}
    (h : Cond7 V) : ∃ x, ((Φ.symm V : D) : Set H) = {x} :=
  let ⟨_, _, h1, h2⟩ := h.map Φ.symm
  prop_2_2_eq_singleton hD h1 h2

/-- 若 `Φ⁻¹({v})` 是单点集，则 `v` 在 `K` 中可消去。 -/
theorem cancel_of_symm_singleton (Φ : D ≃* E) (hEs : ∀ y : K, ({y} : Set K) ∈ E) {v : K}
    (h : ∃ x, ((Φ.symm ⟨{v}, hEs v⟩ : D) : Set H) = {x}) :
    IsLeftRegular v ∧ IsRightRegular v := by
  obtain ⟨x, hx⟩ := h
  have hL : IsLeftRegular (⟨{v}, hEs v⟩ : E) := by
    have := isLeftRegular_map Φ (isLeftRegular_singleton hx)
    rwa [MulEquiv.apply_symm_apply] at this
  have hR : IsRightRegular (⟨{v}, hEs v⟩ : E) := by
    have := isRightRegular_map Φ (isRightRegular_singleton hx)
    rwa [MulEquiv.apply_symm_apply] at this
  refine ⟨fun y z hyz => ?_, fun y z hyz => ?_⟩
  · have : (⟨{v}, hEs v⟩ : E) * ⟨{y}, hEs y⟩ = ⟨{v}, hEs v⟩ * ⟨{z}, hEs z⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, Set.singleton_mul_singleton]
      exact congrArg _ hyz
    exact Set.singleton_eq_singleton_iff.1 (congrArg Subtype.val (hL this))
  · have : (⟨{y}, hEs y⟩ : E) * ⟨{v}, hEs v⟩ = ⟨{z}, hEs z⟩ * ⟨{v}, hEs v⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, Set.singleton_mul_singleton]
      exact congrArg _ hyz
    exact Set.singleton_eq_singleton_iff.1 (congrArg Subtype.val (hR this))

/-- Lemma 3.1 Case 1：`v` 无限阶时 `{v}` 满足式 (7)。取 `Q = A ∪ Av`、`R = A{v, v², v³, v⁴}`。 -/
theorem cond7_of_injective (hE : IsHereditaryUnionClosed E) (hEs : ∀ y : K, ({y} : Set K) ∈ E)
    {A : E} (hA : IsLeftRegular A) {v : K} (hinj : Function.Injective fun n => apow v n v) :
    Cond7 (⟨{v}, hEs v⟩ : E) := by
  have hm : ∀ n c, ({apow v n c} : Set K) ∈ E := fun n c => hEs _
  have hQ : (A : Set K) ∪ A * {v} ∈ E := hE.union_mem _ A.property _ (E.mul_mem A.property (hEs v))
  -- `T_b = {b, vb, v²b, v³b}` 的解恰有两个
  have count : ∀ b : K, (Function.Injective fun n => apow v n b) →
      ∀ hT : ({apow v 0 b, apow v 1 b, apow v 2 b, apow v 3 b} : Set K) ∈ E,
      (usol E v ((⟨_, hT⟩ : E) : Set K)).encard = 2 := by
    intro b hb hT
    have hY₁ : ({apow v 0 b, apow v 2 b} : Set K) ∈ E := insert_mem hE (hm 0 b) (hm 2 b)
    have hY₂ : ({apow v 0 b, apow v 1 b, apow v 2 b} : Set K) ∈ E :=
      insert_mem hE (hm 0 b) (insert_mem hE (hm 1 b) (hm 2 b))
    have hne : (⟨_, hY₁⟩ : E) ≠ ⟨_, hY₂⟩ := by
      intro h
      have := congrArg (fun q : E => apow v 1 b ∈ (q : Set K)) h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, eq_iff_iff,
        iff_true] at this
      rcases this with e | e <;> exact absurd (hb e) (by omega)
    have : usol E v ((⟨_, hT⟩ : E) : Set K) = {⟨_, hY₁⟩, ⟨_, hY₂⟩} := by
      ext Y
      simp only [usol, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [union_mul_eq_iff hb, Subtype.ext_iff, Subtype.ext_iff]
    rw [this, Set.encard_pair hne]
  have hT₀ : ({apow v 0 v, apow v 1 v, apow v 2 v, apow v 3 v} : Set K) ∈ E :=
    insert_mem hE (hm 0 v) (insert_mem hE (hm 1 v) (insert_mem hE (hm 2 v) (hm 3 v)))
  have hb₁ : Function.Injective fun n => apow v n (v * v) := by
    intro m n h
    simp only at h
    have e : ∀ k, apow v k (v * v) = apow v (k + 1) v := fun k => by
      rw [apow_add]; rfl
    rw [e, e] at h
    exact Nat.succ_injective (hinj h)
  have hT₁ : ({apow v 0 (v * v), apow v 1 (v * v), apow v 2 (v * v), apow v 3 (v * v)} : Set K)
      ∈ E := insert_mem hE (hm 0 _) (insert_mem hE (hm 1 _) (insert_mem hE (hm 2 _) (hm 3 _)))
  refine ⟨⟨_, hQ⟩, A * ⟨_, hT₀⟩, ?_, ?_⟩
  · rw [sol_union_eq_usol hE hA (hEs v) hQ, count v hinj hT₀]
    norm_num
  · have hR : A * ⟨_, hT₀⟩ * ⟨{v}, hEs v⟩ = A * ⟨_, hT₁⟩ := by
      rw [mul_assoc]
      congr 1
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, Set.mul_singleton, Set.image_insert_eq,
        Set.image_singleton, apow_mul]
    rw [hR, sol_union_eq_usol hE hA (hEs v) hQ, count _ hb₁ hT₁]

/-- Lemma 3.1 Case 2：`v` 有限阶且不是左可消去的，则 `{v}` 满足式 (7)。
取幂等元 `e = vᵏ`、满足 `ew ≠ w` 的 `w`，`Q = A ∪ Ae`、`R = A{w, ew}`。 -/
theorem cond7_of_not_leftCancel (hE : IsHereditaryUnionClosed E)
    (hEs : ∀ y : K, ({y} : Set K) ∈ E) {A : E} (hA : IsLeftRegular A) {v : K}
    (hfin : ¬ Function.Injective fun n => apow v n v) {x y : K} (hxy : v * x = v * y)
    (hne : x ≠ y) : Cond7 (⟨{v}, hEs v⟩ : E) := by
  obtain ⟨k, he⟩ := exists_idempotent_apow hfin
  set e := apow v k v with he_def
  have hexy : e * x = e * y := by rw [he_def, apow_mul, hxy, ← apow_mul]
  obtain ⟨w, hw⟩ : ∃ w, e * w ≠ w := by
    by_cases hx : e * x = x
    · exact ⟨y, fun hy => hne (by rw [← hx, hexy, hy])⟩
    · exact ⟨x, hx⟩
  have hQ : (A : Set K) ∪ A * {e} ∈ E := hE.union_mem _ A.property _ (E.mul_mem A.property (hEs e))
  have hpair : ∀ r : K, ({r, e * r} : Set K) ∈ E := fun r => insert_mem hE (hEs r) (hEs _)
  -- `Y ∪ eY = {r, er}` 的解至多两个；`r ≠ er` 时恰有两个
  have hle : ∀ r, (usol E e ((⟨_, hpair r⟩ : E) : Set K)).encard ≤ 2 := by
    intro r
    have hsub : usol E e ((⟨_, hpair r⟩ : E) : Set K) ⊆ {⟨{r}, hEs r⟩, ⟨_, hpair r⟩} := by
      intro Y hY
      rcases union_mul_idem he (hE.nonempty _ Y.property) hY with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    refine (Set.encard_le_encard hsub).trans ?_
    refine (Set.encard_insert_le _ _).trans ?_
    rw [Set.encard_singleton]
    norm_num
  have hgt : 1 < (usol E e ((⟨_, hpair w⟩ : E) : Set K)).encard := by
    have hsub : ({⟨{w}, hEs w⟩, ⟨_, hpair w⟩} : Set E) ⊆ usol E e ((⟨_, hpair w⟩ : E) : Set K) := by
      rintro Y (rfl | rfl)
      · exact union_mul_idem_one
      · exact union_mul_idem_two he
    have hne' : (⟨{w}, hEs w⟩ : E) ≠ ⟨_, hpair w⟩ := by
      intro h
      have := congrArg (fun q : E => e * w ∈ (q : Set K)) h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, eq_iff_iff,
        iff_true] at this
      exact hw this
    calc (1 : ℕ∞) < 2 := by norm_num
      _ = _ := (Set.encard_pair hne').symm
      _ ≤ _ := Set.encard_le_encard hsub
  refine ⟨⟨_, hQ⟩, A * ⟨_, hpair w⟩, ?_, ?_⟩
  · rw [sol_union_eq_usol hE hA (hEs e) hQ]
    exact hgt
  · have hR : A * ⟨_, hpair w⟩ * ⟨{v}, hEs v⟩ = A * ⟨_, hpair (w * v)⟩ := by
      rw [mul_assoc]
      congr 1
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, Set.mul_singleton, Set.image_insert_eq,
        Set.image_singleton, mul_assoc]
    rw [hR, sol_union_eq_usol hE hA (hEs e) hQ]
    exact hle _

/-- **Lemma 3.1 (v2).** 设 `H` 为消去半群，`K` 为任意半群，`D`、`E` 分别是 `P(H)`、`P(K)` 的
覆盖、遗传、并封闭子半群，`Φ : D ≃* E` 为同构。则 (i) `K` 是消去半群；(ii) `Φ⁻¹` 把单点集
映成单点集。 -/
theorem lemma_3_1 (hD : IsHereditaryUnionClosed D) (hE : IsHereditaryUnionClosed E)
    (hDc : ∀ x : H, ∃ X ∈ D, x ∈ X) (hEc : ∀ y : K, ∃ Y ∈ E, y ∈ Y) (Φ : D ≃* E) :
    IsCancelMul K ∧ ∀ Y : E, (∃ y, (Y : Set K) = {y}) → ∃ x, ((Φ.symm Y : D) : Set H) = {x} := by
  have hDs := singleton_mem_of_covering hD hDc
  have hEs := singleton_mem_of_covering hE hEc
  -- 主要论断：对每个 `v ∈ K`，`Φ⁻¹({v})` 是单点集
  have main : ∀ v : K, ∃ x, ((Φ.symm ⟨{v}, hEs v⟩ : D) : Set H) = {x} := by
    intro v
    -- 取 `u ∈ H`，`A = Φ({u})` 在 `E` 中左可消去
    obtain ⟨u, -⟩ := hD.nonempty _ (Φ.symm ⟨{v}, hEs v⟩).property
    have hA : IsLeftRegular (Φ ⟨{u}, hDs u⟩) :=
      isLeftRegular_map Φ (isLeftRegular_singleton (X := ⟨{u}, hDs u⟩) rfl)
    by_cases hinj : Function.Injective fun n => apow v n v
    · -- Case 1：`v` 无限阶
      exact symm_singleton_of_cond7 hD Φ (cond7_of_injective hE hEs hA hinj)
    · -- Case 2：`v` 有限阶。先证 `v` 左可消去（否则式 (7) 成立，矛盾）
      have hvL : ∀ x y : K, v * x = v * y → x = y := by
        intro x y hxy
        by_contra hne
        have h7 := cond7_of_not_leftCancel hE hEs hA hinj hxy hne
        exact hne ((cancel_of_symm_singleton Φ hEs (symm_singleton_of_cond7 hD Φ h7)).1 hxy)
      obtain ⟨k, he⟩ := exists_idempotent_apow hinj
      set e := apow v k v with he_def
      -- `e` 是 `K` 的左单位元
      have hpowL : ∀ n (x y : K), apow v n x = apow v n y → x = y := by
        intro n
        induction n with
        | zero => intro x y h; exact h
        | succ n ih => intro x y h; exact ih x y (hvL _ _ h)
      have heL : ∀ x : K, e * x = x := by
        intro x
        apply hpowL (k + 1)
        have hx : ∀ z, apow v (k + 1) z = e * z := fun z => by
          rw [he_def, apow_mul]
          rw [show v * z = apow v 1 z from rfl, ← apow_add]
        rw [hx, hx, ← mul_assoc, he]
      -- `I = Φ⁻¹({e})` 是 `D` 的左单位元，于是其元素是 `H` 的单位元（用到 `H` 的消去律）
      set I := Φ.symm ⟨{e}, hEs e⟩ with hI_def
      have hIL : ∀ Z : D, I * Z = Z := by
        intro Z
        have h1 : (⟨{e}, hEs e⟩ : E) * Φ Z = Φ Z := by
          apply Subtype.ext
          simp only [MulMemClass.coe_mul, Set.singleton_mul, heL, Set.image_id']
        apply Φ.injective
        rw [map_mul, hI_def, MulEquiv.apply_symm_apply, h1]
      have hiL : ∀ i ∈ (I : Set H), ∀ z : H, i * z = z := by
        intro i hi z
        have := congrArg Subtype.val (hIL ⟨{z}, hDs z⟩)
        simp only [MulMemClass.coe_mul] at this
        exact Set.mem_singleton_iff.1 (this ▸ Set.mul_mem_mul hi (Set.mem_singleton z))
      have hiR : ∀ i ∈ (I : Set H), ∀ z : H, z * i = z := by
        intro i hi z
        apply mul_right_cancel (b := i)
        rw [mul_assoc, hiL i hi]
      have hIR : ∀ Z : D, Z * I = Z := by
        intro Z
        obtain ⟨i, hi⟩ := hD.nonempty _ I.property
        apply Subtype.ext
        simp only [MulMemClass.coe_mul]
        apply Set.Subset.antisymm
        · rintro _ ⟨z, hz, j, hj, rfl⟩
          change z * j ∈ _
          rw [hiR j hj]; exact hz
        · intro z hz
          exact ⟨z, hz, i, hi, hiR i hi z⟩
      -- 于是 `{e}` 是 `E` 的双边单位元，`e` 是 `K` 的单位元
      have heR : ∀ x : K, x * e = x := by
        intro x
        have h2 : (⟨{x}, hEs x⟩ : E) * ⟨{e}, hEs e⟩ = ⟨{x}, hEs x⟩ := by
          apply Φ.symm.injective
          rw [map_mul, ← hI_def, hIR]
        have := congrArg Subtype.val h2
        simp only [MulMemClass.coe_mul, Set.singleton_mul_singleton] at this
        exact Set.singleton_eq_singleton_iff.1 this
      -- `v` 在 `K` 中可逆，`{v}` 在 `E` 中可逆，于是 `Φ⁻¹({v})` 在 `D` 中可逆，是单点集
      obtain ⟨j, hj1, hj2⟩ : ∃ j, v * j = e ∧ j * v = e := by
        cases k with
        | zero => exact ⟨v, he, he⟩
        | succ m =>
          refine ⟨apow v m v, rfl, ?_⟩
          rw [he_def, apow_mul, show v * v = apow v 1 v from rfl, ← apow_add]
      have hunit : IsUnitLike (⟨{v}, hEs v⟩ : E) := by
        refine ⟨⟨{e}, hEs e⟩, fun Z => ⟨?_, ?_⟩, ⟨{j}, hEs j⟩, ?_, ?_⟩
        · apply Subtype.ext
          simp only [MulMemClass.coe_mul, Set.singleton_mul, heL, Set.image_id']
        · apply Subtype.ext
          simp only [MulMemClass.coe_mul, Set.mul_singleton, heR, Set.image_id']
        · apply Subtype.ext
          simp only [MulMemClass.coe_mul, Set.singleton_mul_singleton, hj1]
        · apply Subtype.ext
          simp only [MulMemClass.coe_mul, Set.singleton_mul_singleton, hj2]
      exact eq_singleton_of_isUnitLike hD (hunit.map Φ.symm)
  refine ⟨?_, ?_⟩
  · have hc := fun v => cancel_of_symm_singleton Φ hEs (main v)
    exact { mul_left_cancel := fun v => (hc v).1, mul_right_cancel := fun v => (hc v).2 }
  · rintro Y ⟨y, hy⟩
    have : Y = ⟨{y}, hEs y⟩ := Subtype.ext hy
    rw [this]
    exact main y

end Lemma31

section Theorem32

variable {H K : Type*} [Semigroup H] [Semigroup K]
  {D : Subsemigroup (Set H)} {E : Subsemigroup (Set K)}

/-- **Theorem 3.2 (v2).** 设 `H`、`K` 为半群，**其中之一**可消去；`D`、`E` 分别是 `P(H)`、
`P(K)` 的覆盖、遗传、并封闭子半群。则 `H`、`K` 都可消去，并且任一同构 `Φ : D ≃* E` 在单点集
上由某个同构 `φ : H ≃* K` 诱导：`Φ({x}) = {φ(x)}`。 -/
theorem theorem_3_2_v2 (hcan : IsCancelMul H ∨ IsCancelMul K)
    (hD : IsHereditaryUnionClosed D) (hE : IsHereditaryUnionClosed E)
    (hDc : ∀ x : H, ∃ X ∈ D, x ∈ X) (hEc : ∀ y : K, ∃ Y ∈ E, y ∈ Y) (Φ : D ≃* E) :
    IsCancelMul H ∧ IsCancelMul K ∧
      ∃ φ : H ≃* K, ∀ x : H,
        ((Φ ⟨{x}, singleton_mem_of_covering hD hDc x⟩ : E) : Set K) = {φ x} := by
  have both : IsCancelMul H ∧ IsCancelMul K := by
    rcases hcan with hH | hK
    · exact ⟨hH, (lemma_3_1 hD hE hDc hEc Φ).1⟩
    · exact ⟨(lemma_3_1 hE hD hEc hDc Φ.symm).1, hK⟩
  obtain ⟨hH, hK⟩ := both
  exact ⟨hH, hK, exists_mulEquiv hD hE (singleton_mem_of_covering hD hDc)
    (singleton_mem_of_covering hE hEc) Φ⟩

theorem covering_large (S : Type*) [Semigroup S] (x : S) : ∃ X ∈ large S, x ∈ X :=
  ⟨{x}, Set.singleton_nonempty x, rfl⟩

theorem covering_finitary (S : Type*) [Semigroup S] (x : S) : ∃ X ∈ finitary S, x ∈ X :=
  ⟨{x}, ⟨Set.singleton_nonempty x, Set.finite_singleton x⟩, rfl⟩

/-- **Corollary 3.3 (v2，大幂半群).** 若 `P(H) ≅ P(K)` 且 `H`、`K` 之一可消去，则两者都可消去，
且同构把单点集双射到单点集，由某个 `H ≃* K` 诱导；特别地 `H ≅ K`。 -/
theorem cor_3_3_large_v2 (hcan : IsCancelMul H ∨ IsCancelMul K) (Φ : large H ≃* large K) :
    IsCancelMul H ∧ IsCancelMul K ∧
      ∃ φ : H ≃* K, ∀ x : H,
        ((Φ ⟨{x}, Set.singleton_nonempty x⟩ : large K) : Set K) = {φ x} :=
  theorem_3_2_v2 hcan (isHereditaryUnionClosed_large H) (isHereditaryUnionClosed_large K)
    (covering_large H) (covering_large K) Φ

/-- **Corollary 3.3 (v2，有限幂半群).** 同上，对 `P_fin`。 -/
theorem cor_3_3_finitary_v2 (hcan : IsCancelMul H ∨ IsCancelMul K)
    (Φ : finitary H ≃* finitary K) :
    IsCancelMul H ∧ IsCancelMul K ∧
      ∃ φ : H ≃* K, ∀ x : H,
        ((Φ ⟨{x}, Set.singleton_nonempty x, Set.finite_singleton x⟩ : finitary K) : Set K) =
          {φ x} :=
  theorem_3_2_v2 hcan (isHereditaryUnionClosed_finitary H) (isHereditaryUnionClosed_finitary K)
    (covering_finitary H) (covering_finitary K) Φ

end Theorem32

/-! ## v2：Proposition 2.3（一般 `m ≤ n` 的 Fibonacci 计数） -/

section Fib

/-- `J ⊆ {0, …, N−1}` 且 `J ∪ (J + 1) = {0, …, N}` 的全体 `J`。 -/
def fibSet (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.range N).powerset.filter (fun J => J ∪ J.image (· + 1) = Finset.range (N + 1))

/-- `fibSet` 的逐点刻画：`J ⊆ [0, N)`，且每个 `t ≤ N` 满足 `t ∈ J` 或 `t − 1 ∈ J`。 -/
def Covers (N : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ Finset.range N ∧ ∀ t ≤ N, t ∈ J ∨ (0 < t ∧ t - 1 ∈ J)

theorem mem_fibSet_iff {N : ℕ} {J : Finset ℕ} : J ∈ fibSet N ↔ Covers N J := by
  simp only [fibSet, Finset.mem_filter, Finset.mem_powerset, Covers]
  constructor
  · rintro ⟨hJ, h⟩
    refine ⟨hJ, fun t ht => ?_⟩
    have : t ∈ J ∪ J.image (· + 1) := h ▸ Finset.mem_range.2 (by omega)
    rcases Finset.mem_union.1 this with h1 | h1
    · exact Or.inl h1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h1
      exact Or.inr ⟨by omega, by simpa using hj⟩
  · rintro ⟨hJ, h⟩
    refine ⟨hJ, ?_⟩
    ext t
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (h1 | ⟨j, hj, rfl⟩)
      · have := Finset.mem_range.1 (hJ h1); omega
      · have := Finset.mem_range.1 (hJ hj); omega
    · intro ht
      rcases h t (by omega) with h1 | ⟨h0, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨t - 1, h1, by omega⟩

/-- `N + 1 ∈ J`（`J` 覆盖 `[0, N + 2]`）。 -/
theorem Covers.succ_mem {N : ℕ} {J : Finset ℕ} (h : Covers (N + 2) J) : N + 1 ∈ J := by
  rcases h.2 (N + 2) le_rfl with h1 | ⟨-, h1⟩
  · exact absurd (Finset.mem_range.1 (h.1 h1)) (by omega)
  · simpa using h1

theorem covers_erase {N : ℕ} {J : Finset ℕ} (h : Covers (N + 2) J) (hN : N ∈ J) :
    Covers (N + 1) (J.erase (N + 1)) := by
  refine ⟨fun x hx => ?_, fun t ht => ?_⟩
  · obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    have := Finset.mem_range.1 (h.1 hx2)
    exact Finset.mem_range.2 (by omega)
  · by_cases htN : t = N + 1
    · subst htN
      exact Or.inr ⟨by omega, Finset.mem_erase.2 ⟨by omega, by simpa using hN⟩⟩
    · rcases h.2 t (by omega) with h1 | ⟨h0, h1⟩
      · exact Or.inl (Finset.mem_erase.2 ⟨htN, h1⟩)
      · exact Or.inr ⟨h0, Finset.mem_erase.2 ⟨by omega, h1⟩⟩

theorem covers_erase' {N : ℕ} {J : Finset ℕ} (h : Covers (N + 2) J) (hN : N ∉ J) :
    Covers N (J.erase (N + 1)) := by
  refine ⟨fun x hx => ?_, fun t ht => ?_⟩
  · obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    have := Finset.mem_range.1 (h.1 hx2)
    have hxN : x ≠ N := fun e => hN (e ▸ hx2)
    exact Finset.mem_range.2 (by omega)
  · rcases h.2 t (by omega) with h1 | ⟨h0, h1⟩
    · exact Or.inl (Finset.mem_erase.2 ⟨by omega, h1⟩)
    · exact Or.inr ⟨h0, Finset.mem_erase.2 ⟨by omega, h1⟩⟩

theorem covers_insert {N M : ℕ} {J : Finset ℕ} (h : Covers M J) (hM : M ≤ N + 1) (hM' : N ≤ M) :
    Covers (N + 2) (insert (N + 1) J) := by
  refine ⟨fun x hx => ?_, fun t ht => ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_range.2 (by omega)
    · have := Finset.mem_range.1 (h.1 hx)
      exact Finset.mem_range.2 (by omega)
  · by_cases ht2 : t = N + 2
    · subst ht2
      exact Or.inr ⟨by omega, Finset.mem_insert_self _ _⟩
    · by_cases ht1 : t = N + 1
      · exact Or.inl (ht1 ▸ Finset.mem_insert_self _ _)
      · by_cases htM : t ≤ M
        · rcases h.2 t htM with h1 | ⟨h0, h1⟩
          · exact Or.inl (Finset.mem_insert_of_mem h1)
          · exact Or.inr ⟨h0, Finset.mem_insert_of_mem h1⟩
        · exfalso
          omega

theorem card_fibSet : ∀ N, (fibSet N).card = Nat.fib N
  | 0 => by decide
  | 1 => by decide
  | N + 2 => by
    classical
    have h1 : ((fibSet (N + 2)).filter (fun J => N ∈ J)).card = (fibSet (N + 1)).card := by
      refine Finset.card_nbij' (fun J => J.erase (N + 1)) (fun J => insert (N + 1) J)
        ?_ ?_ ?_ ?_
      · intro J hJ
        obtain ⟨hJ, hN⟩ := Finset.mem_filter.1 hJ
        exact mem_fibSet_iff.2 (covers_erase (mem_fibSet_iff.1 hJ) hN)
      · intro J hJ
        have hc := mem_fibSet_iff.1 (Finset.mem_coe.1 hJ)
        refine Finset.mem_filter.2 ⟨mem_fibSet_iff.2 (covers_insert hc le_rfl (by omega)), ?_⟩
        rcases hc.2 (N + 1) le_rfl with h | ⟨-, h⟩
        · exact absurd (Finset.mem_range.1 (hc.1 h)) (by omega)
        · exact Finset.mem_insert_of_mem (by simpa using h)
      · intro J hJ
        obtain ⟨hJ, -⟩ := Finset.mem_filter.1 hJ
        exact Finset.insert_erase (mem_fibSet_iff.1 hJ).succ_mem
      · intro J hJ
        have hc := mem_fibSet_iff.1 (Finset.mem_coe.1 hJ)
        exact Finset.erase_insert (fun h => absurd (Finset.mem_range.1 (hc.1 h)) (by omega))
    have h2 : ((fibSet (N + 2)).filter (fun J => ¬ N ∈ J)).card = (fibSet N).card := by
      refine Finset.card_nbij' (fun J => J.erase (N + 1)) (fun J => insert (N + 1) J)
        ?_ ?_ ?_ ?_
      · intro J hJ
        obtain ⟨hJ, hN⟩ := Finset.mem_filter.1 hJ
        exact mem_fibSet_iff.2 (covers_erase' (mem_fibSet_iff.1 hJ) hN)
      · intro J hJ
        have hc := mem_fibSet_iff.1 (Finset.mem_coe.1 hJ)
        refine Finset.mem_filter.2 ⟨mem_fibSet_iff.2 (covers_insert hc (by omega) le_rfl), ?_⟩
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · omega
        · exact absurd (Finset.mem_range.1 (hc.1 h)) (by omega)
      · intro J hJ
        obtain ⟨hJ, -⟩ := Finset.mem_filter.1 hJ
        exact Finset.insert_erase (mem_fibSet_iff.1 hJ).succ_mem
      · intro J hJ
        have hc := mem_fibSet_iff.1 (Finset.mem_coe.1 hJ)
        exact Finset.erase_insert (fun h => absurd (Finset.mem_range.1 (hc.1 h)) (by omega))
    have := Finset.card_filter_add_card_filter_not (s := fibSet (N + 2)) (fun J => N ∈ J)
    rw [Nat.fib_add_two, ← card_fibSet N, ← card_fibSet (N + 1), ← this, h1, h2, add_comm]

/-- 通用形式：`g` 单射且 `a · g(i) = g(i + 1)`，则 `X ∪ aX = g([0, N])` 的解恰为
`g(J)`（`J ∈ fibSet N`）。 -/
theorem union_mul_sol_eq {S : Type*} [Mul S] {a : S} {g : ℕ → S} (hg : Function.Injective g)
    (hs : ∀ i, a * g i = g (i + 1)) (N : ℕ) :
    {X : Set S | X ∪ {a} * X = g '' ↑(Finset.range (N + 1))} =
      (fun J : Finset ℕ => g '' ↑J) '' ↑(fibSet N) := by
  classical
  have himg : ∀ J : Finset ℕ, g '' ↑J ∪ {a} * (g '' ↑J) = g '' ↑(J ∪ J.image (· + 1)) := by
    intro J
    simp only [Finset.coe_union, Finset.coe_image, Set.image_union, Set.image_image,
      Set.singleton_mul, hs]
  have hinj : ∀ J₁ J₂ : Finset ℕ, g '' ↑J₁ = g '' ↑J₂ → J₁ = J₂ := fun J₁ J₂ h =>
    Finset.coe_inj.1 (Set.image_injective.2 hg h)
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
  constructor
  · intro hX
    let J := (Finset.range (N + 1)).filter (fun j => g j ∈ X)
    have hXJ : X = g '' ↑J := by
      ext x
      constructor
      · intro hx
        have : x ∈ g '' ↑(Finset.range (N + 1)) := hX ▸ Set.mem_union_left _ hx
        obtain ⟨j, hj, rfl⟩ := this
        exact ⟨j, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hj, hx⟩), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.1 hj).2
    have hJ : J ∪ J.image (· + 1) = Finset.range (N + 1) := by
      apply hinj
      rw [← himg, ← hXJ, hX]
    refine ⟨J, ?_, hXJ.symm⟩
    simp only [fibSet, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun j hj => ?_, hJ⟩
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    by_contra hjN
    have : j + 1 ∈ Finset.range (N + 1) := hJ ▸ Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hj)
    have := Finset.mem_range.1 this
    rw [Finset.mem_range] at hjN
    omega
  · rintro ⟨J, hJ, rfl⟩
    rw [himg]
    simp only [fibSet, Finset.mem_filter] at hJ
    rw [hJ.2]

/-- **Proposition 2.3 (v2).** 设 `M` 为幺半群（论文中的 `Ŝ`），`a ∈ M` 使 `n ↦ aⁿ` 单射
（`a` 无限阶），`b ∈ M` 右可消去，`m ≤ n`。则方程 `X ∪ aX = {aᵐ, …, aⁿ} b`（`X` 非空）
恰有 `F_{n−m}` 个解，且每个解都是有限集。 -/
theorem prop_2_3_v2 {M : Type*} [Monoid M] {a b : M} (ha : Function.Injective (a ^ · : ℕ → M))
    (hb : IsRightRegular b) {m n : ℕ} (hmn : m ≤ n) :
    {X : Set M | X.Nonempty ∧ X ∪ {a} * X = (fun i => a ^ i * b) '' Set.Icc m n}.encard =
        (Nat.fib (n - m) : ℕ∞) ∧
      ∀ X : Set M, X ∪ {a} * X = (fun i => a ^ i * b) '' Set.Icc m n → X.Finite := by
  classical
  set g : ℕ → M := fun i => a ^ (m + i) * b with hg_def
  have hg : Function.Injective g := by
    intro i j h
    have := ha (hb h)
    omega
  have hs : ∀ i, a * g i = g (i + 1) := fun i => by
    simp only [hg_def, ← mul_assoc, ← pow_succ']
    rw [Nat.add_assoc]
  have hR : g '' ↑(Finset.range (n - m + 1)) = (fun i => a ^ i * b) '' Set.Icc m n := by
    ext x
    simp only [Set.mem_image, Finset.coe_range, Set.mem_Iio, Set.mem_Icc, hg_def]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨m + j, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨i - m, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  have hsol := union_mul_sol_eq hg hs (n - m)
  rw [hR] at hsol
  have hne : {X : Set M | X.Nonempty ∧ X ∪ {a} * X = (fun i => a ^ i * b) '' Set.Icc m n} =
      {X : Set M | X ∪ {a} * X = (fun i => a ^ i * b) '' Set.Icc m n} := by
    ext X
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hX
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    have : (fun i => a ^ i * b) m ∈ X ∪ {a} * X := hX ▸ ⟨m, ⟨le_rfl, hmn⟩, rfl⟩
    simp [h0] at this
  refine ⟨?_, fun X hX => ?_⟩
  · rw [hne, hsol, Set.InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard, card_fibSet]
    intro J₁ _ J₂ _ h
    exact Finset.coe_inj.1 (Set.image_injective.2 hg h)
  · have : X ∈ {X : Set M | X ∪ {a} * X = (fun i => a ^ i * b) '' Set.Icc m n} := hX
    rw [hsol] at this
    obtain ⟨J, -, rfl⟩ := this
    exact J.finite_toSet.image g

/-- 无限阶元在加单位元的幺半群 `WithOne S`（论文的 unitization `Ŝ`，`S` 本身不是幺半群时）中
的幂两两不同。 -/
theorem withOne_pow_injective {S : Type*} [Semigroup S] {a : S}
    (hinj : Function.Injective fun n => apow a n a) :
    Function.Injective ((a : WithOne S) ^ · : ℕ → WithOne S) := by
  have hpow : ∀ i, (a : WithOne S) ^ (i + 1) = ((apow a i a : S) : WithOne S) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', ih, ← WithOne.coe_mul]; rfl
  intro i j h
  simp only at h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => rw [pow_zero, hpow] at h; exact absurd h.symm WithOne.coe_ne_one
  | succ i =>
    cases j with
    | zero => rw [pow_zero, hpow] at h; exact absurd h WithOne.coe_ne_one
    | succ j =>
      rw [hpow, hpow] at h
      exact congrArg (· + 1) (hinj (WithOne.coe_inj.1 h))

end Fib

/-! ### Examples 1.3、1.4 -/

section Examples

open Cardinal

variable {S : Type*} [Semigroup S]

/-- Example 1.3：`P_{≤κ}(S) = {X ∈ P(S) : |X| ≤ κ}`（`κ` 为无限基数）。 -/
def leCard (S : Type*) [Semigroup S] (κ : Cardinal) (hκ : ℵ₀ ≤ κ) : Subsemigroup (Set S) where
  carrier := {X | X.Nonempty ∧ #X ≤ κ}
  mul_mem' := fun hX hY => ⟨Set.Nonempty.mul hX.1 hY.1,
    Cardinal.mk_mul_le.trans ((mul_le_mul' hX.2 hY.2).trans (Cardinal.mul_eq_self hκ).le)⟩

/-- Example 1.3：`P_{<κ}(S) = {X ∈ P(S) : |X| < κ}`（`κ` 为无限基数）。 -/
def ltCard (S : Type*) [Semigroup S] (κ : Cardinal) (hκ : ℵ₀ ≤ κ) : Subsemigroup (Set S) where
  carrier := {X | X.Nonempty ∧ #X < κ}
  mul_mem' := fun hX hY => ⟨Set.Nonempty.mul hX.1 hY.1,
    Cardinal.mk_mul_le.trans_lt (Cardinal.mul_lt_of_lt hκ hX.2 hY.2)⟩

/-- **Example 1.3.** `P_{≤κ}(S)` 是遗传、并封闭的子半群。 -/
theorem example_1_3_le (κ : Cardinal) (hκ : ℵ₀ ≤ κ) :
    IsHereditaryUnionClosed (leCard S κ hκ) where
  nonempty := fun _ h => h.1
  union_mem := fun _ hX _ hY => ⟨Set.Nonempty.mono Set.subset_union_left hX.1,
    (Cardinal.mk_union_le _ _).trans ((add_le_add hX.2 hY.2).trans (Cardinal.add_eq_self hκ).le)⟩
  subset_mem := fun _ hX _ hY hYX => ⟨hY, (Cardinal.mk_le_mk_of_subset hYX).trans hX.2⟩

/-- **Example 1.3.** `P_{<κ}(S)` 是遗传、并封闭的子半群。 -/
theorem example_1_3_lt (κ : Cardinal) (hκ : ℵ₀ ≤ κ) :
    IsHereditaryUnionClosed (ltCard S κ hκ) where
  nonempty := fun _ h => h.1
  union_mem := fun _ hX _ hY => ⟨Set.Nonempty.mono Set.subset_union_left hX.1,
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ hX.2 hY.2)⟩
  subset_mem := fun _ hX _ hY hYX => ⟨hY, (Cardinal.mk_le_mk_of_subset hYX).trans_lt hX.2⟩

/-- **Example 1.5（v2）.** `P_{≤κ}(S)` 是覆盖的（含所有单点集）。 -/
theorem example_1_5_covering_le (κ : Cardinal) (hκ : ℵ₀ ≤ κ) (x : S) :
    ∃ X ∈ leCard S κ hκ, x ∈ X :=
  ⟨{x}, ⟨Set.singleton_nonempty x, by
    rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans hκ⟩, rfl⟩

/-- **Example 1.5（v2）.** `P_{<κ}(S)` 是覆盖的（含所有单点集）。 -/
theorem example_1_5_covering_lt (κ : Cardinal) (hκ : ℵ₀ ≤ κ) (x : S) :
    ∃ X ∈ ltCard S κ hκ, x ∈ X :=
  ⟨{x}, ⟨Set.singleton_nonempty x, by
    rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hκ⟩, rfl⟩

/-- Example 1.5：`κ = |ℕ|` 时 `P_{<κ}(S) = P_fin(S)`。 -/
theorem example_1_5_lt_aleph0 (X : Set S) : X ∈ ltCard S ℵ₀ le_rfl ↔ X ∈ finitary S := by
  change X.Nonempty ∧ #X < ℵ₀ ↔ X.Nonempty ∧ X.Finite
  rw [Cardinal.lt_aleph0_iff_set_finite]

/-- Example 1.5：`κ = max(|ℕ|, |S|)` 时 `P_{≤κ}(S) = P(S)`。 -/
theorem example_1_5_le_max (X : Set S) :
    X ∈ leCard S (max ℵ₀ #S) (le_max_left _ _) ↔ X ∈ large S := by
  change X.Nonempty ∧ #X ≤ max ℵ₀ #S ↔ X.Nonempty
  exact ⟨fun h => h.1, fun h => ⟨h, (Cardinal.mk_set_le X).trans (le_max_right _ _)⟩⟩

/-- Example 1.4：`ℓ : S → ℝ≥0` 满足 `ℓ(xy) ≤ ℓ(x) + ℓ(y)`，
`B_ℓ(S) = {X ∈ P(S) : sup_{x ∈ X} ℓ(x) < ∞}`（即 `ℓ` 在 `X` 上有上界）。 -/
def boundedBy (ℓ : S → NNReal) (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) : Subsemigroup (Set S) where
  carrier := {X | X.Nonempty ∧ BddAbove (ℓ '' X)}
  mul_mem' := by
    rintro X Y ⟨hX, MX, hMX⟩ ⟨hY, MY, hMY⟩
    refine ⟨Set.Nonempty.mul hX hY, MX + MY, ?_⟩
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact (hℓ x y).trans (add_le_add (hMX ⟨x, hx, rfl⟩) (hMY ⟨y, hy, rfl⟩))

/-- **Example 1.4.** `B_ℓ(S)` 是遗传、并封闭的子半群。 -/
theorem example_1_4 (ℓ : S → NNReal) (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) :
    IsHereditaryUnionClosed (boundedBy ℓ hℓ) where
  nonempty := fun _ h => h.1
  union_mem := fun _ hX _ hY => ⟨Set.Nonempty.mono Set.subset_union_left hX.1,
    by rw [Set.image_union]; exact hX.2.union hY.2⟩
  subset_mem := fun _ hX _ hY hYX => ⟨hY, hX.2.mono (Set.image_mono hYX)⟩

/-- Example 1.6 的实数情形：`S = (ℝ, +)`（写成 `Multiplicative ℝ`），`ℓ = |·|`。 -/
noncomputable def absℓ : Multiplicative ℝ → NNReal := fun x => ‖x.toAdd‖₊

theorem absℓ_mul (x y : Multiplicative ℝ) : absℓ (x * y) ≤ absℓ x + absℓ y := by
  simp only [absℓ, toAdd_mul]
  exact nnNorm_add_le _ _

/-- **Example 1.6（实数情形）.** `B_ℓ(ℝ)` 恰由 `ℝ` 的非空有界子集组成。 -/
theorem example_1_6_real (X : Set ℝ) :
    Multiplicative.ofAdd '' X ∈ boundedBy absℓ absℓ_mul ↔
      X.Nonempty ∧ BddBelow X ∧ BddAbove X := by
  have key : BddAbove (absℓ '' (Multiplicative.ofAdd '' X)) ↔ ∃ M : ℝ, ∀ x ∈ X, |x| ≤ M := by
    rw [Set.image_image]
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M, fun x hx => ?_⟩
      have := hM ⟨x, hx, rfl⟩
      rw [← NNReal.coe_le_coe] at this
      simpa [absℓ] using this
    · rintro ⟨M, hM⟩
      refine ⟨Real.toNNReal M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      change absℓ (Multiplicative.ofAdd x) ≤ Real.toNNReal M
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
      simpa [absℓ] using (hM x hx).trans (le_max_left M 0)
  have hb : (∃ M : ℝ, ∀ x ∈ X, |x| ≤ M) ↔ BddBelow X ∧ BddAbove X := by
    constructor
    · rintro ⟨M, hM⟩
      exact ⟨⟨-M, fun x hx => (abs_le.1 (hM x hx)).1⟩, ⟨M, fun x hx => (abs_le.1 (hM x hx)).2⟩⟩
    · rintro ⟨⟨L, hL⟩, ⟨U, hU⟩⟩
      exact ⟨max |L| |U|, fun x hx => abs_le_max_abs_abs (hL hx) (hU hx)⟩
  change (Multiplicative.ofAdd '' X).Nonempty ∧ BddAbove (absℓ '' (Multiplicative.ofAdd '' X)) ↔ _
  rw [Set.image_nonempty, key, hb]

/-- Example 1.6：`[0, 1] ∈ B_ℓ(ℝ)`，而 `ℝ ∉ B_ℓ(ℝ)`（两者基数相同）。 -/
theorem example_1_6_Icc_mem_univ_not_mem :
    Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1 ∈ boundedBy absℓ absℓ_mul ∧
      Multiplicative.ofAdd '' (Set.univ : Set ℝ) ∉ boundedBy absℓ absℓ_mul := by
  rw [example_1_6_real, example_1_6_real]
  exact ⟨⟨Set.nonempty_Icc.2 zero_le_one, bddBelow_Icc, bddAbove_Icc⟩,
    fun h => not_bddAbove_univ h.2.2⟩

end Examples

end PowerSemigroup
