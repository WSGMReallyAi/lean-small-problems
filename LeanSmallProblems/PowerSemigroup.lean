module

public import Mathlib

/-!
# 消去半群的幂半群（arXiv:2611.40845）

Lingxi Li、Salvatore Tringali、Chen Wang，*On cancellativity and power semigroups*，
[arXiv:2611.40845](https://arxiv.org/abs/2611.40845)（v1，2026-11-30）。

半群 `S` 的**大幂半群** `P(S)` 是 `S` 的全体非空子集，乘法为逐点乘积 `XY = {xy}`；
`P_fin(S)` 是其中的有限子集。论文的主要结果：

* **Theorem 3.2**：`H`、`K` 为消去半群，`D`、`E` 分别是 `P(H)`、`P(K)` 的遗传
  （对非空子集封闭）、并封闭的子半群，则任一同构 `D → E` 把单点集映成单点集。
* **Corollary 3.3**：消去半群 `H`、`K` 的 `P(H) ≅ P(K)`（或 `P_fin(H) ≅ P_fin(K)`）
  的任一同构都由某个同构 `H ≅ K` 在单点集上诱导；特别地 `H ≅ K`。这回答了
  García-Sánchez 与 Tringali（Proc. AMS 153 (2025)）提出的问题。

## 本文件的结果（无 `sorry`、无 `native_decide`）

* `PowerSemigroup.lemma_2_1`：Lemma 2.1。
* `PowerSemigroup.mul_eq_iff`、`PowerSemigroup.encard_sol_eq_two`：Lemma 2.2 中 `n = 4`
  的情形（论文证明只用到这一情形；一般 `n` 的 Fibonacci 计数引自 Liu–Tringali，未形式化）。
* `PowerSemigroup.prop_2_3`：Proposition 2.3（单点集的刻画）。
* `PowerSemigroup.prop_3_1`：Proposition 3.1（遗传子幺半群的单位元与可逆元）。
* `PowerSemigroup.theorem_3_2`：Theorem 3.2。
* `PowerSemigroup.cor_3_3_large`、`PowerSemigroup.cor_3_3_finitary`：Corollary 3.3。
* `PowerSemigroup.example_1_3_le`、`example_1_3_lt`、`example_1_4`：Examples 1.3、1.4 中的
  子族确实是遗传、并封闭的子半群。

## 与论文证明的差别

* 论文在 Theorem 3.2 的证明中先把 `H` 换成 `⋃ D`，再按"`H` 的元素是否全为有限阶"分情形
  （全为有限阶时 `H` 是群）。这里改为对给定的单点集 `{x}` 按 `x` 的阶分情形：
  - `x` 无限阶：`{x}` 满足条件 (6)（取 `A = {x, x²}`），条件 (6) 在同构下保持，
    而满足 (6) 的元素必是单点集（Lemma 2.1）；
  - `x` 有限阶：`x` 的某个幂 `e` 是 `H` 的单位元，`{e}` 是 `D` 的单位元，`{x}` 在 `D` 中可逆；
    可逆性在同构下保持，而遗传子半群中的可逆元必是单点集（Proposition 3.1 的论证）。
  两种情形用的都是论文中的引理，只是组织方式不同，省去了"`H` 是群"这一步。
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

end Examples

end PowerSemigroup
