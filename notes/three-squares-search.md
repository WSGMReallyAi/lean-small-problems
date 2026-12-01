# 三平方定理：已有形式化检索（2026-12-01）

结论：**Lean 4 中已有完整证明，但未进入 Mathlib**。按交接要求，暂停动手，等用户决定。

## Lean
- **Mathlib PR #46696**（作者 dumdave-tech，2026-11-28 开启，同日由作者本人关闭，未合并，无人工评审，无关闭理由）
  - https://github.com/leanprover-community/mathlib4/pull/46696
  - 文件 `Mathlib/NumberTheory/SumThreeSquares.lean`，883 行，grep 无 `sorry`/`axiom`/`native_decide`/`admit`。
  - 主定理：`Nat.sum_three_squares_iff {n : ℕ} : (∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) ↔ ∀ a k : ℕ, n ≠ 4 ^ a * (8 * k + 7)`（两个方向都有）。
  - 路线：Nathanson《Additive Number Theory》第 1 章（行列式为 1 的正定二元/三元型约化 + Dirichlet 定理 + Jacobi 符号二次互反律）。
  - PR 自述由 Claude 完成大部分 Lean 工作。CI 是否通过：页面未显示 Build 结果，**未核实**。
  - 代码可用 `git fetch origin pull/46696/head` 取得（基于 2026-11-28 的 Mathlib master）。
  - **未在本项目的 Mathlib 上编译验证**：本会话尝试 `lake env lean` 编译该外部文件时被权限分类器拒绝，需要用户许可。
- Mathlib master / 其他 PR：搜索 "three square(s)"、"Legendre three square"、"sum_three_sq" 只找到上面这个 PR。
- open-math-agents：PR 搜索 "three squares"/"Legendre"/"sum_three" 没有三平方定理本身；有 `Erdos338.erdos_338.variants.squares.R1.H1`（PR #2802，开放中），未打开细看。
- plby/lean-proofs、formal-conjectures：PR/issue 搜索无相关结果（formal-conjectures 只有 OEIS 241898、CongruentNumber 等相关条目，未细看是否把三平方定理当假设）。
- Michael Stoll 的 `legendre_QF`（Lean 4）：是 Legendre 关于对角三元二次型的定理，不是三平方定理。
- Lean Zulip：未查。

## 其他证明助手
- Isabelle AFP **Three_Squares**（Anton Danilkin, Loïc Chevalier, 2024-03-08），完整证明，同样跟随 Nathanson；Polygonal_Number_Theorem 条目依赖它。https://isa-afp.org/entries/Three_Squares.html
- Coq/Rocq、HOL Light、Metamath：未查。

## 可选的后续方向（待用户决定）
1. 把 PR #46696 移植进本仓库，并在当前 Mathlib 上编译、检查公理（需要用户允许编译外部代码）。
2. 换一条独立证明路线（例如 Ankeny 几何数论证明），作为另一种形式化。
3. 放弃此题，另选题。
