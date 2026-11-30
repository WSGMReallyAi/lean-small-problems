# Erdős 216 工作笔记

## 选题
见 `notes/candidate-search-2026-11-30.md` 的"选题"一节（理由、先例检索、证明计划）。

## 结果（2026-11-30 夜间，已完成）
- 文件：`LeanSmallProblems/Erdos216.lean`（约 810 行），已加入 `LeanSmallProblems.lean`，`lake build` 通过。
- 主要定理：
  - `Erdos216.horton`：对每个 `M` 和 `n ≥ 7`，存在 `M` 个点，无三点共线，且不含空凸 `n` 边形；
  - `Erdos216.cardSet_eq_empty`：`n ≥ 7` 时 `cardSet n = ∅`（formal-conjectures PR #6775 的 `erdos_216.variants.horton`）；
  - `Erdos216.erdos_216`：`¬ ∀ k ≥ 3, (cardSet k).Nonempty`（PR #6775 中 `erdos_216 ↔ answer(False)` 的内容）。
- `#print axioms`：三个定理都只有 `propext`、`Classical.choice`、`Quot.sound`。无 `sorry`、无 `native_decide`、无 `axiom`。
- 唯一的特殊设置：`comb4`（4 个点的染色组合引理，用 `decide` 穷举 16 种染色）需要调高 `synthInstance.maxHeartbeats`/`maxSize`，因为默认的实例搜索预算找不到可判定性实例。这只影响实例搜索，不引入公理。

## 过程记录
1. 第一阶段：显式点集与两条核心不等式（`D_neg_of_S₁`、`D_pos_of_S₀`）。权重 `B^(K−j)` 的尾和用 `∑_{j∈[s,K)} B^(K−j) ≤ 2·B^(K−s)`（对 `K−s` 归纳）控制。修了一处多余的 `rw` 后通过。
2. 第二阶段：层的拆分与交错（`mem_S_split`、`between₀/₁`）、一般位置（`D_ne_zero`，8 种成员模式）、`cup`/`cap`（对层数下降归纳，模式组合交给 `comb4`）。问题：`Nat.pos_pow_of_pos` 改名、`Fin.castSucc_lt_succ` 参数变隐式、`decide` 的实例搜索预算。都已解决。
3. 第三阶段：`main`（任意 7 点必有三角形严格内含本层的点）。按 `X ∩ S₀`、`X ∩ S₁` 的大小分情形，用 `cup`/`cap` 和行列式恒等式。只改了一个引理名。
4. 第四阶段：几何桥接（`mem_interior_of_dd_pos/neg`、`dd_eq_zero_of_collinear`）与最终陈述。开集那一步需要显式写出三个开集的类型。
5. 清理 Mathlib 风格检查的警告（`set_option` 的注释、`simp` 后接 `positivity` 的写法）。

整个形式化没有遇到卡住的数学障碍；所有问题都是 API 名称或写法层面的。

## 与原题的对应（忠实性）
- 原题："任意 g(k) 个点"，erdosproblems.com 没写一般位置；但不加"无三点共线"时，共线点集里没有凸多边形，问题变得平凡。文献（Harborth、Horton、Heule–Scheucher）都在一般位置下讨论，PR #6775 也是这样形式化的。
- `HasEmptyConvexNGon`：`n` 个点、凸独立（每点不在其余点的凸包里）、点集中没有点落在凸包的（拓扑）内部。与"空凸 n 边形"的通常定义一致（边界上的点允许存在；在一般位置下边界上不会有其他点）。
- `cardSet k`：使"任意 N 个一般位置点都有空凸 k 边形"成立的 N 的集合。`g(k)` 存在当且仅当它非空（若 N 属于它，更大的 N 也属于它，但这个单调性我们没用到）。
- **与 formal-conjectures 原生定义的核对（本地，已完成）**：
  - 在 open-math-agents 固定的 formal-conjectures 环境（提交 `9097e2f`，Lean 4.33.1，Mathlib `0df444a`）里，把本文件改用 formal-conjectures 自己的 `EuclideanGeometry.ConvexIndep`、`EuclideanGeometry.NonTrilinear`（经 `Set.Triplewise`），`HasEmptyConvexNGon`、`cardSet` 与 PR #6775 原文逐字相同（只多了类型标注 `: Set ℕ`）；
  - 只需把 `Finset.ne_empty_iff_nonempty` 换成旧名 `Finset.nonempty_iff_ne_empty`、`push Not` 换成 `push_neg`，证明即编译通过；
  - `example : ∀ n ≥ 7, cardSet n = ∅` 由 `cardSet_eq_empty` 直接得到；`#print axioms` 仍只有三条标准公理；
  - 核对用的临时文件没有保留，也没有提交到任何地方。
- 未做：人工核对。

## 可以继续的方向（未做）
- 把证明移植到 formal-conjectures 固定的 Mathlib 版本，直接证明 PR #6775 里的 `erdos_216.variants.horton`（需要用户决定是否对外提交）。
- `k ≤ 6` 的部分：`g(4)=5` 应该是初等的（凸四边形引理加空的处理）；`g(5)=10` 是 Harborth 的较长论证；`g(6)=30` 已有 EmptyHexagonLean。
