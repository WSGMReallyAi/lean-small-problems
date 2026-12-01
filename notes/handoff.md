# 交接（2026-12-01，写给下一个会话）

先读本文件，再按需读其他笔记。`notes/handoff-open-math-agents.md` 已作废（677 不投稿了），只作历史记录。

## 仓库现状
- Lean 4 + Mathlib 项目，`lake build` 通过。唯一的 `sorry` 是开放问题 `erdos_677` 本身。
- `LeanSmallProblems/Erdos677.lean`：Erdős 677 的部分结果。笔记见 `notes/erdos677.md`。
  - 已有：k ≤ 2、k = 4、边界情形 m = n+k、两种写法（≥ / >）等价。
  - 结论：边界情形已有更短的先例；k = 6 已由 MaxwellLaw 用计算机辅助证明（Lean 未完成）。这条线已告一段落。
- `LeanSmallProblems/Erdos216.lean`：**Horton 定理**（k ≥ 7 时空凸 k 边形的 g(k) 不存在），已完整证明，只用三条标准公理。笔记见 `notes/erdos216.md`。
  - 另一个 AI 实例已复核：编译、公理、陈述含义。
  - 用户待办：README 中 216 的"使用模型"一栏由用户自己填（会话规则不允许 AI 把型号写进仓库）；"人工核对"一栏待用户读完定义后修改。
  - 是否在 formal-conjectures PR #6775 下留评论，由用户决定。不要代发。
- `LeanSmallProblems/CyclotomicGap.lean`：arXiv:2611.22795（分圆多项式最大间隙）的 Theorem 1.1 与 Ambrosino–Hong–Lee、Zhang 两个猜想，已完整证明，只用三条标准公理。笔记见 `notes/cyclotomic-gap.md`。
  - 用户待办：README 中该行的"使用模型"和"人工核对"两栏。
  - Cor 1.2、Thm 4.1（偶数 `m`）、§5（零段，Prop 5.1/5.2 与式 (5.1)）也已证明，论文编号的结果全部完成（约 2400 行）。
  - 撞车检查（2026-12-01）：没有发现别人的形式化，详见 `notes/cyclotomic-gap.md` 末尾。
- `notes/arxiv-candidates.md`：2026-11-17 至 12-01 的 arXiv math.NT/math.CO 选题候选（#1 已完成）。
- 三平方定理：Lean 中已有多份完整证明，放弃（`notes/three-squares-search.md`）。
- `notes/candidate-search-2026-11-30.md`：上一轮选题的检索方法和结论。
  - formal-conjectures 与 open-math-agents 的题库已被大量 agent 扫过，初等的空档基本没有。
  - erdosproblems.com 上未形式化的已解决题，大多在 plby/lean-proofs 已有证明。

## 规则（来自 CLAUDE.md 和用户要求）
- 用中文交流；改动直接提交并推送到 `main`，不开新分支。
- 只用标准公理，不用 `native_decide`、不加 `axiom`。可信度如实标注（Lean / 文献 / 外部计算 / 未核实）。
- 一条路线长时间没有进展，就把思路和卡点写进笔记，停下，不要无限重试。
- 不对外发布任何东西（发帖、PR、评论），除非用户明确要求。
- 不要把未核实的说法写成事实（677 措辞问题的教训）。
- 抓取外部网站要限速；遇到 429 就停，不要重试。

## 环境提示
- SessionStart hook 会自动安装 elan 并拉 Mathlib 缓存。
- 上个会话把 open-math-agents 和固定版 formal-conjectures（Lean 4.33.1、Mathlib `0df444a`）克隆在 `/home/user/open-math-agents`。新会话的容器里大概率没有，需要的话按它的 `VERIFY.md` 重建（约 15 GB 磁盘）。
- `gh api` 只能访问本仓库；查别的仓库的 PR 可用 `gh api search/issues`（查询里要带 `is:pull-request`），或者 `git fetch origin pull/<N>/head`。

## 下一个方向：Legendre 三平方定理

> **更新（2026-12-01）**：检索已完成，Lean 中已有完整证明（Mathlib PR #46696，未合并）。详见 `notes/three-squares-search.md`。
用户想形式化三平方定理：正整数 n 能写成三个整数的平方和，当且仅当 n 不是 4^a(8b+7) 的形式。

**第一步：先查有没有现成的形式化，查完向用户报告，再决定是否动手。** 已知线索：
- 本项目当前用的 Mathlib（v4.37.0-rc1）里**没有**三平方定理，只有 Lagrange 四平方定理（`Nat.sum_four_squares`，在 `Mathlib/NumberTheory/SumFourSquares.lean`）。上个会话 grep 过 `three_sq`、`ThreeSquare`、`sum_three_squares`，都没有。
- 还要查的地方：
  - Mathlib 最新 master 与未合并的 PR（GitHub 搜索 leanprover-community/mathlib4，关键词 "three squares"、"Legendre"、"sum_three_sq"）；
  - Lean Zulip（"three squares"、"Legendre three square"）；
  - **open-math-agents**：上个会话发现 `CongruentNumber.Tunnell_*`、`BalancedPrimes.*` 等证明文件里出现过 "three squares"/"legendre" 字样；Erdős 338（三角数基阶为 3，需要 Gauss 三角数定理，等价于三平方定理的一种情形）和 OEIS 241898（四平方和不用 7²，已证明）的证明里可能已经做过三平方定理或其中一个方向。要逐个打开看是完整证明、只证了一个方向，还是只作为假设；
  - plby/lean-proofs（大型证明库，可能顺带证过）；
  - formal-conjectures（是否有相关陈述）；
  - 其他证明助手：Isabelle AFP、Coq/Rocq、HOL Light、Metamath 是否有形式化（可作参考证明，并说明 Lean 中是否空缺）。
- 注意区分：
  - "n = 4^a(8b+7) 不能表示"的方向是初等的（模 8 论证）；
  - "其余都能表示"的方向才是难点。经典证明用三元二次型（Gauss / Dirichlet），或用 Ankeny 的几何数论证明（Minkowski 凸体定理 + 二次互反律 + Dirichlet 等差数列素数定理）。Mathlib 已有二次互反律和 Dirichlet 定理，Minkowski 定理也有。
- 如果发现已有完整的 Lean 证明，就告诉用户并停下，不要重复做。
