# arXiv:2611.37859（Hilton 猜想）形式化可行性评估

2026-12-09。只做评估，没有写 Lean 证明。

## 论文

Julia Böttcher、Pedram Noohi、Jozef Skokan、John Talbot，*Pairwise incomparable and uncomplemented families*，[arXiv:2611.37859](https://arxiv.org/abs/2611.37859) v1（2026-11-27，math.CO，20 页）。

记号：`A₁, …, A_k ⊆ 2^[n]`。
- **无补**：`A ∈ Aᵢ` ⇒ `[n] \ A ∉ Aᵢ`。
- **两两不可比**：`i ≠ j`，`A ∈ Aᵢ`，`B ∈ A_j` ⇒ `A ⊄ B` 且 `B ⊄ A`。

| 结果 | 内容 |
| --- | --- |
| Conjecture 1.1（Hilton 1976） | 无补、两两不可比 ⇒ `Σ|Aᵢ| ≤ 2^{n−1}` |
| Theorem 1.2 | `k ≥ 3` 且至少三个族非空 ⇒ `Σ|Aᵢ| ≤ 2^{n−1} − 1` |
| Proposition 1.3 | `3 ≤ k ≤ n` 时 Theorem 1.2 的界可以取到（显式构造） |
| Theorem 1.4 | `k ≥ 3` 且"非退化"（任意 `i ≠ j`，存在 `A ∈ Aᵢ` 使 `[n] \ A ∈ A_j`）⇒ `Σ|Aᵢ| ≤ 2^{n−1} − 2` |
| §6 例子 | `n ≥ 6`，三个非退化族，总和 `2^{n−1} − 4` |

## 1. 先例检索（2026-12-09）

**结论：Hilton 猜想本身和 Theorem 1.2 的主要情形，已经有别人的 Lean 形式化；Theorem 1.4 没有找到。**

### 另一篇论文先证明了 Hilton 猜想
- Yuejian Peng、Zilong Yan、Cheng Zhao，*Hilton's Conjecture on Uncomplemented Incomparable Families*，[arXiv:2611.12199](https://arxiv.org/abs/2611.12199)（2026-11-09，比本文早约两周）。
- 用矩阵秩方法证明 Hilton 猜想（其 Theorem 1.7），方法和本文完全不同。
- 定义 `M(n,t)`（所有族非空时的最大总和），证明 `n ≥ 3`、`3 ≤ t ≤ n` 时 `2^{n−1} − 1 ≤ M(n,t) ≤ 2^{n−1}`（Proposition 4.2）。
- 提出 Conjecture 4.3：`M(n,t) = 2^{n−1} − 1`。这正是本文 Theorem 1.2（加 Proposition 1.3）在 `3 ≤ t ≤ n` 时的情形。

### rainwangphy/aftd-platform（自动形式化知识库，约 1.4 万个 Lean 文件）
看的是提交 `2baba319b8b7d1412bec6e0a68489819abd4c0f6`（2026-12-09）的 `lean/AFTD/Kb/Tcs/`。

| 文件 | 内容 | 首次出现 |
| --- | --- | --- |
| `Op1370UncomplementedStronglyIncomparableUpperBound.lean` | **Hilton 猜想**：任意 `t`，`Σ|Aᵢ| ≤ 2^{n−1}`（按 2611.12199 的矩阵方法；依赖 `HiltonStrongIncomparabilityMatrix.lean` 等，闭包 28 个模块、约 1470 行） | 2026-11-11 |
| `Op1370UncomplementedStronglyIncomparableLowerBound.lean` | 2611.12199 Prop 4.2 的下界构造（相当于本文 Prop 1.3） | 2026-11-10 |
| `Op1370UncomplementedIncomparableConjecture.lean` | **本文 Theorem 1.2 的特殊情形**：`n ≥ 3`、`3 ≤ t ≤ n`、`t` 个族全部非空 ⇒ `≤ 2^{n−1} − 1`。证明引用本文 Lemma 4.5（`Op1370ColoredDownsetStrictDefect.lean`、`Op1370SeparatedSupportStrictDefect.lean`），闭包约 1750 行 | 2026-12-02 |
| 其余几十个 `Op1370*.lean` | 围绕 Conjecture 4.3 的部分情形、反例、辅助引理 | 11–12 月 |

- 上述文件文本里都没有 `sorry`、`axiom`、`native_decide`、`admit`（按导入闭包逐个 grep；`Op1370UncomplementedIncomparableConjecture` 的闭包里有两个文件不在我检出的目录里，没看到）。
- **没有本地编译验证**：它用 Lean v4.33.1 和对应的 Mathlib，和本仓库不同；README 说每个声明都经过 Lean 检查和 `#print axioms`，这里只是转述。
- 仓库根目录没有 LICENSE 文件，代码不能直接拿来用。
- 用"2 ^ (n - 1) - 2""degenerate"等关键词查了 `Op1370*`、`Hilton*` 文件：有几个 `2^{n−1} − 2` 形式的部分结果（如 `op1370_two_set_complement_block_bound`，条件和本文 Theorem 1.4 不同），**没有本文 Theorem 1.4 的形式化**。

### 其他
- the-omega-institute/trureturing [issue #29298](https://github.com/the-omega-institute/trureturing/issues/29298)（2026-11-11，开放）：为 2611.12199 的 Conjecture 4.3 预登记，正文说当时还没有解决。没有看到对应的 PR。
- FlareZ123/sniper 有一个"weakly incomparable uncomplemented families"题目目录，研究的是 2611.12199 的弱不可比替代猜想，不是本文的结果。
- open-math-agents：按编号、"uncomplemented""incomparable families""Hilton"查 PR 和 issue，只查到无关的同名问题（Hilton 的 1-因子分解猜想、全染色猜想等）。
- google-deepmind/formal-papers：代码搜索没有 2611.37859 或 2611.12199。
- Lean Zulip：网页搜索没有找到相关讨论（只覆盖公开存档里被索引的内容）。
- GitHub 检索只覆盖已索引的默认分支，可能有遗漏。

## 2. 证明的依赖

### 外部定理

| 依赖 | 用在哪里 | Mathlib |
| --- | --- | --- |
| Harris–Kleitman 不等式（论文 Theorem 2.1）：两个下集正相关，上集和下集负相关 | Lemma 4.1、4.2、4.3、5.2、5.8 | **有**：`Mathlib/Combinatorics/SetFamily/HarrisKleitman.lean` 的 `IsLowerSet.le_card_inter_finset`、`IsUpperSet.card_inter_le_finset` 等四个。注意这四个都是对整个 `Fintype α` 的版本；论文对切片（底集 `[n] \ {x}`）反复用，需要"底集为某个 `s : Finset α`"的版本。Mathlib 只有下集–下集的带底集版本 `IsLowerSet.le_card_inter_finset'`，其余三个要自己推（约 50–100 行） |
| Sperner 定理、Seymour、Behague 等 | 只在引言里提到 | 不需要 |

除 Harris–Kleitman 外，证明都是自包含的初等组合（计数、对坐标 `x` 切片做归纳、可比图的连通分支）。

### 需要的基础设施（Mathlib 现状）

| 概念 | Mathlib |
| --- | --- |
| 按坐标 `x` 切片 `A₀ˣ`、`A₁ˣ` | **有**：`Finset.nonMemberSubfamily`、`Finset.memberSubfamily`（Harris–Kleitman 的证明就用它们做归纳） |
| 补集族 `Ā` | **有**：`Finset.compls`、`Finset.card_compls` |
| 上集、下集 | **有**：`IsUpperSet`、`IsLowerSet`；生成的上闭包、下闭包 `U_A`、`D_A` 要对 `Finset (Finset α)` 用 `filter` 自己定义（简单） |
| 凸族、凸包 `con(G) = U_G ∩ D_G` | `Set.OrdConnected` 可用，或自己定义（简单） |
| 可比图 `G(A)` 的连通分支 | **有**：`SimpleGraph.ConnectedComponent`；也可以直接用 `Relation.EqvGen` 或 `ReflTransGen` 定义"同一分支"，可能更顺手 |
| `s(A)`、`d(A)`、`b(A)`（补对计数） | 自己定义 |

### 结果之间的依赖
- Conjecture 1.1 ← Lemma 3.1、3.2、3.3（不用 Harris–Kleitman）。
- Theorem 1.2 ← Lemma 3.x，以及 4.1（Harris–Kleitman 取等 ⇒ 连通）、4.3、4.4、4.5（主引理，极小反例归纳）、4.6。4.2 只在 §5 用。
- Proposition 1.3：独立的显式构造。
- Theorem 1.4 ← 以上全部，以及 Lemma 5.1–5.11。
- §6 例子：独立。

## 3. 能否无条件完整形式化

**原则上可以**：除 Mathlib 已有的 Harris–Kleitman 外，没有外部依赖，不需要条件定理。风险在于证明本身写得不够严密：

- **§2–§3（Conjecture 1.1）**：论证清楚，风险低。
- **§4（Theorem 1.2）**：Lemma 4.4、4.5 的分情形较多，但每步都写出来了，风险中等。aftd-platform 已经按 Lemma 4.5 形式化过（虽然只是特殊情形），侧面说明这部分论证是对的。
- **§5（Theorem 1.4）**：风险高。粗读发现的问题：
  - Lemma 5.3 的假设写得含糊，证明靠"被 `C₀ˣ`、`C₁ˣ` 碰到的族的个数小于 4 / 至少 5"之类的口头计数；
  - Lemma 5.4 的三分支情形写的是 "similar reasoning to the 4 family case would show"，还有一句"one of the slices will sit alone in a component"意思不清；
  - Lemma 5.8 很长，里面有"by the previous lemma we can generate all supersets"等跳步；
  - Lemma 5.10、5.11 和 Theorem 1.4 的最后一步依赖前面的结构刻画，引用关系不完全明确。
  - 形式化时很可能要自己补论证，甚至可能发现缺口。
- **文本提取丢了上横线**（补集记号），读的时候要对照 PDF。例如 Lemma 3.1、3.2、4.5 里的 `I` 是下集，`C = D ∩ Ī`（`Ī` 是 `I` 的补集族，是上集）。

**可以无条件做、风险低的部分**：Proposition 1.3、§6 例子、Conjecture 1.1（按论文 §3 的路线）、Theorem 1.2（§4）。Theorem 1.4 也是无条件的，只是工作量和风险大。

## 4. 数值核对（Python，不是证明）

脚本在会话临时目录，没有放进仓库。
- 回溯穷举 `k = 3`：
  - `n = 3`：三个族都非空时最大总和 3 = `2^{n−1} − 1`；不存在非退化的三族。
  - `n = 4`：三个族都非空时最大 7 = `2^{n−1} − 1`；非退化时最大 **6 = `2^{n−1} − 2`**，说明 Theorem 1.4 的界在 `n = 4` 可以取到。
  - `n = 4`、`k = 4`：都非空时最大 7；不存在非退化的四族。
- §6 例子：`n = 6, 7, 8` 时三个族无补、两两不可比、非退化，总和分别为 28、60、124，都等于 `2^{n−1} − 4`，族的大小和论文一致。
- `n = 5` 的穷举太慢，没有做。

## 5. 工作量估计

| 部分 | 估计行数 | 风险 |
| --- | --- | --- |
| 基础设施（定义、切片、带底集的 Harris–Kleitman、连通分支） | 300–500 | 低 |
| Proposition 1.3 | 100–200 | 低 |
| Conjecture 1.1（Lemma 3.1–3.3） | 500–800 | 低 |
| Theorem 1.2（Lemma 4.1–4.6） | 900–1400 | 中 |
| Theorem 1.4（Lemma 5.1–5.11） | 1500–2500 | 高（可能要补论证） |
| §6 例子（一般 `n`） | 300–500（固定小 `n` 用 `decide` 会少很多） | 低 |
| **合计** | **约 3500–5800** | |

**会话数**：参照之前的速度（2611.40845 约 800 行一个会话内完成；CyclotomicGap 约 2700 行用了多个会话），估计：
- §2–§3 加 Prop 1.3：1 个会话；
- §4：1–2 个会话；
- §5：2–3 个会话，可能更多；
- **合计约 4–6 个会话**。

## 6. 建议（等用户决定）

- 这篇的两个主要结论（Hilton 猜想、Theorem 1.2 的主要情形）别人已经形式化了，再做一遍的新意有限。
- 真正没人做的是 **Theorem 1.4**（非退化时 `≤ 2^{n−1} − 2`），以及按本文自己的证明路线形式化（aftd 的 Hilton 猜想走的是另一篇论文的矩阵方法）。
- 如果要做，建议分三期，每期结束都能独立交付：
  1. 基础设施 + Prop 1.3 + Conjecture 1.1；
  2. Theorem 1.2（完整的一般形式：`k ≥ 3`、至少三个族非空、不要求 `k ≤ n`）；
  3. Theorem 1.4。
- 如果更看重新意和性价比，也可以换别的论文。
- 将来联系作者时，要说明 Hilton 猜想已经有别人的 Lean 形式化（aftd-platform，基于 2611.12199）。
