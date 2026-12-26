# 公平分配查重记录

## 2026-12-26 复查与可直接使用的证明

这次对照的是 [563e6a7 的结果](fair-weave.md)，另加入[共同包络下的判据与证明](fair-envelope.md)。在 SciSpace、alphaXiv、Exa 与 GitHub 交叉检索。关键词包括 weak / ordinary Pareto、strictly increasing、few goods、EFk、sEF1、uHEF、same good、common envelope、common-weight matroid rank、leximin、hitting set / intersecting family，以及论文号、4k+3、2k+1、n+2k。核查了从 arXiv 取得的以下原文，版本以 PDF 页眉为准。数据库中 2607.18220 有较早的标题，引用采用 v2。

| 文献 | 已有结果与重合风险 |
|---|---|
| [Teh v1](https://arxiv.org/abs/2607.23367v1)，Theorems 3.1、4.4，结尾 | 两人严格递增 EF1 与 PO 的 7 件保证和 8 件反例已有，文末提出多人普通 EF1 问题。两人时统一与普通删除等价。 |
| [Chandramouleeswaran 与 Nimbhorkar v2](https://arxiv.org/abs/2607.18220v2)，Theorem 4、§6 | 两人单调次模、单调次可加、一人次可加一人加性，保证上限依次为 4k+1、2k+1、3k+1，下一件都有反例。下文保留从其交叉分拆证明推出严格递增 4k+3 正向的说明。这条推论不同于声称论文已写出严格版。上一轮 2k+1 件平台反例不满足次可加性，两份各不超过 k 件的零值包合并可以增值。 |
| [Hosseini 等](https://arxiv.org/abs/1907.02583)，Definitions 1–2、Proposition 1 | sEF1 已命名，加性 uHEF-(n−1) 与 PO 已有。统一 EFk 对每份单独设预算，不能直接把 k 当作全局隐藏件数。 |
| [Mackenzie 与 Suzuki v1](https://arxiv.org/abs/2607.17811v1)，Theorem 4.4、Corollary 4.5 | 共同包络下次模估值的 EF1、PO 与 leximin 选择已有，含公共权重拟阵秩。用其证书与转移法，选自身效用最低的嫉妒者就可加强为 sEF1，补全后可得 uHEF-(n−1)。这是接近原证明的推论。我们进一步给出有界改善件数、任意形状见证与删除族的精确判据。上轮的严格递增主线允许不同偏好，不能直接套这篇。 |
| [Cui、Wang、Wei v1](https://arxiv.org/abs/2612.20620v1)，Theorem 1 | 单调估值下 n+4 件以内保证完整 EFX，不同时保证全局 PO。 |

GitHub 搜两个论文号及 Lean 里的 sEF1、EFk 与 Pareto。抽查 [cslib-frontier 的定义](https://github.com/cslib-community/cslib-frontier/blob/1715721ea6e72ccef3b5ed8f23c65529ea0bb347/CslibFrontier/GameTheory/FairDivision/Indivisible/Basic.lean#L350-L368)，IsEF1 的量词是每对人分别选一件，搜索命中的 sEF1 是 IsEF1 的子串。没有运行外部代码。

未定位到同时覆盖多人严格递增、各目标统一删除与全局 PO 的新下界 $(2n-3)d+4\le 2k+n$，或本项目的整族共同改善分界、共同包络下精确相交族判据的公开证明。搜索结果不能确立优先权，尤其公式可能用完全不同的记号表述。论文中宜将已有定义、短推论、精确充要条件和未解决问题分别列出。文献核对仅针对列明版本。

## 2026-12-19 首轮记录

核对基线为 [5022283](https://github.com/WSGMReallyAi/lean-small-problems/tree/50222834357965cd28d0b9b606e2a34a2932a402)，[两人结果](efk-threshold.md) 和 [多人结果](fair-source.md)。本次对照公开论文和部分公开代码，未独立复核本仓库 Lean 证明，不据此断言首创。

## 另一会话的贪心证明

[第三轮选题 C](cross-domain-candidates-3.md) 对应 Barman 与 Krishnamurthy 的 [Theorem 2](https://arxiv.org/abs/1703.01851)。每人独立把物品按自己的价值降序排列，在有序实例中已经分好的第 g 个位置，由相应参与者从剩下的原物品中选一件自己最喜欢的。前 g 件好物至多用掉 g−1 件，加性保证每人的总值不下降。核对了 [ARR 的 Lean 源码 ordered_reduction_lift](https://github.com/arr-research/arr-research.github.io/blob/17b32c8158f56c50292d57a7a2aed45ca90099b0/papers/2026/11/41/ARR-2026-41TR9NBJVV9QKVP1/versions/v2/src/lean/FairDivisionMMSV2.lean#L718) 的陈述与定义，使用自然数单件价值求和。未编译外部代码。

该结论适合保留最大最小份额（MMS）下界。统一删除还要控制每个人对别人剩余包的评价，PO 还要排除所有可能的帕累托改善。有序实例还原没有这两项保证。

## 公平性概念和多人结果

- [Conitzer 等，Group Fairness for the Allocation of Indivisible Goods](https://www.rupertfreeman.com/group-fairness-full.pdf) 在 Theorem 3 证明前指出，同一个物品可以对所有观察者生效。[Hosseini 等，Definitions 1–2、Remark 1 和 Proposition 1](https://arxiv.org/abs/1907.02583) 明确定义 sEF1，并给出加性估值的 uHEF-(n−1) 与 PO 保证。UniformEF 1 在单调估值下正是 sEF1，亦等价于 uHEF-n。HEF-k 限制全局隐藏总数，uHEF-k 还要求每份至多一件。这里 UniformEF k 允许每份各删至多 k 件，每份的选择对所有观察者固定。
- [Teh v1，Theorems 3.1、4.4 和结尾](https://arxiv.org/abs/2607.23367v1) 已解决两人严格递增 k=1 的七件保证和八件反例，最后问三人以上普通 EF1 与 PO 首次不相容的件数。多人 sEF1 与 PO 至 n+2 件给出该问题的下界。k>1 属于另一组放宽公平性的参数问题。
- [Cui、Wang、Wei](https://arxiv.org/abs/2612.20620) 已证明单调估值至 n+4 件的完整 EFX 分配，使用辅助匹配、交换和未分配物品。在公平性方面比统一删除一件更强，但没有同时保证全局 PO。我们应引用其相关方法。[Mahabadi、Ramakrishnan、Tarnawski](https://arxiv.org/abs/2610.29201) 展示正加性估值下 EFX 与 PO 的不相容，不能一般地假定随后的 PO 改善保留 EFX。
- [Teh 的 bounded surplus](https://arxiv.org/abs/2612.00556) 处理加性苦差事、加权 EF1 和分数 PO，目标含算法复杂度。与这里非加性物品的存在性保证有区别。

本轮没有定位到一般严格递增、允许不可比集合同价时，任意人数至 n+6 件的统一 EF3 与全局 PO、shifted_product 或分段保证被已有论文覆盖的证据。起点省略计数是应进一步对照的方法。不能由检索结果推出精确阈值或优先权。

## 两人正向证明有很近的先例

[Chandramouleeswaran 与 Nimbhorkar v2](https://arxiv.org/abs/2607.18220v2) Theorem 4、§6.1 Lemmas 6.1 和 6.6 给出允许零边际的单调次模估值下 4k+1 件保证与 4k+2 件反例。该定理的数值不同。**但在其证明中加入严格递增，能很快读出两人 4k+3 件的保证。** 以下是本轮推论，论文并未在上述定理中写出这个严格版。

取 k≥1，反设无解。沿用论文相邻 PO 分配 A,B 及 Claim 6.2 的记号，令 P=A₁∩B₁、Q=A₁∩B₂、R=A₂∩B₁、S=A₂∩B₂。于是 A₁=P∪Q，B₂=Q∪S。没有分配能同时给第一人严格超过 A₁、第二人严格超过 B₂ 的效用。Lemma 6.3 的分拆论证只用单调性，故 |R|≥2k+1。

1. 若 Q 为空，给 P 和 S 各添 R 中不同的一件，余物任分，违反 Claim 6.2。
2. 若 |P|<k，式 (6) 中取 E 为 P 加 R 中一件，就使第一人严格超过 A₁，矛盾。式 (5) 对称推出 |S|≥k。
3. 因此 P,S 均非空。若 |P|=k，式 (6) 取 E=P 得第一人对 P∪Q∪S 的评价至多为对 P∪Q 的评价，与严格递增矛盾。对称得 |S|≥k+1。
4. 合计至少 (k+1)+1+(2k+1)+(k+1)=4k+4 件。这里不需要次模性。

因此单列正向数值的原创性风险较高。两人部分宜重点核查任意删除集合族的充要条件、严格反例和非对称额度，引用 Teh 的阈值与交叉相交方法，避免仅凭公式差异判断新颖性。

[Henry Chan Jung 的六件预印本](https://zenodo.org/records/24705146) 讨论两人 EF1 的弱与普通 PO 差异，并明确指出对 Teh 使用微扰可得七件弱 PO 保证。[Mackenzie 与 Suzuki](https://arxiv.org/abs/2607.17811) 已给出八件时连弱 PO 都不能同时满足的例子。弱 PO 只排除所有人同时严格改善，不能与本文主线的全局 PO 混用。

## 检索范围

通过 Exa、alphaXiv 和 GitHub 搜公开文献及代码，回看上述论文的定理或相关原文。关键词包含 Teh、2607.23367、EFk、EF1+PO、strictly increasing、positive marginals、stronger EF1、sEF1、uniformly hidden goods、same good、weak Pareto、few goods、bounded surplus、4k+3、n+2k、n+6、asymmetric budgets。GitHub 通用关键词命中噪声大，按 Teh 论文编号加引号重试后命中本仓库和一份投稿列表。搜 EFk 与 FairDivision 还命中 [formal-papers-2025 的加性苦差事 2-EFX](https://github.com/google-deepmind/formal-papers-2025/blob/c35046c6f54f42487dcdc813a46d326f771723eb/arxiv/2507.19461/README.md)，其模型和目标不同。公开搜索可能漏掉未索引或刚提交的稿件，不能查到未公开成果。

## 检索带来的推论（Lean 已核验）

受 Jung 讨论的扰动方法启发，[FairWeak](../LeanSmallProblems/FairWeak.lean) 对单调估值按字典序使用 (uᵢ(X), |X|)。这使严格包含严格增值，允许任意线性序值域，无须选择微扰大小。新估值下见证公平的删除集对原估值仍有效，原估值下全员严格改善必然在新估值下也全员严格改善。原估值若有人同价却少拿物品，改善可能被第二坐标破坏，所以仅得弱 PO。

- **两人**。Compatible.exists_fair_weak 给出单调估值下的普遍保证。删除族各含空集时，compatible_weak、compatible_weak_dr 证明即使只对自然数值域或其中归一化的单调次模估值要求弱 PO，该判据也必要。反向沿用 Blocked.dominates 的双方严格改善与 represent 的保序次模化。sharp_weak 给出正总额度 a+b 时 m≤2a+2b+3 的精确保证，两个额度均零时只保证 m=0。k=1 对称时即上述七件弱 PO 结果。
- **任意有限正人数**。transfer_weak 保留各份统一删除的见证。shifted_weak 因而把 [分段保证](fair-source.md) 整体移植到允许零边际的单调估值与弱 PO。这是单向推论，多人精确阈值及严格递增普通 PO 下的一般 n+2k 问题仍开放于本项目。
- 专题和全仓 lake build 通过，全仓有原有 Erdos677 开放问题的 sorry 警告。新增模块无 sorry 或 native_decide，导入后检查 9 项仅用 propext、Classical.choice、Quot.sound。Lean MCP 诊断并抽查 sharp_weak 和 shifted_weak 通过。未枚举，未做独立复核或人工核对。
