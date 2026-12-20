# lean-small-problems
AI-assisted Lean 4 formalization attempts on small open problems, using Mathlib

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25010068.svg)](https://doi.org/10.5281/zenodo.25010068)

**存档与引用**：已存档于 Zenodo（v1.4 标题 "Lean formalizations: Erdős 677 boundary case, Erdős 216 (Horton), and five recent arXiv papers (2611.22795, 2611.40845, 2612.10552, 2612.06367, 2612.12249)"，元数据见 [`.zenodo.json`](.zenodo.json)）。引用具体版本请用下表中该版本的 DOI；概念 DOI [10.5281/zenodo.24714305](https://doi.org/10.5281/zenodo.24714305) 总是指向最新版本。

| 版本 | DOI | 对应提交 | 说明 |
| --- | --- | --- | --- |
| v1.4（最新） | [10.5281/zenodo.25243807](https://doi.org/10.5281/zenodo.25243807) | `9f27cd8` | arXiv:2611.40845 按 v2 更新 |
| v1.3 | [10.5281/zenodo.25010068](https://doi.org/10.5281/zenodo.25010068) | `34406bd` | 新增 arXiv:2612.12249 |
| v1.2 | [10.5281/zenodo.24989354](https://doi.org/10.5281/zenodo.24989354) | `1d3c2ec` | 新增 arXiv:2611.40845、2612.10552、2612.06367 |
| v1.1 | [10.5281/zenodo.24717597](https://doi.org/10.5281/zenodo.24717597) | `2bec90f` | 含 arXiv:2611.22795 的 Example 3.1、Example 4.2（论文全部带编号的结果） |
| v1.0.0 | [10.5281/zenodo.24714306](https://doi.org/10.5281/zenodo.24714306) | `66b55d8` | 不含上述两个例子 |

各版本之后的提交不在对应存档内。

## 题目记录

| 题目 | 文件 | 来源 | 形式化陈述出处 | 验证状态 | 使用模型 | 人工核对 |
| --- | --- | --- | --- | --- | --- | --- |
| Erdős #677：`lcm(m+1..m+k) ≠ lcm(n+1..n+k)`（`m ≥ n+k`） | [`LeanSmallProblems/Erdos677.lean`](LeanSmallProblems/Erdos677.lean)、[Erdos677Sums](LeanSmallProblems/Erdos677Sums.lean)、[Erdos677Gcd](LeanSmallProblems/Erdos677Gcd.lean)、[Erdos677Cuts](LeanSmallProblems/Erdos677Cuts.lean)、[Erdos677Match](LeanSmallProblems/Erdos677Match.lean)、[Erdos677Packets](LeanSmallProblems/Erdos677Packets.lean)、[Erdos677Interpolate](LeanSmallProblems/Erdos677Interpolate.lean)、[Erdos677Gap](LeanSmallProblems/Erdos677Gap.lean)、[Erdos677Reflect](LeanSmallProblems/Erdos677Reflect.lean)、[Erdos677Pivot](LeanSmallProblems/Erdos677Pivot.lean)、[Erdos677Overlap](LeanSmallProblems/Erdos677Overlap.lean)、[Erdos677Core](LeanSmallProblems/Erdos677Core.lean)、[Erdos677Bands](LeanSmallProblems/Erdos677Bands.lean)、[Erdos677Radius](LeanSmallProblems/Erdos677Radius.lean)、[Erdos677Crossing](LeanSmallProblems/Erdos677Crossing.lean)、[Erdos677Survival](LeanSmallProblems/Erdos677Survival.lean)、[Erdos677BandMatch](LeanSmallProblems/Erdos677BandMatch.lean)、[Erdos677Lift](LeanSmallProblems/Erdos677Lift.lean)、[Erdos677Neighbors](LeanSmallProblems/Erdos677Neighbors.lean)、[Erdos677Forms](LeanSmallProblems/Erdos677Forms.lean)、[Erdos677Period](LeanSmallProblems/Erdos677Period.lean)、[Erdos677State](LeanSmallProblems/Erdos677State.lean)、[Erdos677Readout](LeanSmallProblems/Erdos677Readout.lean)、[Erdos677Row](LeanSmallProblems/Erdos677Row.lean)、[Erdos677Minor](LeanSmallProblems/Erdos677Minor.lean)、[Erdos677Directions](LeanSmallProblems/Erdos677Directions.lean)、[Erdos677Signal](LeanSmallProblems/Erdos677Signal.lean)、[Erdos677Threshold](LeanSmallProblems/Erdos677Threshold.lean)、[Erdos677Erase](LeanSmallProblems/Erdos677Erase.lean)、[Erdos677Regions](LeanSmallProblems/Erdos677Regions.lean)、[Erdos677Failure](LeanSmallProblems/Erdos677Failure.lean)、[Erdos677OneRow](LeanSmallProblems/Erdos677OneRow.lean) | [erdosproblems.com/677](https://www.erdosproblems.com/677)（Erdős 1979） | 取自 [formal-conjectures `ErdosProblems/677.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean)（`lcmInterval` 定义与 `erdos_677` 陈述逐字照搬） | 主猜想：仅陈述（含 `sorry`，开放问题）；已证明 k ≤ 2、k = 4、边界情形 `m = n+k`（所有 k）、两种表述等价、六频判据、跨段公因数平方界、割不等式、两组匹配、大格插值判据及间距两邻项排除条件等部分结果（见下文） | Claude Opus 5.5（Claude Code 云端会话）、OpenAI Codex（六频判据、整除推广、公因数界、匹配、插值、正反对角线递推、中心带交集、任意半宽配对、窗口精确等式、素数幂排除、周期系数、交点与区域检验） | 旧模块的定义和定理陈述由另一个独立的 Claude 实例阅读核对，该实例从零重新编译、对主要定理运行了 `#print axioms`（2026-11-30）；用户没有逐行审阅 Lean 代码 |
| Erdős #216：k ≥ 7 时 g(k) 不存在（空凸 k 边形，Horton 集） | [`LeanSmallProblems/Erdos216.lean`](LeanSmallProblems/Erdos216.lean) | [erdosproblems.com/216](https://www.erdosproblems.com/216)（状态 disproved；Horton 1983） | 定义照抄 formal-conjectures **未合并的** [PR #6775](https://github.com/google-deepmind/formal-conjectures/pull/6775)（`HasEmptyConvexNGon`、`cardSet`；`ConvexIndep`、`NonTrilinear` 按 `FormalConjecturesForMathlib` 的定义展开） | 已证明：`cardSet_eq_empty`（n ≥ 7 时 `cardSet n = ∅`，即 PR 中的 `erdos_216.variants.horton`）与 `erdos_216`（主问题的否定答案）；`lake build` 通过，无 `sorry`、无 `native_decide`，公理只有 `propext`、`Classical.choice`、`Quot.sound` | Claude Opus 5.5（Claude Code 云端会话） | 定义和定理陈述由另一个独立的 Claude 实例阅读核对，该实例从零重新编译、对主要定理运行了 `#print axioms`（2026-12-01）；用户没有逐行审阅 Lean 代码 |
| 分圆多项式系数的最大间隙（arXiv:2611.22795 Thm 1.1；Ambrosino–Hong–Lee 猜想、Zhang 猜想） | [`LeanSmallProblems/CyclotomicGap.lean`](LeanSmallProblems/CyclotomicGap.lean) | Qi-Yang Zheng, [arXiv:2611.22795](https://arxiv.org/abs/2611.22795)（2026-11-17） | 自己写的（`IsGap`、`maxGap`、`numMaxGaps` 按论文定义；论文未附 Lean 代码） | 已证明：Prop 2.1、Thm 1.1 (i)(ii)（含位置、端点系数、个数 `2⌊p/m⌋`）、两个猜想、Cor 1.2（`m` 奇但有平方因子）、Thm 4.1（`m` 为偶数）、§5 的式 (5.1) 与 Prop 5.1、5.2（零段）；`lake build` 通过，无 `sorry`、无 `native_decide`，公理只有 `propext`、`Classical.choice`、`Quot.sound`。论文全部编号结果均已形式化 | Claude Opus 5.5（Claude Code 云端会话） | 定义和定理陈述由另一个独立的 Claude 实例阅读核对，该实例从零重新编译、对主要定理运行了 `#print axioms`（2026-12-01）（据用户告知，在另一个会话中进行；本仓库没有该次复核的记录）；用户没有逐行审阅 Lean 代码 |
| 消去半群的幂半群同构（arXiv:2611.40845 Thm 3.2、Cor 3.3；回答 García-Sánchez–Tringali 的问题） | [`LeanSmallProblems/PowerSemigroup.lean`](LeanSmallProblems/PowerSemigroup.lean) | Lingxi Li、Salvatore Tringali、Chen Wang，[arXiv:2611.40845](https://arxiv.org/abs/2611.40845)（v1 2026-11-30；v2 2026-12-14） | 自己写的（`large`、`finitary`、`IsHereditaryUnionClosed` 按论文定义；论文未附 Lean 代码） | 按 v2 已证明全部带编号的结果：Examples 1.5、1.6，Prop 2.2（式 (1)；末句只有一个方向成立，另一方向有反例，也已在 Lean 中验证），Prop 2.3（一般 `m ≤ n` 的 Fibonacci 计数），Prop 2.4，Lemma 3.1，Thm 3.2、Cor 3.3（只需一边可消去）；v1 的结果也保留；`lake build` 通过，无 `sorry`、无 `native_decide`，公理只有 `propext`、`Classical.choice`、`Quot.sound` | Claude Opus 5.5（Claude Code 云端会话） | v1 部分的定义和定理陈述由另一个独立的 Claude 实例复核，该实例认为没有问题（2026-12-08，据用户告知，在另一个会话中进行；本仓库没有该次复核的记录）；2026-12-15 按 v2 新增的定理名、陈述和说明由另一个 Claude 实例对照论文 v2 逐条核对，该实例在提交 `9f27cd8`（Zenodo v1.4）上重新编译并检查了公理，未发现问题（2026-12-15，据用户告知，在另一个会话中进行；本仓库没有该次复核的记录）；用户没有逐行审阅 Lean 代码 |
| 有限群共轭类大小之积的下界（arXiv:2612.10552 Thm 1.1；Hida–Kiyota 类大小不等式） | [`LeanSmallProblems/ClassSizeProduct.lean`](LeanSmallProblems/ClassSizeProduct.lean) | Louai Harouni，[arXiv:2612.10552](https://arxiv.org/abs/2612.10552)（2026-12-03） | 自己写的（`classSize`、`classSizeProd`、`commPairs`、`M`、`q` 等按论文定义；论文未附 Lean 代码） | 类大小一侧已证明：Lemma 2.1、Prop 2.2（含严格性）、Thm 1.1 的类大小不等式 `(N/k)^{k/2} ≤ C(G)`（取等当且仅当交换）、Cor 2.3 前两式、Prop 3.2 与 Cor 3.1 的类大小部分、Prop 4.1 的互信息公式、§5 例子的类大小数据。特征标一侧（`D(G) ≤ (N/k)^{k/2}`、`h(G) > 1`、Cor 3.1、Prop 3.2、Prop 4.1 等）是**条件定理**：Mathlib 没有 `Irr(G)`，次数平方和公式等作为假设。Cor 3.3 未形式化。`lake build` 通过，无 `sorry`、无 `native_decide`，公理只有 `propext`、`Classical.choice`、`Quot.sound` | Claude Opus 5.5（Claude Code 云端会话） | 定义和定理陈述由另一个独立的 Claude 实例复核，该实例认为没有问题（2026-12-08，据用户告知，在另一个会话中进行；本仓库没有该次复核的记录）；用户没有逐行审阅 Lean 代码 |
| Tephnadze 单位根和引理的最优常数（arXiv:2612.06367 Theorem 1） | [`LeanSmallProblems/TephnadzeLemma.lean`](LeanSmallProblems/TephnadzeLemma.lean) | Oleksiy Karlovych，[arXiv:2612.06367](https://arxiv.org/abs/2612.06367)（2026-12-01） | 自己写的（`Lambda` 按论文定义；论文未附 Lean 代码） | 已证明：Theorem 1 的上界 `Λ_m(q) ≤ (2/ln 2) ln(1 + min{q, m−q})`、式 (9)、`Λ_m(m−1) = 2 − 2/m`、常数 `2/ln 2` 最优（`IsLeast`）、Tephnadze 原估计（`C_T = 7/2`）；`lake build` 通过，无 `sorry`、无 `native_decide`，公理只有 `propext`、`Classical.choice`、`Quot.sound`。论文全部结果均已形式化 | Claude Opus 5.5（Claude Code 云端会话） | 定义和定理陈述由另一个独立的 Claude 实例复核，该实例认为没有问题（2026-12-08，据用户告知，在另一个会话中进行；本仓库没有该次复核的记录）；用户没有逐行审阅 Lean 代码 |
| Cusick 数字和不等式只在二进制成立（arXiv:2612.12249 Thm 1.1、Thm 4.1、Obs 4.2） | [`LeanSmallProblems/CusickBaseTwo.lean`](LeanSmallProblems/CusickBaseTwo.lean) | Dawid Tarłowski，[arXiv:2612.12249](https://arxiv.org/abs/2612.12249)（2026-12-08） | 自己写的（`s`、`delta`、`HasDensity`、`H`、`c`、`mu`、`IsMedian` 按论文定义；论文未附 Lean 代码） | `b ≥ 3` 的部分全部无条件证明：Thm 1.1、Thm 4.1 中 `b = 3, 4, ≥ 5` 的行及证明中的数值表和三个显式测度、Obs 4.2、无公共中位数、式 (2.1)–(2.6)、(3.1)、(3.2)。`b = 2` 的部分（`T_≤(2) = ∞`、Obs 4.2 的 `b = 2`、公共中位数 ⇔ `b = 2`）是**条件定理**：把已有他人证明的 Cusick 猜想 (1.2) 与 (1.3) 的第二部分作为显式假设 `CusickConjecture`、`CusickLower`。周期计数由内核 `decide +kernel` 检查。`lake build` 通过，无 `sorry`、无 `native_decide`，公理只有 `propext`、`Classical.choice`、`Quot.sound` | Claude Opus 5.5（Claude Code 云端会话） | 定义和定理陈述由另一个独立的 Claude 实例复核，该实例认为没有问题（2026-12-09，据用户告知，在另一个会话中进行；本仓库没有该次复核的记录）；用户没有逐行审阅 Lean 代码 |
| 不连通图归约与单组非零检验 | [HomRouting](LeanSmallProblems/HomRouting.lean)、[HomSlots](LeanSmallProblems/HomSlots.lean)、[证明](notes/hom-routing.md)、[核验](scripts/check-hom-routing.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证明短投影、在检验与次数前提下的分离、按位置计重等十九条。全仓构建通过，仅标准三公理。图论实现、插值和下界仍为纸笔，一般连通情形未解 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 生成树叶子覆盖与边颜色恢复 | [HomBuckets](LeanSmallProblems/HomBuckets.lean)、[证明](notes/hom-buckets.md)、[核验](scripts/check-hom-buckets.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证下降、打包、编码、短检验和条件式合并共八条。全仓构建通过，仅标准三公理。叶子覆盖、图上解码、预算与下界为纸笔，一般情形未解 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 任意挂树、长细分与字典压缩 | [HomDictionary](LeanSmallProblems/HomDictionary.lean)、[证明](notes/hom-dictionary.md)、[核验](scripts/check-hom-dictionary.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证积覆盖、最小例外集、字典压缩及条件式合并等八条。全仓构建通过，仅标准三公理。群论、图上实现、概率与下界为纸笔，保留度数与叶子覆盖限制 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 割点、图块树与例外大块 | [HomBlockTree](LeanSmallProblems/HomBlockTree.lean)、[证明](notes/hom-block-tree.md)、[核验](scripts/check-hom-block-tree.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证细化方向、最低层、流量、双重检验数量界等九条。全仓构建通过，无额外公理。六流见证、图块恢复、字典实现、幂次余量与复杂度推论仍为纸笔，有度数、块体积及竞争层条件 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 大块的联合检验与长细分 | [HomJoint](LeanSmallProblems/HomJoint.lean)、[证明](notes/hom-joint.md)、[核验](scripts/check-hom-joint.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证两层压缩、延后分组、强制接口、候选总数等八条。全仓构建通过，仅标准三公理。图上证明、长细分及复杂度推论仍为纸笔，保留度数、块内叶覆盖及适用层条件 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 叶覆盖反例与链的切口 | [HomRing](LeanSmallProblems/HomRing.lean)、[证明](notes/hom-ring.md)、[核验](scripts/check-hom-ring.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证循环割、叶端下界、核心计数、星形与容量割可比、分链选取等十二条，至多标准三公理。具体图构造、矩阵实现、标签预算和复杂度转移仍为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 小袋链的任意端点配对 | [HomLayers](LeanSmallProblems/HomLayers.lean)、[证明](notes/hom-layers.md)、[核验](scripts/check-hom-layers.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证分隔集相交、距离比较、贪心规范序及带符号联合投影等十一条。全仓构建通过，至多标准三公理。小袋链上任意配对的矩阵实现、预算及复杂度转移仍为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 窄切口和大袋链的分离 | [HomBands](LeanSmallProblems/HomBands.lean)、[证明](notes/hom-bands.md)、[核验](scripts/check-hom-bands.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 陪集、距离带、流与最小割、编号和双重计分等十七条引理已证，全仓构建通过，至多标准三公理。图上的证书、矩阵实现和正幂袋大小的分离界仍为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 任意分支长链的端口置换群 | [HomFrames](LeanSmallProblems/HomFrames.lean)、[证明](notes/hom-frames.md)、[核验](scripts/check-hom-frames.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 群关系复合、传递阶数整除、接缝对齐、轨道与映射等十九条引理已证，全仓构建通过，至多标准三公理。共用矩阵引理、撤去生成树度数限制和宽切口分离界仍为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 切口矩阵与配对重构 | [HomCutRank](LeanSmallProblems/HomCutRank.lean)、[证明](notes/hom-cut-rank.md)、[核验](scripts/check-hom-cut-rank.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 边际恢复、配对反例、整数分解与格基核验等十八条引理已证，全仓构建通过，至多标准三公理。投影格基族、图上实现与联合预算仍为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 整数流、分块唯一性与大分量系数 | [HomFlow](LeanSmallProblems/HomFlow.lean)、[HomPackets](LeanSmallProblems/HomPackets.lean)、[证明](notes/hom-flow.md)、[核验](scripts/check-hom-flow.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证明割流量界、给定端口保持后的分块唯一性、单位根字符和、差分和张成集检测等十九条，全仓构建通过。图与矩阵实现、混合递归及下界为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 多变量局部视图与一般系数相消 | [HomViews](LeanSmallProblems/HomViews.lean)、[证明](notes/hom-views.md)、[核验](scripts/check-hom-views.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证明抽象配对、逐点真实、切片乘积、筛选、线性分离、联合赋值与直线根数七条，全仓构建通过。图实现、不连通目标分离、全局割检验和下界仍为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对与查重，未存档 |
| 线性圈秩图的局部识别和系数相消 | [HomProjection](LeanSmallProblems/HomProjection.lean)、[HomOrbit](LeanSmallProblems/HomOrbit.lean)、[证明](notes/hom-orbit.md)、[核验](scripts/check-hom-orbit.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证明加权投影张量检验、给定前缀费用的预算、完整位置删除下界和闭游走无误报等八条。带结构树、局部视图、矩阵实现、单目标插值及整体下界仍为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对和查重，未存档 |
| 有界度树递归与低圈秩图的系数相消 | [HomForest](LeanSmallProblems/HomForest.lean)、[HomBudget](LeanSmallProblems/HomBudget.lean)、[证明](notes/hom-forest.md)、[核验](scripts/check-hom-forest.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证明有序张量乘积预算、删除引理与相消下界、给定组计费条件的幂次节省，共六条。树与 2 核编码、分量记录、整体分离及复杂度下界仍为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对和查重，未存档 |
| 稀疏乘积的加法代入与删点分量压缩 | [HomSieve](LeanSmallProblems/HomSieve.lean)、[证明](notes/hom-additive.md)、[检查](scripts/check-hom-additive.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 在显式 Family 插值条件下已证明允许同权重的递归和原幂和推论。一般短插值、分量及删点压缩和复杂度推论为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对和查重，未存档 |
| 多轨通道的切口与编号 | [HomStrip](LeanSmallProblems/HomStrip.lean)、[HomOrient](LeanSmallProblems/HomOrient.lean)、[证明](notes/hom-strip.md)、[检查](scripts/check-hom-strip.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证明高度局限、切边预算、轨道单调性及给定条件下的唯一性、顺序传播与两轮筛选。具体图建模、距离公式和下界归约为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对和查重，未存档 |
| 逐方向幂和与图同态组合压缩 | [HomRays](LeanSmallProblems/HomRays.lean)、[HomAugment](LeanSmallProblems/HomAugment.lean)、[证明](notes/hom-rays.md)、[检查](scripts/check-hom-rays.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证明显式 Blocks 假设下的两参数行构造、行数预算、增广路及度数检验。近线性压缩与宽度判据为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对和查重，未存档 |
| 整数分拆与高宽度相消例子 | [HomNewton](LeanSmallProblems/HomNewton.lean)、[证明](notes/hom-rays.md)、[检查](scripts/check-hom-rays.lean) | [DPS 例 3.1 及 §4](https://arxiv.org/pdf/2601.09343#page=10)、Newton 恒等式 | 自写 | 已证明递推形式与星图公式一致。按分拆合并、项数与线性无关性为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对和查重，未存档 |
| 任意重边与带平移的稀疏幂和 | [HomSieve](LeanSmallProblems/HomSieve.lean)、[最大匹配证明](notes/hom-pins.md)、[核验](scripts/check-hom-sieve.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证明给定短插值条件的递归筛选。短插值、矩阵压缩和任意重数下体积至多 n 的公式判据为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对和查重，未存档 |
| 长链的连通装饰与双轨梯子 | [HomPorts](LeanSmallProblems/HomPorts.lean)、[块切分证明](notes/hom-blocks.md)、[核验](scripts/check-hom-sieve.lean) | [DPS §4](https://arxiv.org/pdf/2601.09343#page=14) | 自写 | 已证明单位根筛选、完整团分隔嵌套及给定严格增统计量时的唯一性。长链下界归约及允许不连通竞争项的推广为纸笔 | GPT-6（OpenAI Codex） | 待独立复核、人工核对和查重，未存档 |
| 不规则树枝与接近用满的单侧标签 | [HomWords](LeanSmallProblems/HomWords.lean)、[HomMoments](LeanSmallProblems/HomMoments.lean)、[命题与推导](notes/hom-sparse.md)、[核验](scripts/check-hom-sparse.lean) | [Dwivedi、Pago、Seppelt §4](https://arxiv.org/pdf/2601.09343#page=14)、[Arvind 等 Lemma 2.11](https://theoryofcomputing.org/articles/v015a007/v015a007.pdf)、[OpenAI 小图下界](https://github.com/openai/math/tree/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026) | 自写任意字母表位置隔离、带权非零性、稀疏单项式支持筛选 | 已证明 4 条组合引理，全仓构建通过，仅标准公理。长链树枝下界、稀疏幂和与简单图总体积至多 n 时的公式判据为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意系数下的二分图同态多项式和 | [HomIsolation](LeanSmallProblems/HomIsolation.lean)、[HomChannels](LeanSmallProblems/HomChannels.lean)、[HomLeaves](LeanSmallProblems/HomLeaves.lean)、[推导及适用范围](notes/hom-local.md)、[核验](scripts/check-hom-isolation.lean) | [Dwivedi、Pago、Seppelt §4](https://arxiv.org/html/2601.09343)、[OpenAI 小图下界](https://github.com/openai/math/tree/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026)、[Alderliefste VII.16.9](https://hexagonmath.org/2612.02958v1) | 自写边多重集、带权着色、路径传递与混合幂和 | 已证候选图系数不消失、对角传递及从单变量幂和得到混合幂和等 10 项，全仓构建通过，仅标准公理。局部子式和长链下界为纸笔，线性体积一般情形未解，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 带符号的二分图同态多项式和 | [HomProfile](LeanSmallProblems/HomProfile.lean)、[推导与两份分离证明的比较](notes/hom-profile.md) | [Dwivedi、Pago、Seppelt §4](https://arxiv.org/html/2601.09343) 的线性体积问题，[OpenAI 小图下界](https://github.com/openai/math/tree/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026)、[Alderliefste VII.16.6](https://hexagonmath.org/2612.02958v1) | 自写左右端点函数、有限求值和度数分组 | 已证明秩一求值、乘积代入、按度数加权、复制与两次求值恢复等 6 项。全仓构建通过，仅用标准公理。受限系数与度数条件下的宽度分类为纸笔，一般问题仍待研究，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| k 偶数博弈的回合下界 | [EvenGame](LeanSmallProblems/EvenGame.lean)、[证明与搜索范围](notes/even-game.md) | [天元研讨会问题 4](https://arxiv.org/pdf/2507.03972v1#page=3)、[Barmpalias 等 §5.2](https://arxiv.org/pdf/2304.03030v2#page=18) | 自写有限间隔模型，放宽先手选项，限后手在两端应答 | Lean 已证间隔模型中 k ≥ 2 时后手能答 2k−3 轮及局部计数引理。全仓构建通过，11 项仅用标准公理。原博弈的翻译和 k ≥ 4 时 2k−1 轮的加强为纸笔。k=4 胜负未决，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 两段串的变化间隔 A+ | [英文稿](notes/gill-variable-paper.pdf)、[LaTeX](notes/gill-variable-paper.tex)、[查重对照](notes/gill-prior-art.md)、[主定理及有界判据](LeanSmallProblems/GillVariable.lean)、[矩阵引理](LeanSmallProblems/GillPower.lean)、[最优分差](LeanSmallProblems/GillOptimal.lean)、[原定义核验](scripts/gill/SourceAudit.lean)、[复现](notes/gill-growth.md#最优分差与幂差加强) | [Gill v4](https://arxiv.org/pdf/2402.13376v4) 定义 1.1–1.3、2.1–2.2 的延伸 | 自写 | 已证明对任意 0 < δ₀ < 1，所有 n ≥ 1、0 ≤ δ ≤ δ₀ 有 A_{P,δ}(aⁿbⁿ) ≍ F(n√δ)，常数只依赖 δ₀。状态数有界当且仅当 n²δ 有界。矩阵幂差常数降至 1794，另证 8193 版。固定 k≥2 时最大分差可取到且为 Θₖ(n⁻²)。21 个模块复编，8 个脚本 74 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 已核对近邻文献，未见同一完整结论。解析捷径的 897 只作纸笔推导，待独立审查、人工核对及优先权确认 |
| 双段重复串的状态复杂度 | [主定理](LeanSmallProblems/GillGrowth.lean)、[统一常数与单版本复现](notes/gill-audit.md)、[下界](LeanSmallProblems/GillLower.lean)、[上界](LeanSmallProblems/GillUpper.lean)、[推导与查重](notes/gill-growth.md)、[核验脚本](scripts/gill/Check.lean)、[英文 PDF](notes/gill-two-runs.pdf)、[独立审稿版](notes/gill-review.pdf)、[语义核验](scripts/gill/SourceAudit.lean)、[第二轮材料](notes/gill-review2.txt)、[变化间隔初稿](notes/gill-shrinking.pdf) | [Gill v4 问题 1.4](https://arxiv.org/pdf/2402.13376v4) 的定量延伸 | 自写，沿用 Gill 模块定义 | 已证明 a ≠ b、固定 0 < δ < 1 下最少状态数 A_{P,δ}(aⁿbⁿ) = Θδ((log n)²/log log n)，含对字母表及字母对统一的常数和阈值。十个相关模块复编、四脚本共 34 项仅标准公理。变化间隔见上行，未存档 | GPT-6（OpenAI Codex） | 两轮独立 AI 审阅 7720fa0 六页稿，次轮对照 v4、7afdece 源码、2aa78e9 补充脚本及日志，未见实质性错误。未独立运行 Lean、核验优先权或审查后增统一量词，待人工核对 |
| 两状态与小间隔 | [Lean 证明](LeanSmallProblems/GillSmallGap.lean)、[构造和精确分差](notes/gill-audit.md)、[脚本](scripts/gill/SmallGap.lean) | [Gill v4](https://arxiv.org/pdf/2402.13376v4) 命题 4.8 的非空情形 | 自写，仿射构造源于第二轮审稿建议 | 已证 n+m>0 时零间隔最少 2 状态，n≥1 且 0≤δ<1/(64n²) 时等长两段最少 2 状态。已证该机器在 n≥1 下的精确分差，复编及 6 项公理检查通过，未存档 | GPT-6（OpenAI Codex） | 加强后的证明待独立复核和人工核对 |
| 概率自动复杂度与固定正间隔 | [字母表扩张](LeanSmallProblems/Gill.lean)、[精确分界](LeanSmallProblems/GillGap.lean)、[无界性](LeanSmallProblems/GillBound.lean)、[推导与版本](notes/gill.md)、[独立脚本](scripts/gill/Alphabet.lean) | [Gill v4](https://arxiv.org/pdf/2402.13376v4) 问题 1.4 固定正间隔部分及猜想 4.15，[作者主页稿](https://nowheredense.github.io/PFAcomplexity.pdf) 另有一元反例和推论 4.18 | 自写概率自动机、严格逐串比较和最小状态数，按定义 1.1–1.3、2.1–2.2 | 已证任意固定 0 < δ < 1 时 aⁿbⁿ 无界及带上下文的定量下界。至少二元的原表扩张保留一半间隔，δ = 0 时最小值不变。ab 从二元扩至至少三元时，δ ≥ 1/2 且 δ < 1 则从 2 状态变为 3 状态。其他串的小正间隔依赖性待查。全仓构建通过，24 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 第二轮独立 AI 静态抽查 7afdece 的字母表结论，未见语义问题，待完整复核与人工核对 |
| 有序 top-k 投票的精确阈值 | [精确界](LeanSmallProblems/TopKGolden.lean)、[反例](LeanSmallProblems/TopKBarrier.lean)、[原文定义](LeanSmallProblems/TopKPaper.lean)、[求和引理](LeanSmallProblems/TopKLinear.lean)、[循环票](LeanSmallProblems/TopKVoting.lean)、[推导](notes/top-k-golden.md)、[复核](notes/top-k-review.md) | [Sun–Zhu v2 §6 最后一问](https://arxiv.org/pdf/2607.03564v2)，充分性可由 [Frank–Peters 定理 3](https://arxiv.org/pdf/2608.28340v1#page=11) 推出 | 自写有序票、伪度量、机制下确界和零分母约定。独立给出直接求和证明。循环下界用原文 Corollary 4 | 已证明 2≤k≤n 时最优确定性失真等于 2n/k−1 当且仅当 n≥(3+√5)k/2。最小阈值 Nₖ=⌈(3+√5)k/2⌉−1，N₁=0。全仓构建及五模块隔离重编通过，60 项仅用标准公理，未存档 | GPT-6（OpenAI Codex） | 同会话复核了 df7f420 和 6fdbcfc 的题意及阈值推导，待独立 AI 复核与人工核对 |
| 有序 top-k 的遗漏数与 polar 精确值 | [统一界](LeanSmallProblems/TopKOmissions.lean)、[十人](LeanSmallProblems/TopKTen.lean)、[极限](LeanSmallProblems/TopKPolarLimit.lean)、[漏两人](LeanSmallProblems/TopKTwoOmissions.lean)、[推导](notes/top-k-omissions.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) | 沿用 TopKBiased 的两个上确界，自写精确值和有限误差界 | 已证 s=n−k=3 且 n≥10，或 s≥4 且 29s≤5n+33 时分离。polar 在 (10,7) 为 (9+√353)/8，s=2、n≥7 时为常数，3≤s=o(n) 时收敛至另一常数。全仓构建及隔离重编通过，[85 项](scripts/top-k/CheckOmissions.lean)仅用标准公理。另有 (9,6) 纸笔证明，未形式化，未存档 | GPT-6（OpenAI Codex） | 新结果待独立复核及人工核对 |
| 有序 top-k 每票漏两人时的任意二值测试和分层归约 | [Lean 证明](LeanSmallProblems/TopKBiasTwo.lean)、[推导与例子](notes/top-k-biased-two.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) | 自定义 binaryW、mixedW 和多层半径必要条件 | 已证 n≥7、k=n−2 时二值族及混合族精确值均为 1+2β。任意 biased 值未定。全仓构建通过，[32 项](scripts/top-k/CheckBiasTwo.lean)只用标准公理。固定赢家例子仅纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序 top-k 任意半径的短循环与三选民判定 | [短循环](LeanSmallProblems/TopKCycles.lean)、[三选民](LeanSmallProblems/TopKThreeVoters.lean)、[推导](notes/top-k-cycles.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题 | 沿用 Biased.value、worst，自写失败关系和三选民判定 | 已证每票至多漏两人时高覆盖率失败图无二环、三环。三名选民且 k≥1 时有共同入选者则最优失真≤3，三票两两不交则为 5。全仓构建通过，[35 项](scripts/top-k/CheckCycles.lean)仅标准公理，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序 top-k 每票遗漏两人时的长环必要条件 | [路径](LeanSmallProblems/TopKPath.lean)、[四环](LeanSmallProblems/TopKSquare.lean)、[投影](LeanSmallProblems/TopKProjection.lean)、[归约](LeanSmallProblems/TopKLongCycle.lean)、[推导](notes/top-k-path.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题 | 沿用 Cycles.Edge，自写弱边、投影约束与长环归约 | n≥7 时全体失败必有至少六人简单环。Lean 证明解析引理及以 Local 为前提的归约，四项前提由纸笔与 [21,742 份整数证书](scripts/top-k/Projection.py) 核验。全仓构建通过，[40 项](scripts/top-k/CheckPaths.lean)仅标准公理，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序 top-k 的四个例外名字和共同遗漏计数 | [Hall 分配](LeanSmallProblems/TopKLoad.lean)、[双份票签](LeanSmallProblems/TopKMirror.lean)、[四人界](LeanSmallProblems/TopKCut.lean)、[证明](notes/top-k-cut.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题 | 沿用 Cycles.Edge 和 Biased.value，自写遗漏计数、票签界及截环定理 | n≥7、k=n−2 时有固定赢家能通过在至多四个例外名字外有零点的全部半径测试。已证删至多四点可截断所有失败环，另有等频界。全仓通过，52 项（[16](scripts/top-k/CheckLoad.lean)、[12](scripts/top-k/CheckMirror.lean)、[24](scripts/top-k/CheckCut.lean)）仅标准公理，无 Local 前提，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序 top-k 的联合半径与三个小半径 | [凸包与区间](LeanSmallProblems/TopKJoint.lean)、[三个小半径](LeanSmallProblems/TopKTriple.lean)、[证明](notes/top-k-joint.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题 | 沿用 Biased.value，自写联合投影、费用计数及贪心选择 | n≥4、k=n−2 时固定赢家对所有 L≥1.2 同时有效。至少三人的半径≤赢家半径的 (L−1.2)/(1+L) 倍即保证失真≤1+2L。两模块构建通过，32 项（[21](scripts/top-k/CheckJoint.lean)、[11](scripts/top-k/CheckTriple.lean)）仅标准公理，无 Local 前提，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序 top-k 的任意多个小半径和共同赢家 | [参数定理](LeanSmallProblems/TopKPairs.lean)、[共同赢家](LeanSmallProblems/TopKUnified.lean)、[一致界](LeanSmallProblems/TopKMany.lean)、[证明](notes/top-k-many.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题 | 沿用 Biased.value，自写贪心删除过程、阈值和多零点最坏值 | n≥4、k=n−2、2≤r≤n 时给出随 r 变化的界，n≥2r 时多零点最坏值随 r 一致趋于 3。另有同一赢家的四人例外及三小半径保证。三个模块构建通过，33 项（[原 19 项](https://github.com/WSGMReallyAi/lean-small-problems/blob/7c9e5c7ad416a86e6bd7e948ad8532d6e2fdb812/scripts/top-k/CheckPairs.lean)、[7](scripts/top-k/CheckUnified.lean)、[7](scripts/top-k/CheckMany.lean)）仅标准公理，无 Local 前提，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序 top-k 的双零点界和例外集内的半径 | [局部配对](LeanSmallProblems/TopKBlock.lean)、[半径范围](LeanSmallProblems/TopKWindow.lean)、[证明](notes/top-k-block.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题 | 沿用 Many.W，自写剩余遗漏度、局部计数和半径界 | k=n−2、n≥4 时双零点上界 25/7，r≥3 时为 1+(1+√(4r²+1))/r。另有四人例外与三零点的共同上界 3.4，n≥5 时例外集内可放宽正半径。五个目标模块构建通过，59 项仅标准公理，其中新增 26 项（[20](scripts/top-k/CheckBlock.lean)、[4](scripts/top-k/CheckWindow.lean)、[2](scripts/top-k/CheckPairs.lean)），无 Local 前提，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序 top-k 的共同票型与有限半径模板 | [共同票型](LeanSmallProblems/TopKImage.lean)、[整数化](LeanSmallProblems/TopKSimultaneous.lean)、[有限模板](LeanSmallProblems/TopKAtoms.lean)、[证明](notes/top-k-image.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题 | 自写联合测试的对偶条件、整数分拆和模板，沿用 Biased.W、Many.W | m 项严格测试可行时至多需 m 种选票。固定 n 有与 k 和阈值无关的有限模板，得到每票遗漏两人时的等价判据。三个模块构建通过，45 项（[11](scripts/top-k/CheckImage.lean)、[14](scripts/top-k/CheckSimultaneous.lean)、[20](scripts/top-k/CheckAtoms.lean)）无额外公理。显式坐标界与代数次数为纸笔推论，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序 top-k 的最小反例结构与小规模精确值 | [投影](LeanSmallProblems/TopKSubset.lean)、[置换](LeanSmallProblems/TopKPrice.lean)、[显式权重](LeanSmallProblems/TopKLocalPrice.lean)、[五人和六人](LeanSmallProblems/TopKSmallPolar.lean)、[证明](notes/top-k-price.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题 | 沿用 Biased.W、polarW 和有限模板，自写保留遗漏数的投影、置换判据和五票型构造 | 每票漏两人时五人、六人的 polar 值均为 1+√6。n≥7 的全尺寸等价判据只需七人基例和更大规模的特定置换矩阵。一般等价性仍待解。四模块构建通过，65 项（[18](scripts/top-k/CheckSubset.lean)、[8](scripts/top-k/CheckPrice.lean)、[25](scripts/top-k/CheckLocalPrice.lean)、[14](scripts/top-k/CheckSmallPolar.lean)）仅标准公理或其子集，无 Local 前提，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序 top-k 漏两人的最佳共同上界 | [逐点实现](LeanSmallProblems/TopKRealize.lean)、[统一定理](LeanSmallProblems/TopKAll.lean)、[证明](notes/top-k-all.md)、[选举程序](scripts/top-k/winner.py) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题 | 自写最大值范数嵌入、得分传播与全规模公式，复用有序报告模型 | 一般 k 的 biased 与原模型逐点相等。k=n−2、n≥4 的最佳共同界为 1+2√2，四人三模型取等，五人起至多 3.812。目标构建通过，[新增 39 项](scripts/top-k/CheckAll.lean)及[原配对 20 项](scripts/top-k/CheckBlock.lean)仅用标准公理或其子集，无 Local 前提。五人起的逐规模 polar 等价性待解，Python 算法未形式化，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 固定上榜名单的精确界和有序路径判据 | [极值](LeanSmallProblems/TopKColumn.lean)、[路径](LeanSmallProblems/TopKRoute.lean)、[证明](notes/top-k-column.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的相关变体 | 自写固定名单的重排、零点闭包和带频率路径，沿用 Biased 和 Paper | 已证明任意 k、n≥2 时先固定赢家再重排的 polar 等价性。给出有序票型的取等判据和一般度量充分条件。目标构建通过，[41 项新增](scripts/top-k/CheckColumn.lean)及[21 项原声明](scripts/top-k/CheckPairs.lean)仅标准公理。尚未解决有序漏两人时 n≥5 的等价性，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 有序选票的共享预算流与有限失真 | [Lean](LeanSmallProblems/TopKFlow.lean)、[证明](notes/top-k-flow.md)、[证书](scripts/top-k/flow-seven.json) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的一般度量侧 | 自写相邻边流、负余额与可达性证明，复用 Joint.price_hull 和 Biased.pointwise | 任意有序 top-k 的全局充要条件，每票线性规模，固定赢家示例精确值 3 为纸笔应用。目标构建通过，[33 项声明](scripts/top-k/CheckFlow.lean)仅标准公理。未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 每票遗漏两人时五人起的 3.7 上界 | [Lean](LeanSmallProblems/TopKLink.lean)、[证明](notes/top-k-link.md)、[选人算法](scripts/top-k/winner.py) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的两遗漏子问题 | 自写截断配对、比较比例反推与统一上界，复用 Block、Paths、AllSizes、Flow | n≥5 时一般失真至多 37/10，所有目标共用赢家，每票预算 27/20。目标构建通过，[18 项](scripts/top-k/CheckLink.lean)及[原 20 项](scripts/top-k/CheckBlock.lean)仅标准公理。等价性待解，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 两遗漏的参数门槛与按票型预算 | [Lean](LeanSmallProblems/TopKBridge.lean)、[证明](notes/top-k-bridge.md)、[选人算法](scripts/top-k/winner.py)、[局部例子](scripts/top-k/check-bridge.py) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的两遗漏子问题 | 自写参数化配对、反推、整数障碍与两组局部构造，复用 Link、Block、Flow | n≥5 一般上界 (12+√193)/7，选民数≤16 等情形为 11/3。[43 项声明](scripts/top-k/CheckBridge.lean)仅标准公理。局部构造的实现另有纸笔论证，等价性待解，未存档 | GPT-6（OpenAI Codex） | 待独立复核及人工核对 |
| 两遗漏的失败环与低覆盖人数 | [Lean](LeanSmallProblems/TopKRing.lean)、[证明](notes/top-k-ring.md)、[选人算法](scripts/top-k/winner.py) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的两遗漏子问题 | 预先固定每个候选人的后继。用互斥共同遗漏事件证明低覆盖人数逐步增长，n≥5 上界降至 3.69878。另给出 11/3 的联合必要障碍 |
| 两遗漏的三档末位保护 | [Lean](LeanSmallProblems/TopKPack.lean)、[标量条件的局限](LeanSmallProblems/TopKPackBarrier.lean)、[证明](notes/top-k-pack.md)、[算法](scripts/top-k/winner.py) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) 的两遗漏子问题 | 自写陈述与证明。允许指定目标重合的删边判据，n≥5 上界降至 3.69。OpenAI Codex，Lean 构建通过，41 项声明仅用标准公理，未独立复核或人工核对 |
| 票长与半径复原、双伙伴条件 | [票长](LeanSmallProblems/TopKFold.lean)、[复原](LeanSmallProblems/TopKRestore.lean)、[双伙伴](LeanSmallProblems/TopKPartners.lean)、[推导与样例](notes/top-k-fold.md) | [Sun–Zhu v2 §6 第一问](https://arxiv.org/pdf/2607.03564v2#page=7) | 自写陈述与证明。任意 k 的票长等价和准确联合取值判据，两遗漏时的平均量必要条件。OpenAI Codex，Lean 目标构建通过，52 项声明仅用标准公理，未独立复核或人工核对 |
| 两遗漏的联合保护配额 | [票签与配额](LeanSmallProblems/TopKQuota.lean)、[六份分配](LeanSmallProblems/TopKDonate.lean)、[充要条件](LeanSmallProblems/TopKQuotaCut.lean)、[推导](notes/top-k-quota.md)、[算法](scripts/top-k/quota.py) | [Sun–Zhu v2 §6 第一问](https://arxiv.org/pdf/2607.03564v2#page=7) | 自写陈述与证明。逐票与总配额联合可行的充要条件，11/3 失效的三人必要条件。OpenAI Codex，Lean 目标构建通过，39 项声明仅用标准公理，未独立复核或人工核对 |
| 有序 top-k 投票的 polar metrics 反例 | [每票漏三人](LeanSmallProblems/TopKTwelve.lean)、[两个上确界](LeanSmallProblems/TopKBiased.lean)、[全票型上界](LeanSmallProblems/TopKPolar.lean)、[四组票下界](LeanSmallProblems/TopKNonpolar.lean)、[手算核对](notes/top-k-polar.md) | [Sun–Zhu v2 §6 第 1 问](https://arxiv.org/pdf/2607.03564v2#page=7) | 按原文定义 1、2、4、5 自写两个上确界，复用 TopKPaper。二值半径与核心指示量已证等价 | 已证明否定答案。3≤k、k+3≤n、26n≤30k+15 时 polar 最坏值≤869/250，全部 biased metrics 及一般相容伪度量的最坏值均≥963/277。每票漏三人时另证 n≥12 即可，含 (n,k)=(12,9)。另证 3≤k≤n−3、277n<310k 时 4n/k−1 不可达。全仓构建及隔离重编通过，[76 项类型与公理](scripts/top-k/CheckTwelve.lean)两次输出一致，仅用标准公理，未存档 | GPT-6（OpenAI Codex）、GPT（两层漏选思路） | 独立 AI 复核 86f3ac1 初稿及 cd87d0d 七页稿 PDF，未见主结论错误并提出 12 人加强。新证明和源码待独立复核，待人工核对 |
| 两候选人强弱票的随机化最优失真 | [RandomVoting](LeanSmallProblems/RandomVoting.lean)、[推导](notes/random-voting.md) | [Abbaszadeh 等 §2、§6](https://arxiv.org/pdf/2601.02095v1) 的随机化研究方向 | 自写强制报告、固定单阈值与期望成本模型 | 已证明固定阈值的精确界、直线下界与唯一最优阈值。全仓构建通过，26 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 校准与两条等成本约束 | [基础](LeanSmallProblems/Calibration.lean)、[近似与推广](LeanSmallProblems/CalibrationBounds.lean)、[统一 LP](LeanSmallProblems/CalibrationLP.lean)、[设计](LeanSmallProblems/CalibrationDesign.lean)、[总表](notes/calibration-round2.md)、[全方形](LeanSmallProblems/CalibrationSquare.lean)、[刚性](LeanSmallProblems/CalibrationRigidity.lean)、[政策最优性](LeanSmallProblems/CalibrationMinimax.lean)、[核心复核](notes/calibration-core.md) | Pleiss 等，[NIPS 2017](https://arxiv.org/abs/1709.02012)，定理 1、9 与附录 S5 | 自写有限加权模型、反例和修正判据 | 宽解释反例、合箱及允许重复预测分数的充要判据与窄解释、稳定性、精确校准下最优常数、多群体判据、统一 LP 上界等价、最优政策的分布量词、全方形最小偏差和几何界刚性通过专题构建，标准三公理，未存档 | GPT-6（OpenAI Codex） | 据用户提供的报告，另一 AI 复核了 6498a49 的源码和数学逻辑，认可主要结论并指出合箱问题，后续另有 AI 复核 a94d98d 源码及数学推导，未独立编译。用户转述的复核另覆盖 3211955 源码与推导。另据用户转述，AI 已复核第三稿和 3b9fa35 七模块源码，未独立编译。据用户转述的第四稿复核意见已修订候选稿，七模块仍为 317bb0f，未重复构建，均待人工核对 |
| 独立电荷数与黑洞热响应区域 | [加权界](LeanSmallProblems/ManyChargeHeat.lean)、[求导](LeanSmallProblems/ChargeThermodynamics.lean)、[旋转区间](LeanSmallProblems/ChargeEnvelope.lean)、[静态区间](LeanSmallProblems/ChargeStatic.lean)、[推导与范围](notes/many-charge-heat.md) | [Emparan §6](https://arxiv.org/abs/hep-th/9610170)、[Cvetič 等 §3.4](https://arxiv.org/abs/1806.11134)、[Lu 等式 (7)](https://arxiv.org/abs/2610.35264) | 自写带权乘积模型与精确界 | 固定守恒荷求导、等权正温完整区间、下界随电荷数严格递减及零温代数边界已证。物理对应含任意 n 静态解和四电荷非负 boost 旋转 STU，任意 n 旋转时空存在性未证。全仓构建通过，66 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意多电荷慢旋转与加权静态区间 | [一阶解与比较](LeanSmallProblems/SlowRotation.lean)、[唯一性](LeanSmallProblems/RotationSystem.lean)、[不等电荷](LeanSmallProblems/SparseRotation.lean)、[静态区间](LeanSmallProblems/WeightedStatic.lean)、[推导](notes/slow-rotation.md) | [Emparan](https://arxiv.org/abs/hep-th/9610170)、[Horne–Horowitz §4](https://arxiv.org/abs/hep-th/9203083)、[Qiu 式 (36)–(39)](https://arxiv.org/abs/2101.03034) | 自写无轴子理论约化边值问题和热力学检验 | 已证约化系统唯一性、等大非零电荷的一阶解与 4s=n 判据、总权重至多 1/4 的不等电荷严格比较、带连续性与边界值假设的过零结果、任意正权重静态完整区间。场方程约化与一般一阶存在性为纸笔推导。全仓构建通过，36 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意阶慢旋转的线性化与解析分支条件 | [径向模式与衰减](LeanSmallProblems/RotationModes.lean)、[解析分支](LeanSmallProblems/RotationBranch.lean)、[多场推导与待核对步骤](notes/rotation-orders.md) | [Emparan](https://arxiv.org/abs/hep-th/9610170)、[Yazadjiev §3](https://arxiv.org/abs/1009.2442)、[Herdeiro 等](https://arxiv.org/abs/2506.15798) | 自写静态背景的各模式方程、共同幂权及抽象条件定理 | 已证单极及高阶偶、奇模式零核、幂权屏障、Kerr 二阶检验及解析分支条件定理。具体约化系统收敛性、任意阶算法和时空重建为纸笔证明稿。全仓构建通过，12 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 多电荷任意阶慢旋转级数收敛 | [级数](LeanSmallProblems/RotationSeries.lean)、[逆算子](LeanSmallProblems/RotationConvergence.lean)、[非线性方程](LeanSmallProblems/RotationResidual.lean)、[角矩与主定理](LeanSmallProblems/RotationMoments.lean)、[收敛证明](notes/rotation-convergence.md) | [上轮约化](notes/rotation-orders.md)、[Gilbarg–Trudinger](https://link.springer.com/book/10.1007/978-3-642-61798-0) | 自写幂级数递推、约化残差与幂矩投影 | 已证有界导数算子下四组残差的解析性、线性化、角矩归纳及条件收敛定理，含截断误差与极限方程。具体 Hölder 空间、椭圆同构、紧性与投影输入见纸笔证明。全仓构建通过，45 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意指数耦合矩阵的局部分支与平衡电荷的有限旋转解 | [联合收敛](LeanSmallProblems/RotationCoupling.lean)、[平衡判据](LeanSmallProblems/RotationBalance.lean)、[精确代入](LeanSmallProblems/RotationKerr.lean)、[推导和适用范围](notes/rotation-coupling.md) | [轴向约化](notes/rotation-orders.md)、[Kerr–Newman](https://arxiv.org/abs/1410.6626) | 自写多标量残差、二阶响应与闭式解代数检查 | 已证中性点对角线性化、条件联合解析逆与统一收敛半径、平衡条件代数、Kerr–Newman 通分恒等式。具体椭圆同构、物理约化及分支识别为纸笔论证。全仓构建通过，22 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意非极端 Kerr 背景的多电荷约化分支与标量场符号 | [线性化零核](LeanSmallProblems/RotationJacobi.lean)、[二阶解](LeanSmallProblems/RotationScalar.lean)、[比较原理](LeanSmallProblems/RotationBarrier.lean)、[解析余项](LeanSmallProblems/RotationRemainder.lean)、[证明](notes/rotation-kerr-branch.md)、[交互图](notes/kerr-latitude.html) | [上轮耦合与精确解](notes/rotation-coupling.md)、[Pacilio 式 (24)](https://arxiv.org/abs/1806.10238) | 自写平方和、角平均通量、条件分支与余项比较 | 已证条件解析分支、二阶微分方程、源变号阈值、抽象余项与含端点的比较估计。具体椭圆实现、通量投影和完整解符号的物理应用见纸笔证明。全仓构建通过，27 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 平衡多电荷旋转解的独立扰动与统一延拓 | [平方和](LeanSmallProblems/RotationSplit.lean)、[分支与误差](LeanSmallProblems/RotationBridge.lean)、[例外参数](LeanSmallProblems/RotationExceptions.lean)、[耦合变化](LeanSmallProblems/RotationParameters.lean)、[证明稿](notes/rotation-bridge.md) | [Kerr 分支](notes/rotation-kerr-branch.md)、[精确嵌入](notes/rotation-coupling.md)、[Yazadjiev](https://arxiv.org/abs/1009.2442) | 自写平行与垂直模式、通量零核、紧集邻域和局部行列式判据 | 已证奇异值不超过一时的平方和、条件正则性、统一解析逆、耦合参数联合解析及给定增广矩阵下的有限例外。几何投影、具体 Fredholm 输入和场范数界应用见纸笔证明。全仓构建通过，26 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞电荷展开的半径与线性响应 | [复奇点](LeanSmallProblems/RotationRadius.lean)、[线性响应](LeanSmallProblems/RotationResponse.lean)、[一般半径下界](LeanSmallProblems/RotationCertificate.lean)、[证明稿](notes/rotation-radius.md) | [平衡多电荷分支](notes/rotation-bridge.md)、[显式公式](notes/rotation-coupling.md)、[任意阶收敛](notes/rotation-convergence.md) | 自写割线距离与单根障碍、移位平方和与比较、近似左逆的定量判据 | 已证根函数收敛与分母判据、条件逐点估计、算例数值界、给定算子界的收敛与逐阶误差。整组场的精确半径、方程投影及具体应用见纸笔证明。全仓构建通过，25 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 非零耦合下独立电荷的显式收敛下界 | [势函数](LeanSmallProblems/RotationPotential.lean)、[背景及扭转](LeanSmallProblems/RotationEnergyFrame.lean)、[半径](LeanSmallProblems/RotationEnergyRadius.lean)、[逐阶乘积](LeanSmallProblems/RotationEnergyOrders.lean)、[双电荷算例](LeanSmallProblems/RotationEnergyExample.lean)、[证明稿](notes/rotation-energy.md) | [平衡旋转分支](notes/rotation-bridge.md)、[电荷半径](notes/rotation-radius.md) | 自写带源场与能量比较、非线性上界及求和判据 | 已证抽象势函数估计、背景代数、给定逐阶源界时的绝对收敛和八阶误差。具体约化模型的投影与估计、内部正则性为纸笔论证，未给原加权 Hölder 端点半径。全仓构建通过，34 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 非极端旋转黑洞的轴、视界与四维时空重建 | [角向模式](LeanSmallProblems/RotationLift.lean)、[尾部比较](LeanSmallProblems/RotationEnds.lean)、[场方程](LeanSmallProblems/RotationWeyl.lean)、[角点](LeanSmallProblems/RotationCorner.lean)、[视界](LeanSmallProblems/RotationHorizon.lean)、[证明稿](notes/rotation-spacetime.md) | [能量界](notes/rotation-energy.md)、[Yazadjiev](https://arxiv.org/abs/1009.2442)、[Emparan 与 Reall](https://arxiv.org/abs/0801.3471) | 自写角向模式、尾部比较、分块曲率与坐标变换恒等式 | 已证模式代数、端点比较、Weyl 应力与物质场代数、角点界、一元解析除法和局部坐标恒等式。弱解正则性与完整几何重建为条件纸笔证明。全仓构建通过，38 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 有限旋转下的强耦合、零模式与局部分叉 | [背景界](LeanSmallProblems/RotationStrength.lean)、[比较](LeanSmallProblems/RotationAbsorb.lean)、[算例](LeanSmallProblems/RotationStrongExample.lean)、[谱](LeanSmallProblems/RotationSpectrum.lean)、[消元](LeanSmallProblems/RotationSchur.lean)、[分叉](LeanSmallProblems/RotationCrossing.lean)、[证明稿](notes/rotation-strength.md) | [线性化](notes/rotation-bridge.md)、[能量](notes/rotation-energy.md)、[单场对照](https://arxiv.org/abs/1009.2442) | 自写移位估计、平方根屏障、紧自伴谱与穿越条件 | 已证抽象零核与响应、双电荷条件界、给定试探条件时临界值无穷、穿越和极值引理。具体算子对应及分叉仍为条件纸笔证明。全仓构建通过，32 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 双电荷旋转背景的首个临界耦合 | [谱上端](LeanSmallProblems/RotationFirst.lean)、[径向](LeanSmallProblems/RotationRadialGap.lean)、[角向](LeanSmallProblems/RotationAngularGap.lean)、[夹界](LeanSmallProblems/RotationWindow.lean)、[复算](scripts/rotation_first.py)、[证明稿](notes/rotation-first.md) | [强耦合稿](notes/rotation-strength.md)、[背景](notes/rotation-coupling.md) | 自写谱上端、Riccati 比较、角向转动与精确试探函数 | 已证给定二次型输入时首值在 (3,6.27)，核对径向恒等式、角向估计与积分值的符号。具体几何和谱对应为条件纸笔证明，SymPy 精确积分，全仓构建通过，21 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞的首个零模式和任意有限耦合下的连续选解 | [有限矩阵](LeanSmallProblems/RotationCompression.lean)、[首模](LeanSmallProblems/RotationParity.lean)、[连续选解](LeanSmallProblems/RotationMotion.lean)、[区间程序](scripts/rotation_parity.py)、[证明稿](notes/rotation-parity.md) | [首个临界值](notes/rotation-first.md)、[解析背景](notes/rotation-bridge.md) | 自写比较型配方、谱判据、极点重标度和选解 | 给定比较界与谱输入证明夹界、单重性、反射及可微性障碍，给定重标度解族证明连续选解。双电荷算例 6.265370 < s₁ = s₊ < 6.265383 用 Arb 复算，具体 PDE 及允许杆长或角动量微调的推论为条件证明稿。全仓构建通过，13 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转双电荷黑洞的临界三次项 | [误差](LeanSmallProblems/RotationCubic.lean)、[分支](LeanSmallProblems/RotationCusp.lean)、[程序](scripts/rotation_cubic.py)、[固定系数](scripts/rotation_cubic.txt)、[证明稿](notes/rotation-cubic.md)、[三次近似图](notes/rotation-cusp.html) | [首个零模式](notes/rotation-parity.md)、[变分约化](notes/rotation-strength.md) | 自写能量余量、参数覆盖和连续选解障碍 | 条件证明稿在一个背景固定 h、J 和首个临界耦合，给出所有小电荷变化的局部存在、立方根律及三支解。Arb 复算通过。给定估计与端点条件时的 9 个定理仅标准三公理，全仓构建通过，具体 PDE 与区间程序在 Lean 外，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞首临界点的多电荷分支与反例 | [三阶矩](LeanSmallProblems/RotationCriticalMoments.lean)、[极小点](LeanSmallProblems/RotationKernelLift.lean)、[成对根数](LeanSmallProblems/RotationPairs.lean)、[单形](LeanSmallProblems/RotationSimplex.lean)、[区间程序](scripts/rotation_moments.py)、[固定表](scripts/rotation_moments.txt)、[证明稿](notes/rotation-moments.md)、[折叠示意图](notes/rotation-fold.html) | [临界三次项](notes/rotation-cubic.md)、[线性化](notes/rotation-bridge.md) | 自写加权矩、参数覆盖和任意维主导方程 | 已证任意有限维成对主导方程的 3^r 个根与非退化性、扰动下极小点存在、折叠和单形度数的代数步骤。27 项仅标准三公理，全仓构建与三套区间复算通过。局部几何、场方程和拓扑度应用为条件证明稿，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞与任意耦合矩阵的局部可解性 | [稳定判据](LeanSmallProblems/RotationDecision.lean)、[加权单形](LeanSmallProblems/RotationPivot.lean)、[次临界消元](LeanSmallProblems/RotationDetuning.lean)、[证明稿](notes/rotation-classification.md)、[四电荷交互图](notes/rotation-weights.html) | [多电荷首临界点](notes/rotation-moments.md)、[谱分解](notes/rotation-strength.md) | 自写幂界判据、符号路径及加权矩消元 | 已证给定幂界及余项控制下的最终等价、开方提升、缺口障碍和消元代数。22 项仅标准三公理，全仓构建与三套区间复算通过。物理分类及统一阶数为条件证明稿，一般停机界未知，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞首临界面的有限阶判定与次临界分界 | [停机判据](LeanSmallProblems/RotationCutoff.lean)、[三元代数](LeanSmallProblems/RotationTernary.lean)、[误差与分界](LeanSmallProblems/RotationMixedBound.lean)、[可调示例](notes/rotation-ternary.html)、[精确判定](scripts/rotation_ternary.py)、[恒等式](scripts/rotation_ternary_check.py)、[区间程序](scripts/rotation_window.py)、[固定表](scripts/rotation_window.txt)、[证明稿](notes/rotation-window.md) | [任意矩阵判据](notes/rotation-classification.md)、[多场矩](notes/rotation-moments.md) | 自写三阶容差检验、标准式与误差传递 | 已证给定覆盖下界或缺口后的三阶判据、负轴条件及夹逼等代数。19 项仅标准三公理，全仓构建、符号恒等式与四套区间计算通过。三元分类、同调论证与物理分界为条件证明稿，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转轴放大极限中的耦合方差与最短性 | [距离下界](LeanSmallProblems/RotationAxisCalibrate.lean)、[横向方差](LeanSmallProblems/RotationAxisSpread.lean)、[二次变分](LeanSmallProblems/RotationAxisIndex.lean)、[证明稿](notes/rotation-prism.md) | [放大极限](notes/rotation-profiles.md)、[靶度规](notes/rotation-scale.md)、[极小映射](notes/rotation-direct.md) | 自写上半平面导数、任意有限行二阶矩与试函数判据 | 24 项已证，仅标准三公理，Lean MCP 逐项核验和全仓构建通过。固定比例测地线的最短性、角向稳定性和极限传递含纸笔步骤，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 两条几何曲线与旋转轴放大极限 | [两条曲线](LeanSmallProblems/RotationAxisPair.lean)、[线质量](LeanSmallProblems/RotationAxisLine.lean)、[模式](LeanSmallProblems/RotationAxisModes.lean)、[两极](LeanSmallProblems/RotationAxisEnds.lean)、[证明稿](notes/rotation-profiles.md) | [轨道半径](notes/rotation-orbit.md)、[球壳替换](notes/rotation-scale.md)、[几何](notes/rotation-spacetime.md) | 自写八量恢复、信息损失与线密度条件推论 | 22 项已证，仅标准三公理，Lean MCP 逐项核验和全仓构建通过。线质量二择一、极限与端点条件含纸笔步骤，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转轴的几何判据与单调量 | [阻尼](LeanSmallProblems/RotationAxisDamping.lean)、[轨道半径](LeanSmallProblems/RotationAxisOrbit.lean)、[球壳](LeanSmallProblems/RotationAxisWindow.lean)、[序列](LeanSmallProblems/RotationAxisTrace.lean)、[证明稿](notes/rotation-orbit.md) | [对数间隙](notes/rotation-scale.md)、[轴迹](notes/rotation-rod.md)、[时空重建](notes/rotation-spacetime.md) | 自写应力消元、屏障、球壳与轨道半径的代数及条件序列判据 | 22 项已证，仅标准三公理，Lean MCP 逐项核验和全仓构建通过。跨轴分析、竞争映射、内估计和单位速测地线极限含纸笔步骤，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 普通轴对数增长间隙与任意维源估计 | [球壳](LeanSmallProblems/RotationScaleShell.lean)、[增长率](LeanSmallProblems/RotationScaleRate.lean)、[对偶](LeanSmallProblems/RotationScaleDual.lean)、[通量](LeanSmallProblems/RotationScaleFlux.lean)、[证明稿](notes/rotation-scale.md) | [标量判据](notes/rotation-lens.md)、[边界估计](notes/rotation-edge.md)、[任意维理论](notes/rotation-unified.md) | 自写反演核和扭转代数、条件增长率、对偶比值及混合通量推论 | 23 项已证，仅标准三公理，Lean MCP 逐项核验与全仓构建通过。球面与核分析、物理通量积分和正则性仍有纸笔步骤，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 有限旋转下任意矩阵的普通轴标量判据 | [反演配方](LeanSmallProblems/RotationLens.lean)、[误差](LeanSmallProblems/RotationLensError.lean)、[积分判据](LeanSmallProblems/RotationLensTest.lean)、[证明稿](notes/rotation-lens.md) | [边界判据](notes/rotation-edge.md)、[扭转方程](notes/rotation-twist.md)、[临界分支](notes/rotation-drop.md) | 自写逐方向恒等式、余量和给定积分估计的条件推论 | 15 项已证，仅标准三公理，全仓构建和 Lean MCP 逐条核验通过。跨轴、极大函数、加权积分和标量振幅推论仍有纸笔步骤，未证明处处正则，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 有限旋转极小映射中零电荷场的消失与临界共存 | [联合平方](LeanSmallProblems/RotationDropGram.lean)、[投影余量](LeanSmallProblems/RotationDropMetric.lean)、[变分分界](LeanSmallProblems/RotationDropPhase.lean)、[极限](LeanSmallProblems/RotationDropLimit.lean)、[证明稿](notes/rotation-drop.md) | [直接法](notes/rotation-direct.md)、[轴估计](notes/rotation-edge.md)、[矩阵障碍](notes/rotation-face.md) | 自写正交投影、加权能量、抽象下包络与共存引理 | 23 项已证，仅标准三公理，Lean MCP 诊断抽核及全仓构建通过。竞争者容许性、紧性、阈值连续性与时空推论含纸笔步骤，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 多电荷旋转解的矩阵障碍与分组估计 | [探测方向](LeanSmallProblems/RotationFaceProbe.lean)、[斜率](LeanSmallProblems/RotationFaceSlope.lean)、[二次型](LeanSmallProblems/RotationFaceCone.lean)、[分组](LeanSmallProblems/RotationFacePool.lean)、[证明稿](notes/rotation-face.md) | [前稿联合比较](notes/rotation-joint.md)、[外区与静态比较](notes/rotation-section.md) | 自写变换导数、有限求和、条件斜率判据与整组电磁配对 | 已证 22 项，仅标准三公理，Lean MCP 诊断抽核与全仓构建通过。一般函数到射线条件、支撑集、子问题分类、跨轴与时空应用含纸笔步骤，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 有限旋转的联合比较函数与耦合阈值 | [充要条件](LeanSmallProblems/RotationJointRange.lean)、[强耦合](LeanSmallProblems/RotationJointLog.lean)、[临界限制](LeanSmallProblems/RotationJointSharp.lean)、[多行](LeanSmallProblems/RotationJointMix.lean)、[电磁限制](LeanSmallProblems/RotationJointObstruction.lean)、[证明稿](notes/rotation-joint.md) | [前稿对数比较](notes/rotation-twist.md)、[外轴与分组](notes/rotation-section.md) | 自写六参数比较族、极限测试、平方和与混合误差 | 25 项已证，仅标准三公理。单行逐方向代数测试的可行性等价于 g≤8。Lean MCP 诊断抽核和全仓构建通过。一般电磁函数的凸性、多行误差界、跨轴与重建留在纸笔稿，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 正曲率情形的有限旋转外轴比较 | [配方](LeanSmallProblems/RotationTwistSquare.lean)、[交叉估计](LeanSmallProblems/RotationTwistBudget.lean)、[临界行](LeanSmallProblems/RotationTwistCritical.lean)、[修正](LeanSmallProblems/RotationTwistPatch.lean)、[矩阵检验](LeanSmallProblems/RotationTwistTest.lean)、[推导](notes/rotation-twist.md) | [前稿曲率方法](notes/rotation-section.md)、[轴判据](notes/rotation-edge.md) | 自写微分代数、有限求和、紧集组合引理及负例 | 26 项已证，仅标准三公理，Lean MCP 诊断抽核和全仓构建通过。完整方程、跨轴及切换函数为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 有限旋转的外轴与矩阵判据 | [标架](LeanSmallProblems/RotationAxisCurvature.lean)、[子式](LeanSmallProblems/RotationAxisMinors.lean)、[合并](LeanSmallProblems/RotationAxisComparison.lean)、[静态](LeanSmallProblems/RotationAxisBarrier.lean)、[因果](LeanSmallProblems/RotationAxisCausal.lean)、[恢复](LeanSmallProblems/RotationAxisLift.lean)、[推导](notes/rotation-section.md) | [变分](notes/rotation-direct.md)、[轴](notes/rotation-edge.md)、[端点](notes/rotation-rod.md)、[四维重建](notes/rotation-spacetime.md) | 自写曲率代数、对数函数估计、因果与分组恒等式等 | 34 项已证，仅标准三公理，Lean MCP 诊断抽核和全仓构建通过。几何识别、PDE、共形延拓及事件视界为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 固定尺度的视界两极与变场数屏蔽极限 | [端点比较](LeanSmallProblems/RotationRodComparison.lean)、[平衡](LeanSmallProblems/RotationRodBalance.lean)、[投影判据](LeanSmallProblems/RotationRodScreen.lean)、[推导](notes/rotation-rod.md) | [共同能量](notes/rotation-direct.md)、[边界估计](notes/rotation-edge.md)、[四维重建](notes/rotation-spacetime.md) | 自写差商、Fatou、截断与投影估计等条件定理 | 23 项已证，仅标准三公理，Lean MCP 诊断抽核和全仓构建通过。完整边界正则性、域变形与投影判据的连续估计为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意耦合的轴、视界端点与远端估计 | [角向谱隙](LeanSmallProblems/RotationAxisGap.lean)、[衰减](LeanSmallProblems/RotationAxisDecay.lean)、[势](LeanSmallProblems/RotationAxisPotential.lean)、[判据](LeanSmallProblems/RotationAxisTest.lean)、[远端](LeanSmallProblems/RotationExteriorEnd.lean)、[推导](notes/rotation-edge.md) | [本项目变分问题](notes/rotation-direct.md)、[重建](notes/rotation-spacetime.md) | 自写谱隙、能量与序列条件定理 | 29 项已证，标准三公理，Lean MCP 抽核和全仓构建通过。拼接、正则性、物理识别为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意耦合和有限旋转的共同变分问题 | [直接法](LeanSmallProblems/RotationDirect.lean)、[轴段内部](LeanSmallProblems/RotationRodDecay.lean)、[Gram 序](LeanSmallProblems/RotationCoupledValue.lean)、[强耦合](LeanSmallProblems/RotationScreening.lean)、[推导](notes/rotation-direct.md) | [本项目约化](notes/rotation-coupling.md)、[四维单场背景](https://arxiv.org/abs/1009.2442) | 自写迹估计、极小值条件定理、收缩与强耦合判据 | 34 项已证，标准三公理，Lean MCP 抽核和全仓构建通过。具体紧性、正则性与能量极限为纸笔，轴与远端待证，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 有限旋转下的任意阶耦合展开与矩压缩 | [森林](LeanSmallProblems/RotationForest.lean)、[分层收敛](LeanSmallProblems/RotationForestSeries.lean)、[矩压缩](LeanSmallProblems/RotationMomentCompression.lean)、[最高次矩](LeanSmallProblems/RotationStarMoment.lean)、[四阶](LeanSmallProblems/RotationQuarticForest.lean)、[差分](LeanSmallProblems/RotationForestProbe.lean)、[推导](notes/rotation-forest.md) | [本项目二阶响应](notes/rotation-feedback.md)、[Mathlib 凸包定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Caratheodory.html) | 自写任意阶分层递推、模型比较及有限提取条件定理 | 33 项已证，标准三公理，Lean MCP 抽核与全仓构建通过。具体解析提升、物理连接与树的线性压缩界为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 有限旋转质量比较与多电荷二阶响应 | [Gram 变分](LeanSmallProblems/RotationGramMass.lean)、[二阶分解](LeanSmallProblems/RotationFieldSplit.lean)、[能量界](LeanSmallProblems/RotationMassBounds.lean)、[电势差](LeanSmallProblems/RotationChargeFeedback.lean)、[推导](notes/rotation-feedback.md) | [本项目一阶闭式](notes/rotation-pole.md)、[Iyer–Wald 方法](https://arxiv.org/abs/gr-qc/9403028) | 自写条件质量比较、场合并与响应定理 | 22 项已证，标准三公理，Lean MCP 抽核和全仓构建通过。变分边界项与物理实例为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 有限旋转与独立电荷下的标量响应闭式解 | [移动极点](LeanSmallProblems/RotationPole.lean)、[对数核](LeanSmallProblems/RotationLogKernel.lean)、[代数关系](LeanSmallProblems/RotationAlgebraicSlice.lean)、[推导](notes/rotation-pole.md)、[计算器](scripts/rotation_response.py) | 本项目[Kerr–Newman 约化](notes/rotation-coupling.md)、[Pacilio](https://arxiv.org/abs/1806.10238)、[Herdeiro 等](https://arxiv.org/abs/2506.15798) | 自写算子、积分、闭式与条件性可数例外定理 | 22 项已证，标准三公理，Lean MCP 抽核、全仓构建及独立路径符号检查通过。物理连接、分支及超越性为纸笔，仅耦合一阶，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意指数耦合矩阵下的静态解与小旋转延拓 | [全局逆](LeanSmallProblems/RotationGlobalInverse.lean)、[指数弱式](LeanSmallProblems/RotationExponentialFlow.lean)、[轨道比较](LeanSmallProblems/RotationFlowComparison.lean)、[守恒与质量延拓](LeanSmallProblems/RotationRegularMass.lean)、[证明稿](notes/rotation-flow.md) | 本项目[给定数据问题](notes/rotation-prescribed.md)及[解析增广判据](notes/rotation-bridge.md) | 自写全局逆、弱解、斜率比较与有限例外质量定理 | 20 项已证，仅标准三公理，Lean MCP 抽核和全仓构建通过。具体静态方程及临界分类为纸笔，旋转依赖几何假设，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意多个耦合参数的有限点判据 | [刚性与延拓](LeanSmallProblems/RotationCouplingSimplex.lean)、[比例可变下界](LeanSmallProblems/RotationCouplingLower.lean)、[比例固定下界](LeanSmallProblems/RotationCouplingSigns.lean)、[多轮廓](LeanSmallProblems/RotationCouplingProfiles.lean)、[证明稿](notes/rotation-affine.md) | [本项目 Gram 代入](notes/rotation-unified.md)及[Kunz 等旋转族](https://arxiv.org/abs/hep-th/0606005) | 自写仿射延拓、逐点检验下界与同步分组定理 | 23 项已证，仅标准三公理，Lean MCP 抽核和全仓构建通过。参数计数、误差及八维应用为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞中可同时任意取值的参数 | [视界判据](LeanSmallProblems/RotationSpinDomain.lean)、[无界方向](LeanSmallProblems/RotationFreeSpin.lean)、[固定质量](LeanSmallProblems/RotationFixedBoost.lean)、[证明稿](notes/rotation-spins.md)、[六维交互页](notes/rotation-spins.html) | [Kunz 等 §§3–5](https://arxiv.org/abs/hep-th/0606005)与[本项目多场代入](notes/rotation-unified.md) | 自写显式族的严格负值判据、无界射线、自由子集及单角点检验 | 22 项已证，仅标准三公理，Lean MCP 抽核和全仓构建通过。简单根分类、仿射推广和物理解释为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 给定质量、电荷和角动量的统一局部构造 | [统一半径](LeanSmallProblems/RotationUniformResponse.lean)、[质量反馈](LeanSmallProblems/RotationMassControl.lean)、[指定数据](LeanSmallProblems/RotationPrescribedData.lean)、[证明稿](notes/rotation-prescribed.md) | [本项目统一构造](notes/rotation-unified.md)、[真空线性逆](notes/rotation-vacuum.md)及[Kunz 等的旋转族](https://arxiv.org/abs/hep-th/0606005) | 自写解析响应、反馈逆与归一化数据的抽象定理 | 9 项已证，仅标准三公理，Lean MCP 抽核和全仓构建通过。几何响应、通量和外区为条件性纸笔推导，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意维静态黑洞背景的线性可逆性判据 | [屏障与逆](LeanSmallProblems/RotationVacuumInverse.lean)、[能量与低阶条件](LeanSmallProblems/RotationVacuumGauge.lean)、[证明稿](notes/rotation-vacuum.md) | [Kodama §2 真空球谐方程](https://arxiv.org/abs/hep-th/0403239)及[本项目假设 H](notes/rotation-unified.md) | 自写实幂屏障、紧扰动、径向零模与低阶代数 | 9 项已证，仅标准三公理，Lean MCP 抽核和全仓构建通过。几何约化、椭圆分析及残余规范为纸笔推导，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 多电荷旋转黑洞的统一构造与尺度定理 | [Gram 判据](LeanSmallProblems/RotationGramLift.lean)、[分组](LeanSmallProblems/RotationChargeGroups.lean)、[任意维种子](LeanSmallProblems/RotationBoostSeed.lean)、[不动点](LeanSmallProblems/RotationRowLimit.lean)、[尺度](LeanSmallProblems/RotationDilation.lean)、[程序](scripts/rotation_unified.py)、[输入](scripts/rotation_unified.json)、[记录](scripts/rotation_unified.txt)、[证明稿](notes/rotation-unified.md) | [Kunz 等的高维旋转解](https://arxiv.org/abs/hep-th/0606005)、[Kodama 的微扰唯一性](https://arxiv.org/abs/hep-th/0403239)及[本项目约化模型](notes/rotation-coupling.md) | 自写合并、参数、根与统一估计 | 34 项已证，仅标准三公理，全仓构建通过。精确代入为纸笔推导，任意矩阵的全维结论依赖真空线性逆及正则性条件，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 四维旋转黑洞的两个局部电荷覆盖区间 | [倾斜方向](LeanSmallProblems/RotationTailPolar.lean)、[区间代数](LeanSmallProblems/RotationTwoWindows.lean)、[程序](scripts/rotation_windows.py)、[数据](scripts/rotation_windows.txt)、[交互图](notes/rotation-windows.html)、[证明稿](notes/rotation-windows.md) | [临界曲线合并稿](notes/rotation-collision.md)去掉对称子族尾部小量限制后的延伸 | 自写三次式、尾部消元、符号与间距引理 | 27 项已证，仅标准三公理。全仓构建和指定七电荷例子的 Arb 核验通过。物理约化、区间分类及临界比例为条件证明稿，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞的临界曲线合并与单个强度上的覆盖失效 | [角向方程](LeanSmallProblems/RotationCollision.lean)、[符号与上界](LeanSmallProblems/RotationPuncture.lean)、[程序](scripts/rotation_collision.py)、[数据](scripts/rotation_collision.txt)、[交互图](notes/rotation-collision.html)、[证明稿](notes/rotation-collision.md) | [四次抵消稿](notes/rotation-fifth.md)放宽相邻间距条件后的延伸 | 自写割线、驻值微分、矩与分支不等式 | 20 项已证，仅标准三公理。全仓构建和两个指定例的 Arb 核验通过。物理约化、覆盖分类与统一幂次为条件证明稿，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞的四次抵消与最优局部覆盖半径 | [横向逆](LeanSmallProblems/RotationNodeInverse.lean)、[五次符号](LeanSmallProblems/RotationFifthSign.lean)、[误差](LeanSmallProblems/RotationFifthBounds.lean)、[分支代数](LeanSmallProblems/RotationFourthFold.lean)、[程序](scripts/rotation_fifth.py)、[数据](scripts/rotation_fifth.txt)、[交互图](notes/rotation-fifth.html)、[证明稿](notes/rotation-fifth.md) | [临界曲线稿](notes/rotation-wall.md)和[首临界面稿](notes/rotation-window.md)的延伸 | 自写节点消元、误差传递与分支代数 | 26 项已证，仅标准三公理。全仓构建和外部 Arb 区间核验通过。拓扑、场方程展开、最优幂次和物理推论为条件证明稿，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞的混合电荷项与两条临界曲线 | [混合矩阵](LeanSmallProblems/RotationMixedJet.lean)、[排序](LeanSmallProblems/RotationChargeWall.lean)、[估计](LeanSmallProblems/RotationWallBounds.lean)、[区间程序](scripts/rotation_wall.py)、[交互图](notes/rotation-wall.html)、[证明稿](notes/rotation-wall.md) | [五元稿](notes/rotation-blowup.md)、[首临界面稿](notes/rotation-window.md)的延伸 | 自写配方、核维、根的顺序与部分分离估计 | 24 项已证，仅标准三公理，全仓构建通过。指定七电荷例已作 Arb 求根。一般族的拓扑判定与物理推导是条件证明稿，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞的局部电荷覆盖与五元三次式 | [放大估计](LeanSmallProblems/RotationBlowup.lean)、[多点关系与扰动](LeanSmallProblems/RotationFibers.lean)、[径向族](LeanSmallProblems/RotationHinge.lean)、[七电荷生成器](scripts/rotation_seven.py)、[两参数图](notes/rotation-blowup.html)、[证明稿](notes/rotation-blowup.md) | [首临界面稿](notes/rotation-window.md)、[立方和稿](notes/rotation-circuit.md)的延伸 | 自写统一半径、曲线缺口、七点关系与径向族的部分代数 | 30 项已证，仅标准三公理，全仓构建通过。两组有理框架检查通过。五元满射判据、一般性、拓扑与物理应用为条件证明稿，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞的局部电荷覆盖与立方和的拓扑 | [平方根与缺口](LeanSmallProblems/RotationCircuit.lean)、[轻集矩阵](LeanSmallProblems/RotationLightSets.lean)、[五项比较](LeanSmallProblems/RotationPenta.lean)、[四元程序](scripts/rotation_penta.py)、[固定算例](scripts/rotation_penta_check.py)、[交互例子](notes/rotation-circuit.html)、[证明稿](notes/rotation-circuit.md) | [首临界面判据](notes/rotation-window.md)、Sylvester 五面体表示 | 自写共轭平方根、包含矩阵与五项比较 | 已证缺口和截断代数、包含矩阵的核、根分离逻辑等。22 项仅标准三公理，全仓构建与固定算例通过。任意维共轭立方和的同调分类、四元恢复与物理推论为条件证明稿，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 旋转黑洞的热响应 | [RotatingHeat](LeanSmallProblems/RotatingHeat.lean)、[选题与推导](notes/rotating-heat.md) | [Lu 等式 (7)](https://arxiv.org/abs/2610.35264)、[Cvetič 等式 (3.85)](https://arxiv.org/abs/1806.11134) 及自行推导 | 自写质量模型及旋转推广 | 已证外视界分支、求导、Kerr–Newman 和 Kerr–Sen 的完整归一化区域、成对等电荷 STU 的符号判据与自旋修正。质量公式与第一定律为物理输入。全仓构建通过，24 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 平面量子相关及任意人数闭直角判据 | [矩阵](LeanSmallProblems/CHSHPlane.lean)、[三比特](LeanSmallProblems/CHSHPlaneThree.lean)、[四标签](LeanSmallProblems/CHSHPlaneFour.lean)、[分界](LeanSmallProblems/CHSHSectorSharp.lean)、[加权](LeanSmallProblems/CHSHFrame.lean)、[高维边界](LeanSmallProblems/CHSHSpinBoundary.lean)、[推导与其余源码](notes/chsh-sector.md)、[查重](notes/chsh-priority.md) | [Niu–Griffiths 式 (3.5)–(3.7)](https://arxiv.org/pdf/quant-ph/9810008)、[Schleppy–Soljanin](https://arxiv.org/abs/2608.17201) 及自行推导 | 自写任意维实 Hilbert 空间、任意方向族与标签归属 | 已证两人矩阵充要条件、三比特实现、四标签最优性、任意人数平面两两判据及单对压缩各自等价于闭直角条件、各向同性圆盘上界、等间距三轴标量界和高维取等引理。高维完整分界为纸笔。全仓构建通过，12+80 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| Clifford 方向压缩与加权猜测 | [分支](LeanSmallProblems/CHSHBalance.lean)、[等方框架](LeanSmallProblems/CHSHTight.lean)、[四维间隙](LeanSmallProblems/CHSHFourSpace.lean)、[完整推导与查重](notes/chsh-cap.md) | [Schleppy–Soljanin IV.1](https://arxiv.org/abs/2608.17201)、[Harary](https://doi.org/10.1307/mmj/1028989917) 及自行推导 | 自写 Hilbert 空间几何、加权 Gram 核、对易算符与条件谱证书 | 已证任意维定向和固定分支凸性、分支平方界与球冠迹界、共同有限紧框架双人加权上界、三维 5/6 上界及 d 人总分平方界、给定算符恒等式和本征向量的四维间隙。完整球冠判据、三维极点归约及四维具体构造为纸笔。全仓构建通过，27 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意维 Clifford 普遍压缩与四轴见证 | [接触权重](LeanSmallProblems/CHSHContact.lean)、[体积与噪声](LeanSmallProblems/CHSHVolume.lean)、[谱分块](LeanSmallProblems/CHSHVolumeBlock.lean)、[分类与查重](notes/chsh-volume.md) | 自行推导，相关背景见 [Schleppy–Soljanin](https://arxiv.org/abs/2608.17201) 和[球冠判据](notes/chsh-cap.md) | 自写实内积空间、四轴权重、算符与分支分离 | 已证接触权重存在、二阶抵消、体积增益、抗噪余量及从分块和测量恒等式到单位态分离的条件定理。完整三维闭球冠充要性、四轴归约和 Pauli 实现为纸笔。全仓构建通过，20 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 两接收者各两设置的 Clifford 线性得分 | [谱上界与取等](LeanSmallProblems/CHSHSupport.lean)、[推导与查重](notes/chsh-support.md) | 自行推导，相关背景见 [Masanes 定理 4](https://arxiv.org/abs/quant-ph/0512100)、[McNulty 等](https://arxiv.org/abs/2611.06592) | 自写算符展开、方向体积与谱分块条件 | 已证给定展开与可达分块时的精确谱值，含零根号情形及正交平面标量间隙。两参数归约、张量实现和球冠外四轴推广为纸笔。全仓构建通过，6 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 三维 Clifford 方向的任意接收者加权平方界 | [扰动](LeanSmallProblems/CHSHRankPlane.lean)、[极点](LeanSmallProblems/CHSHRankThree.lean)、[归约](LeanSmallProblems/CHSHRankReduction.lean)、[迹](LeanSmallProblems/CHSHTraceScore.lean)、[投影](LeanSmallProblems/CHSHProjectedSpin.lean)、[低秩界](LeanSmallProblems/CHSHSpinReduction.lean)、[算符定理](LeanSmallProblems/CHSHSpinThree.lean)、[查重](notes/chsh-three.md)、[英文证明](notes/chsh-three-proof.md) | 自行推导。秩限制见 [Chiribella 推论 2](https://arxiv.org/abs/2311.10929)，相关工作见 [Oszmaniec 等引理 7](https://arxiv.org/abs/1609.06139)、[Reid 结果 3](https://arxiv.org/abs/1310.2729) | 自写 Clifford 算符与加权平方测试 | 已证三维加权界、闭球冠推论、任意标签集离散和。恢复单分支及 Pauli 实现为纸笔。全仓构建通过，58 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 完美预测的最小图表示与新报告代价 | [英文稿](notes/chsh-graph.pdf)、[中文说明](notes/chsh-graph.md)、[Lean](LeanSmallProblems/CHSHSharedGraph.lean)、[审计](scripts/chsh/graph.txt) | 延续[无损合并](notes/chsh-loss.md)，参见[图实现](https://arxiv.org/abs/1310.3698)、[互补基认证](https://arxiv.org/abs/1912.03225) | 自写 | 定向构建、重放和 12 项审计通过，完整量子翻译、分量拼接和近似结论含纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 预测预算的无损合并与密度反例 | [英文稿](notes/chsh-loss.pdf)、[中文说明](notes/chsh-loss.md)、[Lean](LeanSmallProblems/CHSHSharedLoss.lean)、[审计](scripts/chsh/loss.txt) | 延续[参数归约](notes/chsh-reduce.md)，使用 [Mermin–Peres 游戏](https://arxiv.org/abs/quant-ph/0404076) | 自写 | 定向构建、重放和 15 项审计通过，量子翻译、TV 与装填极值含纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 向量表与预测测试的变量归约 | [英文稿](notes/chsh-reduce.pdf)、[中文说明](notes/chsh-reduce.md)、[Reduce](LeanSmallProblems/CHSHSharedReduce.lean)、[Density](LeanSmallProblems/CHSHSharedDensity.lean)、[审计](scripts/chsh/reduce.txt) | 延续[向量分支](notes/chsh-cover.md)、[多项预测](notes/chsh-batch.md)和[整表信息量](notes/chsh-tree.md) | 自写 | 两模块定向构建、重放和 14 项公理审计通过，菜单分类和量子误差推论含纸笔步骤，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 重叠预测的整表信息量与多站稳定性 | [英文稿](notes/chsh-tree.pdf)、[中文说明](notes/chsh-tree.md)、[Tree](LeanSmallProblems/CHSHSharedTree.lean)、[审计](scripts/chsh/tree.txt) | 延续短标签，参见 [顺序译码](https://arxiv.org/abs/1303.0808) 和 [条件 Shearer](https://arxiv.org/abs/1909.02383) | 自写正确路径、树上聚合及多站重叠引理 | 模块构建与内核重放通过，11 项仅标准公理。熵、量子实现和整体定理为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 短随机标签与重叠预测的逐项保留 | [英文稿](notes/chsh-tag.pdf)、[中文说明](notes/chsh-tag.md)、[Tag](LeanSmallProblems/CHSHSharedTag.lean)、[审计](scripts/chsh/tag.txt) | 延续分块模拟，参见 [Donald 恒等式](https://arxiv.org/abs/math-ph/0511065) 和 [数据处理](https://ems.press/journals/prims/articles/13174041) | 自写标签核、向量 Bessel 估计与能量转移 | 目标模块构建和重放通过，6 项仅标准公理。熵、谱截断、二元下界和完整定理为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 重叠预测题与完整联合分布的分块模拟 | [英文稿](notes/chsh-stitch.pdf)、[中文说明](notes/chsh-stitch.md)、[Stitch](LeanSmallProblems/CHSHSharedStitch.lean)、[审计](scripts/chsh/stitch.txt) | 延续多项预测，参考 [量子低次测试](https://arxiv.org/abs/2009.12982) 和 [标准形](https://arxiv.org/abs/1403.3971) | 自写抽样、剩余质量及正半定型乘积引理 | 目标模块构建和内核重放通过，9 项仅标准公理。标准形、测量拼接及最终速率为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 多项预测与完整报告的稳定性 | [英文稿](notes/chsh-batch.pdf)、[中文说明](notes/chsh-batch.md)、[Batch](LeanSmallProblems/CHSHSharedBatch.lean)、[Packing](LeanSmallProblems/CHSHSharedPacking.lean)、[审计](scripts/chsh/batch.txt) | 延续非对称预测预算，参考 [König 与 Terhal](https://arxiv.org/abs/quant-ph/0608101) 和 [标准形](https://arxiv.org/abs/1403.3971) | 自写共同报告与超边预算分配引理 | 两模块构建及内核重放通过，15 项仅标准公理。完整概率翻译、标准形、下界构造及无限推广为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 任意非对称预测预算与加权退化度 | [英文稿](notes/chsh-peel.pdf)、[说明与先例](notes/chsh-peel.md)、[Load](LeanSmallProblems/CHSHSharedLoad.lean)、[Peel](LeanSmallProblems/CHSHSharedPeel.lean)、[核验](scripts/chsh/peel.txt) | 延续近似两两预测，参考[加权核](https://arxiv.org/abs/cs/0202039)和[依赖舍入](https://www.cs.umd.edu/~srin/PDF/2006/depround-jou.pdf) | 自写顺序、容量抽样与标记得分引理 | 两模块构建和内核重放通过，15 项仅标准公理。整体双侧界、量子译码、无限情形及二元变体为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 近似两两预测与完整联合律稳定性 | [英文稿](notes/chsh-reverse.pdf)、[中文说明](notes/chsh-reverse.md)、[Reverse](LeanSmallProblems/CHSHSharedReverse.lean)、[核验输出](scripts/chsh/reverse.txt) | 延续共享种子与量子扩张，参考[量子并集界](https://arxiv.org/abs/2103.07827)及[序贯测量](https://arxiv.org/abs/0704.2903) | 自写倒序路径比较和条件扰动估计 | 模块构建及内核重放通过，14 项仅标准公理。完整模型转译、下界和无限扩张为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 共享种子数、两侧输入规模和量子扩张 | [英文稿](notes/chsh-words.pdf)、[查重和说明](notes/chsh-words.md)、[Syndrome](LeanSmallProblems/CHSHSharedSyndrome.lean)、[Copies](LeanSmallProblems/CHSHSharedCopies.lean)、[审计](scripts/chsh/syndrome.txt) | 延续分支覆盖，比较 [Donohue–Wolfe](https://arxiv.org/abs/1506.01119) 和 [Cueto 等](https://arxiv.org/abs/0908.4425) | 自写双向编号、阈值恢复、交集和复制引理 | 两模块定向构建和内核重放通过，18 项仅标准公理。成本渐近、覆盖提升和完整量子扩张为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 一般目标表的分支数与指数下界 | [英文稿](notes/chsh-cover.pdf)、[中文说明](notes/chsh-cover.md)、[交互页](notes/chsh-cover.html)、[Cover](LeanSmallProblems/CHSHSharedCover.lean)、[Count](LeanSmallProblems/CHSHSharedCount.lean)、[Face](LeanSmallProblems/CHSHSharedFace.lean)、[审计](scripts/chsh/cover.txt) | 延续[切片与分支数](notes/chsh-slices.md)，任意观测与候选人轮换 | 自写共同标签检验、有限见证和标量族 | 线性检验与固定预算等价、有限限制等价、标量族精确支撑成本已证。三模块构建及内核重放通过，18 项仅标准公理。多方最坏成本和近似为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 无限输入的切片与最优分支数 | [英文稿](notes/chsh-slices.pdf)、[中文说明](notes/chsh-slices.md)、[交互页](notes/chsh-slices.html)、[Slices](LeanSmallProblems/CHSHSharedSlices.lean)、[Product](LeanSmallProblems/CHSHSharedProduct.lean)、[审计](scripts/chsh/slices.txt) | 延续[任意分组](notes/chsh-blocks.md)，伙伴轮换与无限输入 | 自写全有界切片、有限检验与计数凸组合 | 一致逼近及切片全有界时的下确界、乘法表任意向量分支数最优 TV 已证。两模块构建与内核重放通过，15 项仅标准公理。正可见度和正交表为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 任意分组的共享种子与无限对角表 | [英文稿](notes/chsh-blocks.pdf)、[中文说明](notes/chsh-blocks.md)、[交互页](notes/chsh-blocks.html)、[Blocks](LeanSmallProblems/CHSHSharedBlocks.lean)、[Diagonal](LeanSmallProblems/CHSHSharedDiagonal.lean)、[审计](scripts/chsh/blocks.txt) | 延续[配对行](notes/chsh-pairs.md)，任意分组与名单切换 | 自写局部模式凸包和无限对角表 | 完整奇偶联合律给定表的精确及逐行 TV 判据、无限对角表有限种子最优 TV 已证。两模块构建及内核重放通过，十项仅标准公理。Gram、六行和无限划分为纸笔，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 相关符号下的配对行分类 | [英文稿](notes/chsh-pairs.pdf)、[中文说明](notes/chsh-pairs.md)、[交互图](notes/chsh-pairs.html)、[Pairs](LeanSmallProblems/CHSHSharedPairs.lean)、[PairSlack](LeanSmallProblems/CHSHSharedPairSlack.lean)、[审计](scripts/chsh/pairs.txt) | 延续[非共线补全](notes/chsh-slice.md)，配对行免独立翻号 | 自写符号凸包、向量区间和逐行误差判据 | 完整联合概率的区间判据、半径和任意非负逐行 TV 双检验已证，切换图与球面构造为纸笔。五模块定向构建及内核重放通过，20 项仅标准公理，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 非共线向量补全与误差 | [英文稿](notes/chsh-slice.pdf)、[中文说明](notes/chsh-slice.md)、[交互图](notes/chsh-slice.html)、[Slice](LeanSmallProblems/CHSHSharedSlice.lean)、[Energy](LeanSmallProblems/CHSHSharedEnergy.lean)、[审计](scripts/chsh/slice.txt) | 延续[独立调节](notes/chsh-freedom.md)，允许方向变化 | 自写向量扩张、单表测试和逐行预算 | 单行范围、独立翻号的联合模式、给定区分射线的满球判据、正交测试下的逐行 TV 分类已证。森林、平面与候选公式为纸笔。两模块定向构建及内核重放通过，16 项仅标准公理，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 逐行可见度的独立调节 | [英文稿](notes/chsh-freedom.pdf)、[中文说明](notes/chsh-freedom.md)、[四格交互图](notes/chsh-freedom.html)、[Freedom](LeanSmallProblems/CHSHSharedFreedom.lean)、[Incidence](LeanSmallProblems/CHSHSharedIncidence.lean)、[Box](LeanSmallProblems/CHSHSharedBox.lean)、[Polygon](LeanSmallProblems/CHSHSharedPolygon.lean)、[审计](scripts/chsh/freedom.txt) | 延续[带噪联合律](notes/chsh-noise.md)，推广至各行独立参数 | 自写部分联合律、二元秩、仿射区间和多边形判据 | 有限可调行和零行的端点充要条件、有限整表名额与区间、抽象多边形锥已证。偶环量子对应和极值为纸笔。四模块定向构建及内核重放通过，14 项仅标准公理，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 带噪声的赤道 GHZ 联合分布 | [英文稿](notes/chsh-noise.pdf)、[中文说明](notes/chsh-noise.md)、[三人图](notes/chsh-noise.html)、[Noise](LeanSmallProblems/CHSHSharedNoise.lean)、[Profile](LeanSmallProblems/CHSHSharedProfile.lean)、[审计](scripts/chsh/noise.txt) | 延续[共享切换模型](notes/chsh-cube.md)，相关标量检验见 [Werner–Wolf](https://arxiv.org/abs/quant-ph/0102024) | 自写整表 TV 对偶、候选名额和标量误差判据 | 有限菜单带噪全联合律对偶等价、名额量词、两人首项优化和三人四格判据已证。一般角宽展开、阈值右斜率和名单外消去为纸笔。全仓构建、两模块内核重放通过，9 项仅标准公理，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 赤道 GHZ 完整联合律与候选名单 | [英文稿](notes/chsh-cube.pdf)、[中文说明](notes/chsh-cube.md)、[逐项查重](notes/chsh-cube-audit.md)、[Parity](LeanSmallProblems/CHSHSharedParity.lean)、[Bridge](LeanSmallProblems/CHSHSharedBridge.lean)、[Budget](LeanSmallProblems/CHSHSharedBudget.lean)、[联合律审计](scripts/chsh/parity.txt)、[名单审计](scripts/chsh/budget.txt) | 延续下项，参见 [Kaniewski](https://arxiv.org/abs/1702.06845) 和 [Chan–Xue](https://doi.org/10.4230/LIPIcs.ITCS.2025.35) | 自写 Born 分支、整表有限混合、TV 归约、二设置衔接及名单估计 | 有限种子混合的完整 TV 等价和全员二设置阈值已证。名单误差的最优化和圆盘推导已证，定理 6 整体仍为纸笔。全仓构建、内核重放通过，新增 19 项仅标准公理。未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 赤道 GHZ 的切换阈值与角宽稳定性 | [研究稿](notes/chsh-cube.pdf)、[中文说明](notes/chsh-cube.md)、[离线计算器](notes/chsh-cube.html)、[Cube](LeanSmallProblems/CHSHSharedCube.lean)、[Asym](LeanSmallProblems/CHSHSharedAsym.lean)、[Width](LeanSmallProblems/CHSHSharedWidth.lean)、[审计](scripts/chsh/cube.txt) | 延续下项，参见 [Werner–Wolf](https://arxiv.org/abs/quant-ph/0102024) 和 [Obozinski 等](https://arxiv.org/abs/1110.0413) | 自写向量表、递归符号分支和角宽不等式 | 任意有限人数双设置全员切换阈值、双人非对称向量最短距离、方差及同步下界已证。全仓构建、三模块内核重放通过，11 项仅标准三公理。联合律归约见上行。保序回归及全尺度定理整体拼接为纸笔证明，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| 共享经典种子与单活动量子接收者 | [十页稿](notes/chsh-shared.pdf)、[文献核查](notes/chsh-shared-prior.md)、[说明](notes/chsh-shared.md)、[锥判据](LeanSmallProblems/CHSHSharedModel.lean)、[类型与公理](scripts/chsh/shared.txt) | 延续下列完整联合律。固定误差见 [Busch–Heinosaari](https://arxiv.org/abs/0706.1415)，单因子见 [Yoshino 等](https://arxiv.org/abs/2609.38836) 与 [Chen](https://magazine.gewu-lab.ai/en/journal/accepted-19334) | 自写实 Clifford 模型的有限分支矩与联合分布读出 | 有限分支归并、量子测量实现、对偶上界、两种平面最短距离及胜场检验已证。全仓构建及九模块内核重放通过，38 项仅标准三公理。无限紧性、普适分类、联合 TV 转换及多方平面阈值仍为纸笔论证。已比对公开文献，切换误差优先权未定，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| Clifford 完整联合分布的单活动端压缩 | [研究稿](notes/chsh-joint.pdf)、[说明](notes/chsh-joint.md)、[判据](LeanSmallProblems/CHSHJoint.lean)、[奇偶校验](LeanSmallProblems/CHSHJointParity.lean)、[类型与公理](scripts/chsh/joint.txt) | 自行推导，延续下列相关表问题 | 自写有限情境联合概率及总变差 | 二值精确判据、双端反例、逐情境两倍界、删列重叠界与等号构造已证。五模块内核重放及全仓构建通过，21 项仅标准三公理。一般优化与两倍最优性为纸笔证明，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| Clifford 相关表的单活动端最优误差与稳定性 | [五次方界 PDF](notes/chsh-fifth.pdf)、[证明笔记](notes/chsh-fifth.md)、[Lean](LeanSmallProblems/CHSHSpinFifth.lean)、[新审计](scripts/chsh/fifth.txt)、[定量研究稿 02](notes/chsh-stability.pdf)、[证明版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/3077bae3030f7a0f04e5aad723d4d3ae3c720cb1)、[最优误差](notes/chsh-stability.md)、[对应与查重](notes/chsh-modulus.md)、[稳定性定理](LeanSmallProblems/CHSHSpinModulus.lean)、[类型与公理](scripts/chsh/modulus.txt) | 自行推导，接续下列零误差分类，矩方法参考 [NPA 定理 8](https://arxiv.org/abs/0803.4290) | 自写实对易模型的逐项一致误差 | 最优阈值、有限限制、每轴两项及四轴稳定性已证。双分支将界推进至 D ≤ 1200 D₄^(1/5)，d ≤ 22 D₄^(1/10)。全仓构建通过，本轮 11 模块内核重放通过，51 项仅标准三公理。矩层级仍为纸笔证明，未存档 | GPT-6（OpenAI Codex） | 待独立复核和人工核对 |
| Clifford 相关表的普遍单接收者压缩分类 | [作者自查补充 PDF](notes/chsh-audit.pdf)、[查重与复现](notes/chsh-audit.md)、[四项等价](LeanSmallProblems/CHSHSpinAudit.lean)、[全标量最优误差](LeanSmallProblems/CHSHSpinSharp.lean)、[第二版 PDF](notes/chsh-review.pdf)、[审稿回复与查重](notes/chsh-round2.md)、[量词输出](scripts/chsh/statements.txt)、[标量近似](LeanSmallProblems/CHSHSpinApprox.lean)、[双向命题](LeanSmallProblems/CHSHSpinReview.lean)、[公理检查](scripts/chsh/Review.lean)、[总分类](LeanSmallProblems/CHSHSpinGlobal.lean)、[至多四轴测试](LeanSmallProblems/CHSHSpinLocal.lean)、[物理模型](LeanSmallProblems/CHSHSpinModel.lean)、[几何判据](LeanSmallProblems/CHSHCapCompact.lean)、[独立四轴](LeanSmallProblems/CHSHSpinAxes.lean)、[推导与模块索引](notes/chsh-closure.md) | 自行推导，接续[三维查重](notes/chsh-three.md)及[体积项](notes/chsh-volume.md) | 自写几何、Clifford 算符、离散标签与对易模型 | 已证任意实内积方向空间中普遍压缩等价于张成维数至多三且可定向进 45° 闭球冠。双人各复制至多四轴即可检验。允许无限标签与接收者。另证有限维张成时全标量最优误差判据。27 模块全仓构建通过，187 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核 [初稿正文](https://github.com/WSGMReallyAi/lean-small-problems/blob/11ce5111277d71d2bbe75037c69ff29abcf9a5ee/notes/chsh-review.pdf)未见致命或重大数学缺口，未运行 Lean 或联网查重。修订及代码待独立复核，人工待核对 |
| CHSH 算符刻画与任意接收者设置族 | [算符](LeanSmallProblems/CHSHOperator.lean)、[两比特](LeanSmallProblems/CHSHQubit.lean)、[实现](LeanSmallProblems/CHSHRealization.lean)、[设置族](LeanSmallProblems/CHSHFamilies.lean)、[均值](LeanSmallProblems/CHSHBias.lean)、[证明范围](notes/chsh-operators.md) | [Toner–Verstraete](https://arxiv.org/abs/quant-ph/0611001)、[Woodhead 等式 (212)](https://arxiv.org/abs/2007.16146) 与自行推导 | 自写实内积空间上的对易自伴压缩模型 | 已证算符必要性、两比特显式实现、任意两列设置族三人判据、带符号均值参数刻画与分支公式。标准复空间转换及[任意平面方向的边界](notes/chsh-directions.md)为纸笔。全仓构建通过，56 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| CHSH 量子投影的标量部分 | [CHSHQuantum](LeanSmallProblems/CHSHQuantum.lean)、[推导](notes/chsh-quantum.md)、[查重](notes/chsh-literature.md) | [Toner–Verstraete](https://arxiv.org/abs/quant-ph/0611001)、[Woodhead 等式 (212)](https://arxiv.org/abs/2007.16146) 及自行推导 | 自写共同参数的交叉椭圆条件 | 已证标量三人判据、尖锐例与总分投影。算符推广见上行。全仓构建通过，9 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 任意接收者集合的 CHSH | [CHSHMany](LeanSmallProblems/CHSHMany.lean)、[推导](notes/chsh-many.md) | [Toner §4](https://arxiv.org/abs/quant-ph/0601172) 引出的多人推广 | 自写乘积可测空间上的概率分布，含不可数接收者集合 | 统一构造、任意群体的逐输入最小信号预算、总分区域、最小统一预算与有限路径判据均已证明。全仓构建通过，31 个公开结果仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 双 CHSH 与联合边缘信号预算 | [CHSH](LeanSmallProblems/CHSH.lean)、[推导](notes/chsh.md) | [Toner §4](https://arxiv.org/abs/quant-ph/0601172) 的无信号区域及自行推导的推广 | 自写三方条件概率表与总变差定义 | 非对称预算下四项贡献和总分的精确区域、逐项同时最小值、最小统一预算、零预算等价与无信号区域均已证明。未涉及量子态可达性。全仓构建通过，专题 39 项仅标准三公理，未存档 | GPT-6（OpenAI Codex） | 待独立 AI 复核与人工核对 |
| 两人公平分配与帕累托最优 | [FairDivision](LeanSmallProblems/FairDivision.lean)、[推导](notes/efk-threshold.md) | [Teh §4](https://arxiv.org/abs/2607.23367v1)、[相关 EFk 工作](https://arxiv.org/abs/2607.18220v2) | 自写删除族判据、非对称预算阈值与反例 | 专题构建通过，11 项仅标准三公理，无 sorry。含七件保证及八件反例的存在性，未复现原表或复杂性结果，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 单调估值的统一删除与弱帕累托最优 | [FairWeak](LeanSmallProblems/FairWeak.lean)、[文献对照与证明](notes/fair-literature.md) | [Jung 的两人 EF1 弱 PO 讨论](https://zenodo.org/records/24705146)、[Teh](https://arxiv.org/abs/2607.23367v1) | 自写字典序细化与两人、多人推论 | 全仓构建通过，9 项仅标准公理，本模块无 sorry。两人任意删除族判据与不对称精确界、多人分段保证，效率为弱 PO。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 任意有限人数与物品数的公平规则及 PO 充要判据 | [FairCover](LeanSmallProblems/FairCover.lean)、[集合条件与构造](notes/fair-cover.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写下等值集、分离覆盖和同价重组判据 | 全仓构建通过，仅标准公理，无 sorry。覆盖任意依赖分配与个人下等值集的规则，含统一删除。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 删除预算的一函数表示、联合取值与信息下界，去除两类反例对数项 | [FairDemandOrder](LeanSmallProblems/FairDemandOrder.lean)、[FairDemandFixed](LeanSmallProblems/FairDemandFixed.lean)、[FairDemandRealize](LeanSmallProblems/FairDemandRealize.lean)、[FairDemandRules](LeanSmallProblems/FairDemandRules.lean)、[FairCloneDirect](LeanSmallProblems/FairCloneDirect.lean)、[预算证明](notes/fair-deletion.md)、[反例证明](notes/fair-clone.md) | [Teh 多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸与[本仓库的观察者检查](notes/fair-reserve.md) | 自写固定 PO 分配的无损压缩、联合实现、独立位、检查蕴含与一次扩展，正预算首次失败至多 2kn+5 | 49c7559 全仓构建通过，[70 项](scripts/fair/CheckDemand.lean)和[原 59 项](scripts/fair/CheckClone.lean)仅用标准公理或无公理，专题无 sorry。一般精确阈值待定，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 两类偏好的递推反例与人均首次失败上界 2k | [FairCloneStep](LeanSmallProblems/FairCloneStep.lean)、[FairCloneTypes](LeanSmallProblems/FairCloneTypes.lean)、[FairCloneDensity](LeanSmallProblems/FairCloneDensity.lean)、[证明和索引](notes/fair-clone.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[单件备用构造](notes/fair-reserve.md) | 自写两类偏好的递推与物品复用、十人反例、极限严格改进和新取等判据 | 全仓构建通过，[59 项](scripts/fair/CheckClone.lean)仅用标准公理或无公理，专题无 sorry。一般精确值未定，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 任意多对共用一件的反例、异质预算和观察集合的联合判据 | [FairReserveDensity](LeanSmallProblems/FairReserveDensity.lean)、[FairReserveTests](LeanSmallProblems/FairReserveTests.lean)、[构造与模块索引](notes/fair-reserve.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[此前的个人认可模型](notes/fair-access.md) | 自写分组计数引理、单件反例、人均上界取等判据与固定偏好的全检查族分类 | 全仓构建通过，[97 项](scripts/fair/CheckReserve.lean)仅用标准公理或无公理，专题无 sorry。一般人均上界降至 2k+3/2，精确值未定，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 个人认可集合的正预算分类、任意人数反例与人均上界 | [FairAccessRange](LeanSmallProblems/FairAccessRange.lean)、[FairLabelImage](LeanSmallProblems/FairLabelImage.lean)、[FairLabelUpper](LeanSmallProblems/FairLabelUpper.lean)、[FairLabelDensity](LeanSmallProblems/FairLabelDensity.lean)、[局部检验与推导](notes/fair-access.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[全体认可模型](notes/fair-pool.md) | 自写认可次数的联合取值、两人组模型的精确保证、一般反例上界及局部 PO 紧界 | 全仓构建通过，[130 项](scripts/fair/CheckAccess.lean)仅标准公理或无公理，专题无 sorry。部分零预算情形和一般精确阈值未定，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多件可替代共用品的奇偶判据、最小删除预算与局部 PO 检验 | [FairPoolMinimum](LeanSmallProblems/FairPoolMinimum.lean)、[FairPoolLarge](LeanSmallProblems/FairPoolLarge.lean)、[FairPoolWidth](LeanSmallProblems/FairPoolWidth.lean)、[FairPoolSharp](LeanSmallProblems/FairPoolSharp.lean)、[公式和证明](notes/fair-pool.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[多来源模型](notes/fair-flow.md) | 自写多件偏好族的任意预算充要条件、个人指定判据与一般需求上限的紧界 | 全仓构建通过，[120 项](scripts/fair/CheckPool.lean)仅用标准公理或无公理，专题无 sorry。跨组预定转移仅部分构造，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多来源转移的联合可行域、最小删除预算与局部 PO 判据 | [FairFlowMargins](LeanSmallProblems/FairFlowMargins.lean)、[FairFlowMinimum](LeanSmallProblems/FairFlowMinimum.lean)、[FairFlowTest](LeanSmallProblems/FairFlowTest.lean)、[公式及模块索引](notes/fair-flow.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[单来源模型](notes/fair-share-range.md) | 自写多来源充要条件、收支向量实现、预算公式及一般局部判据 | 全仓构建通过，[73 项](scripts/fair/CheckFlow.lean)仅标准公理，专题无 sorry。中央物品跨组、实际预算 0 至 k 时给出完整判据。一般模型的检验组数界紧性仅纸笔，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 共享物品偏好族的组数分界与任意有限维接收向量 | [FairShareRange](LeanSmallProblems/FairShareRange.lean)、[FairShareQuotas](LeanSmallProblems/FairShareQuotas.lean)、[构造与模块索引](notes/fair-share-range.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[四人构造](notes/fair-shared.md) | 自写组数充要条件、单来源去向判据与联合件数实现 | 全仓构建通过，60 项仅标准公理，专题无 sorry。固定此族偏好，正预算下至少三组恰为有解条件。完整刻画一组转出中央物品时的接收向量。一般偏好阈值仍未知，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 四人共用一件物品与普通 EFk 的反例上界 | [FairFourBound](LeanSmallProblems/FairFourBound.lean)、[FairOrdinaryBound](LeanSmallProblems/FairOrdinaryBound.lean)、[FairObservers](LeanSmallProblems/FairObservers.lean)、[构造与证明索引](notes/fair-shared.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[sEF1](https://arxiv.org/abs/1907.02583) | 自写共用物品构造、观察人数参数及任意人数反例界 | 全仓构建通过，83 项仅标准公理，专题无 sorry。每四人较两人拼接省一件，普通 EFk 亦成立。正预算统一 EFk 的人均极限至多 2k+7/4，严格低于两人，精确值未知，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 统一 EFk 与 PO 的反例拼接、首次失败阈值和人均极限 | [FairJoin](LeanSmallProblems/FairJoin.lean)、[FairEntrant](LeanSmallProblems/FairEntrant.lean)、[FairThreshold](LeanSmallProblems/FairThreshold.lean)、[FairDensity](LeanSmallProblems/FairDensity.lean)、[FairPeriod](LeanSmallProblems/FairPeriod.lean)、[证明与索引](notes/fair-join.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[sEF1](https://arxiv.org/abs/1907.02583) | 自写投影、反例扩张、三参数区间判据、临界比值与递推等价条件 | 全仓构建通过，64 项仅标准公理，专题无 sorry。任意 n≥2、k≥0 的首次失败件数有限且对人数次可加。正预算的人均极限数值待定，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 统一 EFk、人口区间与逐包预算 | [FairPopulation](LeanSmallProblems/FairPopulation.lean)、[FairBudgetBox](LeanSmallProblems/FairBudgetBox.lean)、[FairBudgetBalance](LeanSmallProblems/FairBudgetBalance.lean)、[FairRateRegion](LeanSmallProblems/FairRateRegion.lean)、[推导与模块索引](notes/fair-budget.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[sEF1](https://arxiv.org/abs/1907.02583) | 自写人口区间判据、全人数预算上下界、向量计数和独立调节条件 | 全仓构建通过，58 项仅标准公理，专题无 sorry。任意人数至多 13 件的统一 EF5 与 PO 归约为三人十三件。有补偿假设时允许任意有限 n、m，预算可逐包不同。无条件 n+10 未解，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 统一 EFk、单层替换与冲突补偿 | [FairOneLayer](LeanSmallProblems/FairOneLayer.lean)、[FairOutside](LeanSmallProblems/FairOutside.lean)、[FairSafeCore](LeanSmallProblems/FairSafeCore.lean)、[FairPackageOrder](LeanSmallProblems/FairPackageOrder.lean)、[FairRates](LeanSmallProblems/FairRates.lean)、[证明与模块索引](notes/fair-layer.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[sEF1](https://arxiv.org/abs/1907.02583) | 自写单层替换序、无排序反例结构和补偿判据 | 全仓构建通过，58 项仅标准公理，专题无 sorry。任意人数 m≤n+2k 时，只需在 k 件层同意替换方向。另有任意 n、m 的补偿充分条件。无条件 n+10 未解，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 统一 EFk、两份替代包与任意重分配 | [FairTwinHall](LeanSmallProblems/FairTwinHall.lean)、[FairTwin](LeanSmallProblems/FairTwin.lean)、[FairBand](LeanSmallProblems/FairBand.lean)、[FairConsensus](LeanSmallProblems/FairConsensus.lean)、[FairPrivate](LeanSmallProblems/FairPrivate.lean)、[14 个模块与推导](notes/fair-twins.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸、[sEF1](https://arxiv.org/abs/1907.02583) | 自写换包、共同缺口、局部排序与个人例外条件 | 全仓构建通过，71 项仅标准公理，专题无 sorry。给出任意 n、m 的统一 EF1 及一般 k 与全局 PO 的充分条件。n+10 可豁免一人，其余人六件严格胜三件即可，无条件情形未解，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 任意部分分配的 Hall 缺口、共同效用下界与失败包主人 | [FairAllMenus](LeanSmallProblems/FairAllMenus.lean)、[FairOwner](LeanSmallProblems/FairOwner.lean)、[FairQuota](LeanSmallProblems/FairQuota.lean)、[FairOwnerPacking](LeanSmallProblems/FairOwnerPacking.lean)、[FairReversal](LeanSmallProblems/FairReversal.lean)、[推导与例子](notes/fair-owner.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写极小人群、临界门槛、每人失败见证及估值判据 | 全仓构建通过，32 项仅标准公理，专题无 sorry。任意 n、m 无解迫使每人分别在共同下界上持有失败包。两人通过三件对五件检验即保证 n+10 的统一 EF5 与全局 PO。无条件 n+10 仍待证，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多人联合保护、首选包交叠与补物品匹配 | [FairCoalition](LeanSmallProblems/FairCoalition.lean)、[FairOverlap](LeanSmallProblems/FairOverlap.lean)、[FairSupplements](LeanSmallProblems/FairSupplements.lean)、[FairCollisions](LeanSmallProblems/FairCollisions.lean)、[推导与例子](notes/fair-collisions.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写联合换手、首选包冲突、Hall 缺口和分层估值判据 | 全仓构建通过，核查 26 项仅标准公理，专题无 sorry。反例须同时有首选冲突和补品缺口（d≤k、3d≤k+10），分层条件下任意 k 的 n+2k 允许两种较差补法。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 任意 k 的闲置物品计数与三件比较判据 | [FairWeight](LeanSmallProblems/FairWeight.lean)、[FairReserve](LeanSmallProblems/FairReserve.lean)、[FairDemand](LeanSmallProblems/FairDemand.lean)、[FairTiered](LeanSmallProblems/FairTiered.lean)、[证明及应用](notes/fair-demand.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写路径计数、指定一人优先选择、严格 Hall 与多件比较判据 | 全仓构建通过，核查 28 项均仅用标准公理，本专题无 sorry。排除两件上限参考分配经严格提升后余两件的失败。三件判据放宽 n+10 的 Hall 检验，含一名偏好自由的分层估值应用。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多包换手与任意 k 的单件排序判据 | [FairTrace](LeanSmallProblems/FairTrace.lean)、[FairColors](LeanSmallProblems/FairColors.lean)、[FairFavorites](LeanSmallProblems/FairFavorites.lean)、[FairCrowd](LeanSmallProblems/FairCrowd.lean)、[推导与索引](notes/fair-crowd.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写严格改善路径、混合来源、单件筛选和严格 Hall 条件 | 全仓构建通过，33 项仅用标准公理，本专题无 sorry。任意 k 的条件性 n+2k 界。可互异匹配并列最爱时 m≤2n+k−1 保证统一 EFk 和全局 PO，n≤k 时可到 2n+k。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 任意人数 n+8 与一般 k 的乘积界 | [FairSurplus](LeanSmallProblems/FairSurplus.lean)、[FairEightAll](LeanSmallProblems/FairEightAll.lean)、[FairDescent](LeanSmallProblems/FairDescent.lean)、[证明与索引](notes/fair-descent.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写匹配、循环缩包、保留一包的优化和上限下降 | 全仓构建通过，核查 68 项仅标准公理，本专题无 sorry。任意有限正人数 m≤n+8 的统一 EF4 与全局 PO。一般 k≥1 保证 m≤n+k+min(k,⌊√(4k+11)⌋−1)，另有利用人数的乘积判据。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多单件匹配、循环交换和两个例外包 | [FairGroups](LeanSmallProblems/FairGroups.lean)、[FairObstruction](LeanSmallProblems/FairObstruction.lean)、[推导和模块索引](notes/fair-routes.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写单件可达性、双路径换手、局部优化与计数 | 全仓构建通过，核查 59 项仅标准公理，本专题无 sorry。任意人数 n+8 的条件性统一 EF4 与 PO，含仅用单件排序的三组判据。反例必须有两个原多件包合计八件。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 替代包和空位的联合重组 | [FairSingle](LeanSmallProblems/FairSingle.lean)、[FairJoint](LeanSmallProblems/FairJoint.lean)、[FairRelease](LeanSmallProblems/FairRelease.lean)、[证明与模块索引](notes/fair-joint.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写联合重组、真子集循环交换与局部优化 | 全仓构建通过，核查 47 项仅标准公理，本专题无 sorry。四人至多十二件无条件统一 EF4 与 PO。n≥4、(n−2)²≤k+2 时保证 m≤n+k+min(k,⌊√(4k+11)⌋−1) 件统一 EFk 与 PO。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 单件换手与多人归约 | [FairDetach](LeanSmallProblems/FairDetach.lean)、[FairRestart](LeanSmallProblems/FairRestart.lean)、[推导](notes/fair-detach.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写空位安全集、同时分离多位单件持有人与缩小问题的起点构造 | 全仓构建通过，核查 28 项仅标准公理，本专题无 sorry。任意人数 n+8 件的条件性统一 EF4 与 PO，四人十二件的偏好条件已在后续联合重组中去掉。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 受限分配与统一删除的多人下界 | [FairCap](LeanSmallProblems/FairCap.lean)、[FairFrontier](LeanSmallProblems/FairFrontier.lean)、[FairThree](LeanSmallProblems/FairThree.lean)、[证明](notes/fair-frontier.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写受限极大化、循环交换与起点重组 | 全仓构建通过，仅标准公理，无 sorry。每个固定 n≥3 有无穷多预算点提升一件，三人十一件统一 EF4 与 PO 无条件成立。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 分别留空的重组引理与三人最大包限制 | [FairRematch](LeanSmallProblems/FairRematch.lean)、[推导](notes/fair-rematch.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写任意人数重组证书、覆盖推论与三人拆分证明 | 全仓构建通过，仅标准公理，无 sorry。三人 m=3r+2、k=2r−2、r≥3 时，若无解则每个 Best 最大包恰为 r+1，所有完整 PO 弱改善满足拆分限制。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多人公平分配在 n+8 件时的形状限制 | [FairEight](LeanSmallProblems/FairEight.lean)、[FairShift](LeanSmallProblems/FairShift.lean)、[FairSource](LeanSmallProblems/FairSource.lean)、[FairBoundary](LeanSmallProblems/FairBoundary.lean)、[推导](notes/fair-eight.md) | [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) 的延伸 | 自写放宽乘积界后的结构定理与局部可达论证 | 全仓构建通过，仅标准公理，无 sorry。若所选 PO 分配统一 EF4 失败，多件包仅可能 6、2、2、2 或 7、2、2。尚未消除例外。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多人公平分配的空位可达人数与统一删除 | [FairSource](LeanSmallProblems/FairSource.lean)、[FairShift](LeanSmallProblems/FairShift.lean)、[FairReach](LeanSmallProblems/FairReach.lean)、[推导](notes/fair-source.md) | [Teh 文末多人问题](https://arxiv.org/abs/2607.23367v1) | 自写可省略起点计数、乘积条件与分段公式 | 全仓构建通过，核查 21 项仅标准公理，本专题无 sorry。任意 n 人至 n+6 件的统一删除 EF3 与 PO，任意 k≥1 保证至 n+k+min(k,⌊√(4k+7)⌋−1)，固定人数另有加强。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多人公平分配的补齐与交换 | [FairReach](LeanSmallProblems/FairReach.lean)、[FairBoundary](LeanSmallProblems/FairBoundary.lean)、[推导](notes/fair-exchange.md) | [Teh 文末多人问题](https://arxiv.org/abs/2607.23367v1) | 自写可达性、候选块交换、乘积条件与分段公式 | 全仓构建通过，24 项仅标准公理，本专题无 sorry。任意 n 人至 n+4 件的统一删除 EF2 与 PO，任意 k≥1 保证至 n+k−1+⌊√(4k+3)⌋，固定人数另有加强。未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多人公平分配的无条件分段下界 | [FairGrowing](LeanSmallProblems/FairGrowing.lean)、[公式与证明](notes/fair-growing.md) | [Teh 文末多人问题](https://arxiv.org/abs/2607.23367v1) | 自写乘积条件及任意 n、k 的保证件数公式 | 统一删除 EFk 与 PO。全仓构建通过，18 项新增结果仅标准三公理，本专题无 sorry。无条件保证达 n+k−2+⌊√(4k+7)⌋，n²≤k+1 时提高或持平至 2n+k−2+⌊(k+1)/n⌋。一般 n+2k 待证，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多人公平分配的最少删除数与人数归约 | [FairCost](LeanSmallProblems/FairCost.lean)、[FairLift](LeanSmallProblems/FairLift.lean)、[FairPadding](LeanSmallProblems/FairPadding.lean)、[推导](notes/fair-cost.md) | [Teh 文末多人问题](https://arxiv.org/abs/2607.23367v1) | 自写超可加权重判据、两档物品分组、核心分配提升 | 全仓构建通过，17 项新增结果仅标准三公理，本专题无 sorry。n+2k 和 n+4k+1 均为带条件的存在性保证，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多人公平分配的分块与新增参与者 | [FairBlocks](LeanSmallProblems/FairBlocks.lean)、[FairPadding](LeanSmallProblems/FairPadding.lean)、[推导](notes/fair-blocks.md) | [Teh 文末多人问题](https://arxiv.org/abs/2607.23367v1) | 自写多空位交换、两个充分条件及加人构造 | 专题构建通过，八项仅标准三公理，无 sorry。n+2k 有附加条件，未得一般上界，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 多人公平分配 | [FairMany](LeanSmallProblems/FairMany.lean)、[FairFive](LeanSmallProblems/FairFive.lean)、[FairTwoExtra](LeanSmallProblems/FairTwoExtra.lean)、[推导](notes/fair-extra.md) | [Teh 结尾的多人问题](https://arxiv.org/abs/2607.23367v1) | 自写统一删除条件与充分判据 | m≤n+k+1（k≥1）的统一删除 EFk 与 PO、一般充分条件及三人五件专题构建通过，含任意 n 人至多 n+2 件的 EF1 与 PO，九项仅标准三公理，无 sorry。精确阈值未解决，未存档 | GPT-6（OpenAI Codex） | 独立 AI 复核与人工核对均待进行 |
| 重标号乘法表的五格图案 | [基础定义和 p = 2 特例](LeanSmallProblems/RingPatterns.lean)、[其余模块](LeanSmallProblems/RingPatterns/) | Manny Villegas, [arXiv:2612.25891v1](https://arxiv.org/html/2612.25891v1#S1) | 按论文自写 | 定理 1、引理 2、3、定理 4、推论 5 及计数已证明。专题模块编译通过，主定理仅用标准三公理 | GPT-6（OpenAI Codex） | 据用户提供的复核报告，另一 AI 已独立验证 `f1487be` 的定理 1（p = 2）。其他模块待独立复核。待人工核对 |

## Erdős #677 详细说明

记 `M(n,k) = lcm(n+1, …, n+k)`，`P(m) = (m+1)⋯(m+k)`，`d = m − n`。问题：两个区间不相交时，`M(m,k)` 能否等于 `M(n,k)`？整体仍是**开放问题**。工作笔记见 [`notes/erdos677.md`](notes/erdos677.md)。

### 任意长度的六频判据（2026-12-20）

[Erdos677Sums](LeanSmallProblems/Erdos677Sums.lean) 把两个起点的比较归约到素数窗口 $(2k,2.02k]$ 上六个一维余弦和。若每个和的绝对值至多为窗口素数个数的 $1/28$，至少 $1/32$ 的窗口素数只整除一边。专题构建通过，新增 10 项公开定理只用标准三公理。原猜想仍有 `sorry`。

[纸笔推导](notes/erdos677-sums.md) 结合素数定理、Suzuki 引理 7 和 Erdős–Turán 不等式得到更大的排除范围。存在绝对常数 $c>0$，当 $k$ 充分大、$m\ge n+k$、$\ell\ge k$ 且 $\min(n,m-n)\le\exp(c(\log k)^{3/2}/\sqrt{\log\log k})$ 时，右段的 $M(m,\ell)$ 不整除左段的 $M(n,k)$。Lean 的 `exclude`、`exclude_dvd` 定理以所需的有限范围估计为显式假设。渐近估计尚未形式化，未求显式阈值。

### 跨段公因数与乘积比（2026-12-20）

[Erdos677Gcd](LeanSmallProblems/Erdos677Gcd.lean) 的 `eq_iff_matrix` 给出任意两段的公因数矩阵判据。`cross_square` 证明若 $k\ge2$、$m\ge n+k$ 且两段最小公倍数相等，令 $L=\operatorname{lcm}(1,\dots,k)$，则任取右段 $x$、左段 $y$ 都有 $\gcd(x,y)^2\le L^3(x+y)$，包括首项抵消的情形。专题构建通过，14 项公开定理只用标准三公理。

[高阶纸笔推导](notes/erdos677-gcd.md) 给出依赖 $k$ 的显式阈值。超过阈值的反例必须有至少 $k^2$ 种共同素因子，两段乘积之比也不能是有理数的 $h$ 次幂（$h>1$ 且 $h\mid k$）。Lean 中的 `prime_count` 以高阶上界为假设。辅助多项式及 Runge 方法部分未形式化，未独立复核，主猜想仍开放。

[Erdos677Cuts](LeanSmallProblems/Erdos677Cuts.lean) 和 [Erdos677Match](LeanSmallProblems/Erdos677Match.lean) 证明[割不等式和两组不共边的匹配](notes/erdos677-cuts.md)。右段长 $r≥k$ 且最小公倍数整除左段时，给出两组配对的显式大小下界。等长相等且满足笔记式 (2) 时，两组都覆盖全部位置，每对共享超过 $k$ 的素数幂（取 $H=k$）。专题构建通过，新增 15 项公开定理只用标准三公理。渐近取参未形式化，配对仅为必要条件。

[Erdos677Packets](LeanSmallProblems/Erdos677Packets.lean) 和 [Erdos677Interpolate](LeanSmallProblems/Erdos677Interpolate.lean) 证明[互素因子与低次曲线判据](notes/erdos677-packets.md)。单向整除且右段更长时 $m+k+1<k\,\operatorname{lcm}(1,\ldots,k)$。满足显式条件时，少素因子迫使所有大格和 $(-m,-n)$ 落在同一条低次曲线上。专题构建通过，新增 25 项公开定理只用标准三公理。超线性素因子下界、多方向近满配对及充分大高度下近全矩阵占用为纸笔推论，尚未独立复核。

[对角线商与有限递推](notes/erdos677-diagonal.md)给出任意中心带的互素因子乘积下界和[间距排除条件](LeanSmallProblems/Erdos677Gap.lean)。令 $L=\operatorname{lcm}(1,\ldots,k)$。对 $k\ge2$，若 $d-1,d+1$ 各有一个素因子大于 $\sqrt{L^3(m+n+2k)}$，两段最小公倍数就不相等。如果两邻项均为素数，反例必须满足 $m+n+k+1\le32k^2L^5$。

[反对角线与中心交点](notes/erdos677-reflect.md)把两列递推联系起来。令 $X=m+n+k+1$。奇数长度时，两列的所有奇数项有共同的指定因子。对所有 $k\ge2$，若 $X-1,X+1$ 各有一个素因子大于 $\sqrt{L^3(m+n+2k)}$，则两段最小公倍数不相等。若 $X-1,X+1$ 均为素数，反例须满足 $X\le2kL$。

[两条中心带的交集和独有部分](notes/erdos677-overlap.md)用二次式或三次式同时控制交集内的所有格子。对 $k\ge4$，若相等且 $X$ 超过笔记式 (2) 的显式阈值，两条带各至少有四格含大于 $k$ 的共同素数幂。每条带在另一条之外，偶长至少占两格，奇长至少占一格。

[任意半宽的两带与局部配对](notes/erdos677-radius.md)证明同一个高度阈值 $H_k$ 对所有 $0\le j<k$ 有效。若相等且 $m\ge H_k$，任一半宽 $j$ 的正带或反带内有两组不共边的配对。预先删去 $t$ 条行、列或两种对角线后，每组仍至少 $\max(0,j+1-t)$ 对。割、配对和正反对角线共 16 个专题模块构建通过，103 项公开定理仅依赖标准公理。笔记 §5 构造高阶证书的部分为纸笔推导。一般情形仍开放。

[正反窗口与素数幂拆分](notes/erdos677-lift.md)给出任意整数 $s$ 下 $|x+s y|$ 的窗口约化商与每格 $U_{ij}$ 的最大公因数等式，可合并同一线上的任意多格。若 $d-1,d+1$ 各含一个素数幂 $Q=p^e$ 满足 $Q^2>H=L^3(m+n+2k)$，且各自满足 $e=1$、$p>2L^2$、$Q^2>4L^6H$ 三者之一，则排除相等。偶数 $k$ 的 $X-1,X+1$ 也适用。笔记另给有界余因子下的高度上界。

[周期系数、两项递推与交点](notes/erdos677-state.md)把乘积比约为互素对 $A,B$，证明 $AB\mid T=L/\gcd(L,\operatorname{lcm}(k,d,X))$。相等时 $X^2\le(1+4T)(kd)^2$。给定区间，$k\ge2$ 时 $E_1,F_1$ 唯一恢复两列，$d>k$ 时任一方向的终值为零与原等式等价。任意格集达到阈值后至多容许一个系数对。正反两组线若逐对交在实际格子上，两组约化商的最小公倍数的最大公因数整除 2。

[区域同余、删线判据与失败格子](notes/erdos677-signal.md)证明所有区域检验同一个整数差。给定区间与周期系数，达到显式门槛后，删去不足一半的行仍有充要判据。先检查全矩阵必要下界和系数顺序时，任取满足 $m+i\ge L^3$ 的一行即可检验相等。另一个高度条件下，通过这两项必要条件而不相等的区间对，其失败格子含完美匹配。

### 陈述的忠实性

- `lcmInterval` 的定义和 `erdos_677` 的陈述与 formal-conjectures 逐字相同，条件是 `m ≥ n + k`。
- 原题措辞：
  - [erdosproblems.com/677](https://www.erdosproblems.com/677) 原文写作 `m ≥ n + k`（2026-11-30 直接核实，页面最后编辑于 2025-09-30），与 formal-conjectures 一致；
  - [erdosproblemaday](https://erdosproblemaday.com/day/677-lcm-bridge) 称 Erdős 1979 年论文原文用的是严格不等式 `m > n + k`，我们没有读到论文原文，无法核实。
- **两种写法已在 Lean 中证明等价**（`statementStrict_iff_statementFC`）：`≥` 版本平凡地蕴含 `>` 版本；反过来只需补上边界情形 `m = n + k`，而它已由 `erdos_677_boundary` 对所有 `k ≥ 1`、所有 `n` 证明。所以措辞上的出入不影响题意。

### 可信度标注

- **Lean**：完整的 Lean 证明，`#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`。
- **Lean + 内核计算**：同上，其中有限计算用 `decide +kernel` 由 Lean 内核检查，不引入额外公理。
- **native_decide**：本项目**未使用**。
- **文献（未形式化）**：已发表或预印本的结果，本项目没有在 Lean 中证明。
- **他人 Lean（未复核）**：别的项目中的 Lean 证明，我们读过源码，但没有在本地编译验证。
- **外部计算**：Python/C/PARI/Sage 等程序的结果，没有在 Lean 中验证。
- **仅为页面声称**：只在 erdosproblemaday.com 页面上出现，本项目没有核实。

### 结论一览

| 结论 | 可信度 | Lean 名称 / 出处 |
| --- | --- | --- |
| 部分分式恒等式 `∑ (-1)^i C(k,i)/(x+i) = k!/(x⋯(x+k))` | Lean | `alternating_sum_choose_div` |
| `P(n) ∣ (k−1)!·M(n,k)` | Lean | `prod_dvd_factorial_mul_lcmInterval'` |
| **边界情形 `m = n+k`：对所有 `k ≥ 1`、所有 `n`，`M(n+k,k) ≠ M(n,k)`** | Lean | `erdos_677_boundary` |
| **`m ≥ n+k` 版本 ⟺ `m > n+k` 版本** | Lean | `statementStrict_iff_statementFC`（另有 `statementFC_imp_strict`） |
| `lcm(1..N) ∣ lcm(1..⌈N/2⌉)·C(N,⌊N/2⌋)`（Kummer），从而 `lcm(1..N) ≤ 4^N` | Lean | `lcmUpto_dvd_lcmUpto_half_mul_choose`, `lcmUpto_le_four_pow` |
| k = 1 猜想成立 | Lean | `erdos_677_k_one` |
| k = 2：`M(n,2) = (n+1)(n+2)` 严格递增，完全无重合 | Lean | `lcmInterval_two`, `lcmInterval_two_strictMono`, `erdos_677_k_two` |
| L1：`[m+1,m+k]` 含素数幂且 `m ≥ n+k` ⇒ `M(m,k) ≠ M(n,k)` | Lean | `erdos_677_L1`, `lcmInterval_ne_of_isPrimePow` |
| L1 对偶：素数幂 `q ∈ [n+1,n+k]`、`m ≥ n+k`、`m+k < 2q` ⇒ `M(m,k) ≠ M(n,k)` | Lean | `lcmInterval_ne_of_isPrimePow_left` |
| L2：`c(m) = P(m)/M(m,k)` 是整数，`c(m) ∣ (k−1)!`，素因子都 `< k` | Lean | `lcmInterval_mul_lossFactor`, `lossFactor_dvd_factorial`, `prime_lt_of_dvd_lossFactor` |
| L2：`c(m)` 随 `m` 周期变化 | 外部计算（数值核对 k ≤ 8, m < 3000），未形式化 | 笔记 |
| L3：相等 ⇒ `c(n)P(m) = c(m)P(n)`，`P(m) ≤ (k−1)!·P(n)`，`(m+1)^k ≤ (k−1)!·(n+k)^k` | Lean | `lossFactor_mul_prod_eq`, `prod_le_factorial_mul_prod`, `pow_le_of_lcmInterval_eq` |
| L4：相等且 `m ≥ n+k` ⇒ `M(m,k) ∣ lcm(d−k+1..d+k−1)` | Lean | `lcmInterval_dvd_lcmInterval_diff` |
| L4 推论：固定 `d` 时 `(m+1)^k ≤ (k−1)!·lcm(d−k+1..d+k−1)`；区间元素都是 `(d+k−1)`-光滑数 | Lean | `pow_le_of_lcmInterval_eq_diff`, `smooth_of_lcmInterval_eq` |
| 合并归约：反例必须同时满足 L1、L2/L3、L4（仅为必要条件） | Lean | `counterexample_necessary` |
| 判据：`(k−1)!·M(n,k) < P(n+k)` ⇒ 对该 `(n,k)` 猜想成立 | Lean | `lcmInterval_ne_of_lt` |
| k = 3 ⟺ `(m+1)(m+2)(m+3) = 2(n+1)(n+2)(n+3)`（`m ≥ n+3`，`m` 奇，`n` 偶）无解 | Lean | `erdos_677_k_three_iff` |
| k = 3：假设 Chan Theorem 1 成立，则猜想成立 | Lean（条件定理） | `erdos_677_k_three_of_chan` |
| Chan Theorem 1：`b(b+1)(b+2) = 2a(a+1)(a+2)` 只有 `(a,b) = (3,4)` | 文献（本项目未形式化） | T. H. Chan, [arXiv:2408.01306](https://arxiv.org/abs/2408.01306)，Period. Math. Hungar. 2025 |
| k = 3 无条件成立 | 他人 Lean（未复核） | open-math-agents `proofs/Erdos677.erdos_677.R1.H2.lean`（857 行，移植自 Cameron-Lyons/formal-math-lab）；另一条路线 `R2.H1.R1` 归约到 Thue 方程 `u³+1 = 2v³`、`u³+3 = 2v³`，两者也有 Lean 证明 |
| **k = 4 完全解决**：若 `n < m` 且 `M(m,4) = M(n,4)`，则 `(m,n) = (2,1)`（区间重叠）；因此 k = 4 时猜想成立 | Lean | `lcmInterval_four_classification`, `erdos_677_k_four` |
| `1 ≤ k ≤ 30`、`n ≤ 100`、所有 `m ≥ n+k`：猜想成立 | Lean + 内核计算 | `erdos_677_k_le_30_n_le_100` |
| `k ≤ 40`、`n ≤ 1000`（利用 L3 上界穷举 `m`）无反例 | 外部计算 | `scripts/erdos677/bounded_search.py` |
| `X³ − X = 2(Y³ − Y)` 在 `Y ≤ 10⁸` 内只有 `(5,4)` | 外部计算 | `scripts/erdos677/k3_search.c` |
| k = 3 经 Thue 方程 `p³ − 2q³ ∈ {−1,−2,−3,−6}` 解决 | 外部计算（PARI `thue`） | [laaielichter/erdos-677](https://github.com/laaielichter/erdos-677) |
| k = 4 的页面论证（Pell 方程 + 模 8、模 48 同余覆盖 + 二次互反律） | 仅为页面声称（本项目改用自己的初等论证，见下） | [erdosproblemaday](https://erdosproblemaday.com/day/677-lcm-bridge)；页面提到 Ponnudurai 1975 作交叉验证 |
| k = 5 归约到 7 条亏格 6 曲线 | 他人归约（未复核） | erdosproblemaday；open-math-agents `reductions/Erdos677.erdos_677.R2.H2.R1.lean` 把 k = 5 写成显式多项式方程（七条亏格 6 曲线），未证明；文件中称已用连分数排除 `m < 10^6019`（不作为证明） |
| k = 6：c(x) ∈ {12,24,60,120}，重合 ⇔ `b·F(S) = a·F(T)`（a/b ∈ {2, 5/2, 5, 10}，`F(s)=(s+6)(s+10)(s+12)`）；四条曲线均为秩 3 的椭圆曲线 | 外部计算（数值核对 + Sage/mwrank） | `scripts/erdos677/k6_curves_sage.py`，笔记 T3 |
| k = 6：`n ≤ 10⁶` 内只有重叠的重合 (n,m) = (3,4), (5,6), (13,15) | 外部计算 | `scripts/erdos677/k6_search.py` |
| **k = 6 完全解决**：对所有 `m ≥ n+6`，`M(m,6) ≠ M(n,6)`。方法：四条椭圆曲线的 Mordell–Weil 群生成元证书 + 椭圆对数（David 定理）+ 格约化，把系数限制在有限范围内后穷举 7,642,936 组，剩下的只有上面三组重叠重合 | 他人：书面证明 + 可重放的精确证书（计算机辅助，未经同行评审）；Lean 只完成了一部分（约 494 个声明，没有完整的 k = 6 终点定理）；本项目未复核 | [MaxwellLaw/erdos-677-research](https://github.com/MaxwellLaw/erdos-677-research) 的 `docs/K6_THEOREM.md`（检查点 2026-10-25） |

#### 边界情形的证明梗概（`erdos_677_boundary`）

1. `n < 2k`：由 Bertrand 公设，`((n+2k)/2, n+2k]` 中有素数 `p`，且 `p > n`。
   - 若 `p` 落在右区间 `(n+k, n+2k]`，用 L1；
   - 若落在左区间，则 `2p > n+2k`，用 L1 的对偶。
2. `n ≥ 2k`：L4 取 `d = k`，得 `[n+1, n+2k]` 的每个元素都整除 `lcm(1..2k−1)`。再对长度 `2k` 的区间用 `P ∣ (2k−1)!·lcm`，得到 `2k·C(n+2k, 2k) ≤ lcm(1..2k−1) ≤ 4^{2k−1}`。但 `(4k+1)·C(4k,2k) ≥ 16^k`，矛盾。
3. `lcm(1..N) ≤ 4^N` 的证明：
   - 对每个素数 `p`，若 `⌈N/2⌉ < p^e ≤ N`，则 `⌊N/2⌋ + ⌈N/2⌉` 在 `p` 进制第 `e` 位有进位，由 Kummer 定理（Mathlib `Nat.factorization_choose`）得 `p ∣ C(N,⌊N/2⌋)`，且两边 `p` 的指数最多差 1。
   - 再配合 `C(N,⌊N/2⌋) ≤ 4^{⌊N/2⌋}`，对 `N` 强归纳即得。

#### k = 4 证明梗概（细节见 Lean 文件注释）

1. `2·gcd(n+1,3)·M(n,4) = P(n)`，故重合时 `P(m) = 3P(n)`。
2. 令 `U = m²+5m+5`、`V = n²+5n+5`，得到 `U² − 3V² = −2`。用下降法证明它的全部正解为 `(1+√3)(2+√3)^j`。
3. 模 3 得到 `j ≡ 2 (mod 6)`。
4. 剩下的 `j` 用 Lucas 序列同余 `U_{j+2r} ≡ −U_j (mod x_r)` 排除：
   - `j = 2 + 6t` 中 `t` 为奇数时，7 不是模 13 的平方剩余；
   - `t` 为偶数时，Jacobi 符号 `J(−39 | x_{2^a}) = −1`（Mathlib `jacobiSym` + `norm_num`）。

有限验证的做法：由 L3，对固定的 `(k,n)` 只有有限多个 `m` 需要检查。检查函数 `checkFrom`/`checkRange` 的正确性在 Lean 中证明（`checkFrom_sound`, `erdos_677_of_checkRange`）。

### 与已有工作的关系

2026-12-20 补查了 [Danesh–Bianchetti 原文](https://doi.org/10.14445/22315373/IJMTT-V72I9P101)，定理 19 确实给出相邻区间结论。[Julsgaard 预印本](https://doi.org/10.6084/m9.figshare.35163202) 报告了长度 5、6 的证明，未复核其计算。以下是截至 2026-11-30 的历史检索记录。

检索范围：
- google-deepmind/formal-conjectures 的 main 分支及 [PR #8441](https://github.com/google-deepmind/formal-conjectures/pull/8441)（为 677 新增了 `variants.finite`、`variants.length_le`、`variants.prime_factors` 等陈述，全部是 `sorry`，条件都是 `n + k ≤ m`，未合并）；
- [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) 中全部 Erdős 677 的 `reductions/` 与 `proofs/` 文件（截至 2026-11-30 14:31 UTC 的 main，通过 git 稀疏克隆逐个阅读）；
- GitHub（经网页搜索）、[conjectures.io](https://conjectures.io/problems/erdos677-erdos-677)、erdosproblemaday.com；
- Lean Zulip（经网页搜索，没有找到相关讨论）。

**边界情形与两种表述的等价性：**
- **边界情形不是新结果：检索到了比本项目更短的已有证明**（2026-11-30）。
  - open-math-agents 的 [PR #116518](https://github.com/lefttosolve2/open-math-agents/pull/116518)（2026-11-29，未合并）中的 Lean 引理 `dyadic_gap`：两区间 lcm 相等时，二者之间的空隙里必有 `2^(v₂(M)+1)` 的倍数。相邻区间没有空隙，所以边界情形对所有 `k ≥ 1` 直接成立。这是几十行的 2-adic 证明，本项目的证明约 380 行。
  - 该 PR 还引用了 Danesh and Bianchetti, doi:10.14445/22315373/IJMTT-V72I9P101 作为包括相邻区间情形的更早工作（没找到原文，未核实）。
  - 因此决定不把边界情形投到 open-math-agents。
- 两种表述等价（`m ≥ n+k ⟺ m > n+k`）作为单独的定理，据我们检索没有找到 Lean 形式化；但它是边界情形的直接推论，数学上没有新内容。
- open-math-agents 的 677 归约按 `k` 拆分（R1：`k ≤ 2`、`k = 3`、`k = 4`、`k ≥ 5`），`k ≥ 5` 部分又按"是否有大于 `n+k` 的素数整除 `M(m,k)`"拆分。没有一个假设专门处理边界情形，条件始终是 `m ≥ n + k`。
- [erdosproblemaday](https://erdosproblemaday.com/day/677-lcm-bridge) 声称边界情形已证明（Sylvester–Schur + Nagura），但没有给出证明文本，我们也没有找到这一论证的公开书面证明。另有一个不同路线的公开 Lean 证明（open-math-agents [PR #116518](https://github.com/lefttosolve2/open-math-agents/pull/116518)，2-adic 论证，未合并）；该 PR 引用的 Danesh–Bianchetti 论文我们没有读到。本项目的证明也是另一条路线：只用 Bertrand 公设和 `lcm(1..N) ≤ 4^N`。
- 我们的检索不可能穷尽所有来源，所以这里只说"据我们检索未发现"，不声称是第一个。

**k = 4：已有更早的 Lean 形式化，本项目不是第一个。**
- 先例：open-math-agents 的归约 `reductions/Erdos677.erdos_677.R2.lean`（[PR #36580](https://github.com/lefttosolve2/open-math-agents/pull/36580)，2026-11-28，署名 @phase-shift-lab）中的引理 `k4`，以及 `proofs/Erdos677.erdos_677.R1.H3.lean`。
  - 与本项目 `erdos_677_k_four` 陈述相同，方法相近：Pell 轨道、模 3、模 13 / 模 7、Jacobi 符号 `J(−39 | ·)`。
  - 文件中没有出现 `sorry`、`axiom`、`native_decide`；我们没有在本地编译验证。
- 本项目的证明是在看到该先例之前独立写出的。

**其他：**
- open-math-agents 已有 k = 1、2、3、4 的完整 Lean 证明（见上表；我们未复核），当时未在该项目中找到 k ≥ 5 的完整 Lean 证明。
- [hyun-J-O/erdos-problems](https://github.com/hyun-J-O/erdos-problems) 用 Sage 给出了 k = 4 的计算机辅助证明（非 Lean），还有一个以 Chan 定理为假设的 k = 3 Lean 证明（与本项目 `erdos_677_k_three_of_chan` 类似）。
- [MaxwellLaw/erdos-677-research](https://github.com/MaxwellLaw/erdos-677-research)：**k = 6 已由他人解决（计算机辅助）。**
  - 更正：之前这里写的是"有 k = 6 的部分 Lean 归约，按其自述 k = 6 尚未完成"，是误读。仓库的 GitHub 简介写着"k=6 and the full conjecture remain unresolved"，但 README 和 `docs/K6_THEOREM.md` 写明：书面证明加精确证书已经确立 k = 6 无重合（2026-10-25）；"未解决"指的是没有完整的 Lean 终点定理，以及一般 k 的原问题。
  - 它的四条曲线 `a·Φ(Y²) = b·Φ(X²)`（`X = 2n+7`，`Φ(T) = (T−1)(T−9)(T−25)`）与本项目笔记 T3 的 `b·F(S) = a·F(T)` 是同一组曲线（`Φ(X²) = 64·F(n²+7n)`）；它找到的剩余重合 (3,4)、(5,6)、(13,15) 与本项目的数值搜索一致。
  - 本项目 T3 卡在的那一步（三次曲线的整点不能直接用 `integral_points()`，要用椭圆对数），它已经做完。因此 T3 不再继续。
  - 它的 README 提到四曲线归约建立在 Danesh–Bianchetti 的工作上，乘积/lcm 周期性是 Farhi–Kane 的结果。

## Erdős #216 详细说明

**题目**：设 `g(k)` 为最小的整数，使平面上任意 `g(k)` 个点（无三点共线）中都有空凸 `k` 边形（`k` 个处于凸位置的点，凸包内部不含点集中的点）。`g(k)` 是否存在？

**已知答案**：`k ≤ 6` 时存在（`g(4)=5`；Harborth `g(5)=10`；Nicolás、Gerken 证明 `g(6)` 存在；Heule–Scheucher `g(6)=30`）。`k ≥ 7` 时不存在，由 Horton（1983）给出：存在任意大的一般位置点集，不含空凸 7 边形。

**本项目的结果**（`LeanSmallProblems/Erdos216.lean`，约 810 行）：

| 结论 | 可信度 | Lean 名称 |
| --- | --- | --- |
| 对每个 `M` 和 `n ≥ 7`，存在 `M` 个无三点共线的点，不含空凸 `n` 边形 | Lean | `Erdos216.horton` |
| `n ≥ 7` 时 `cardSet n = ∅` | Lean | `Erdos216.cardSet_eq_empty` |
| `¬ ∀ k ≥ 3, (cardSet k).Nonempty`（主问题答案为否） | Lean | `Erdos216.erdos_216` |
| `g(6) = 30` 等 `k ≤ 6` 的部分 | 文献；`g(6)=30` 另有 Lean 形式化（[EmptyHexagonLean](https://github.com/bsubercaseaux/EmptyHexagonLean)，含 SAT 证书） | 本项目未做 |

**证明梗概**：
1. 显式点集：第 `i` 个点为 `(i, f(i))`，`f(i) = Σ_{j<K} bit_j(i)·B^(K−j)`，`B = 4N+4`。
2. 第 `s` 层按下标模 `2^s` 分组，第 `s` 位把一层分成下半 `S₀` 和上半 `S₁`。不等式估计给出：`S₁` 中任两点的连线严格高于 `S₀` 的所有点，`S₀` 中任两点的连线严格低于 `S₁` 的所有点。由此得到一般位置。
3. 每层没有"开"的 4-cup 和 4-cap（相邻两点之间总有本层的点在连线上方或下方）。
4. 每层任意 7 点中，有三点组成的三角形严格包含本层某点。关键恒等式：`det(a,b,c) = det(q,b,c) + det(a,q,c) + det(a,b,q)`，右边三项同号时 `q` 在三角形严格内部。
5. 严格内部的点属于 `interior (convexHull ℝ S)`，与"空"的条件矛盾。

**先例检索**（2026-11-30）：formal-conjectures main、open-math-agents（proofs、statements、reductions）、plby/lean-proofs 中都没有 216 的证明；formal-conjectures PR #6775 只加了陈述（`sorry`）；Lean 形式化的空六边形论文（ITP 2024）把"验证 Horton 的结果"列为未来工作。详见 [`notes/erdos216.md`](notes/erdos216.md)。

**需要注意**：
- 本文件里 `ConvexIndep`、`NonTrilinear` 是按 formal-conjectures 的定义展开抄写的。已在本地用 formal-conjectures 的环境（Lean 4.33.1）改用它们的原生定义重新编译，PR #6775 中 `erdos_216.variants.horton` 的陈述可直接得到，公理不变（见笔记）。
- PR #6775 尚未合并，陈述将来可能会改。
- 已由另一个独立的 AI 实例复核（编译、公理、陈述含义）；人工逐条核对定义尚未完成。

## 分圆多项式的最大间隙（arXiv:2611.22795）详细说明

**题目**：整系数多项式 `F` 的**间隙**是支撑（非零系数的指数）中相邻的两个指数 `(a, b)`，长度 `b − a`；`g(F)` 为最大间隙长度，`N(F)` 为最大间隙个数。设 `m > 1` 为奇的无平方因子数，`p ∤ m` 为素数，`d = φ(m)`，`D = d(p−1)`。

**论文**：Qi-Yang Zheng，*The totient bound and extremal gaps in cyclotomic polynomials*，[arXiv:2611.22795](https://arxiv.org/abs/2611.22795) v1（2026-11-17，math.NT，6 页）。本项目形式化了论文**全部带编号的结果**：Prop 2.1、Lemma 2.2、Theorem 1.1、Corollary 1.2、Theorem 4.1、式 (5.1)、Proposition 5.1、Proposition 5.2、Example 3.1、Example 4.2，以及由 Theorem 1.1 推出的 Conjecture 1.1（Ambrosino–Hong–Lee）与 Conjecture 1.2（Zhang）；Theorem 1.1 之后未编号的例子也已形式化。**形式化过程中没有发现论文陈述有误。**

**论文 Theorem 1.1**：
- `p < m` 时 `g(Φ_{mp}) < d`；
- `p > m` 时 `g(Φ_{mp}) = d`，恰有 `2⌊p/m⌋` 个长度为 `d` 的间隙，位置为 `(jm − d, jm)` 与 `(D − jm, D − jm + d)`（`1 ≤ j ≤ ⌊p/m⌋`），端点系数分别为 `(−1, 1)` 与 `(1, −1)`。

这完成了 Ambrosino–Hong–Lee 猜想（`g = φ(m)` 当且仅当 `p > m`），并证明了 Zhang 猜想（`N = 2⌊p/m⌋`）。

**本项目的结果**（`LeanSmallProblems/CyclotomicGap.lean`，约 2400 行）：

| 结论 | 可信度 | Lean 名称 |
| --- | --- | --- |
| Prop 2.1：`m ≥ 1`、`p ∤ m` 时 `Φ_{mp}` 的间隙长度都 `≤ φ(m)` | Lean | `gap_le_totient` |
| Lemma 2.2（改写为 `P_i(η)P_i(η⁻¹)` 不是整数，避免复共轭） | Lean | `psum_prod_ne` |
| Thm 1.1 (i)：`p < m` 时 `g(Φ_{mp}) < φ(m)` | Lean | `theorem_1_1_i` |
| Thm 1.1 (ii)：`p > m` 时 `g(Φ_{mp}) = φ(m)`、`N(Φ_{mp}) = 2⌊p/m⌋` | Lean | `theorem_1_1_ii` |
| 长度为 `φ(m)` 的间隙恰为两族；端点系数；个数 | Lean | `isGap_totient_iff`、`coeff_endpoints`、`ncard_maxGaps` |
| Ambrosino–Hong–Lee 猜想（含 `m = 1`；不要求 `p` 是最大素因子或奇数） | Lean | `ambrosino_hong_lee` |
| Zhang 猜想 | Lean | `zhang` |
| 分圆多项式的回文性 `reflect φ(n) Φ_n = Φ_n`（Mathlib 中没有） | Lean | `reflect_cyclotomic` |
| 无平方因子 `m ≥ 2` 时 `[x]Φ_m = ±1` | Lean | `coeff_one_cyclotomic_of_squarefree` |
| Cor 1.2：`m > 1` 奇（不必无平方因子），`s = rad(m)`：`g ≤ φ(m)`，`g = φ(m) ↔ p > s`，长度为 `φ(m)` 的间隙恰为 `(jm − d, jm)`、`(D − jm, D − jm + d)`（`1 ≤ j ≤ ⌊p/s⌋`），端点系数同上，个数 `2⌊p/s⌋` | Lean | `cor_1_2`、`cor_1_2_iff`、`cor_1_2_coeff`、`cor_1_2_ncard` |
| `h` 的素因子都整除 `n` 时 `Φ_n(x^h) = Φ_{nh}(x)` | Lean | `expand_cyclotomic_of_prime_dvd` |
| Thm 4.1：`m` 偶，`r` 为 `m` 的不同奇素因子之积，`h = m/(2r)`，`L = m/2`：`g(Φ_{mp}) = h·g(Φ_{rp}) ≤ φ(m)`，`g = φ(m) ↔ p > r`；`r > 1` 时最大间隙为 `(jL − d, jL)`、`(D − jL, D − jL + d)`（`1 ≤ j ≤ ⌊p/r⌋`），端点系数 `((−1)^{j+1}, (−1)^j)`、`((−1)^j, (−1)^{j+1})`，共 `2⌊p/r⌋` 个；`r = 1` 时间隙恰为 `(kh, (k+1)h)`，共 `p − 1` 个 | Lean | `theorem_4_1`、`theorem_4_1_iff`、`theorem_4_1_coeff`、`theorem_4_1_ncard`、`theorem_4_1_r_one` |
| `k > 1` 奇时 `Φ_{2k}(x) = Φ_k(−x)`（Mathlib 中没有） | Lean | `cyclotomic_two_mul_of_odd` |
| §5 式 (5.1)：在 `ℤ[x]/(x^m − 1)` 中 `G_i = U(x)P_i(x^p)`，`t ≤ w ≤ t + d − 1` 时 `[x^t]Φ_{mp} = G_{⌊w/p⌋}[t]` | Lean | `coeff_eq_blk` |
| Prop 5.1（`m` 奇且无平方因子）：没有块含 `d` 个循环连续零；含 `d − 1` 个的恰为 `G_0`、`G_{d−1}`，每周期各一段，止于 `−1`、`dp − 1` | Lean | `prop_5_1` |
| Prop 5.2（`m > 2` 偶）：含 `d − 1` 个循环连续零的恰为 `i < h` 与 `i ≥ d − h`，每周期各两段，止于 `−1, L − 1` 与 `dp − 1, dp + L − 1` | Lean | `prop_5_2` |
| Example 3.1（`m = 105`、`p = 211` 的四个最大间隙）；Example 4.2（`m = 30, 60`、`p = 17` 的最大间隙与端点系数；`m = 30`、`p = 13` 时最大间隙为 6、共 4 个）；Theorem 1.1 之后未编号的例子（`m = 15`、`p = 13, 17`） | Lean | `example_3_1`、`example_4_2_m30`、`example_4_2_m60`、`example_4_2_m30_p13`、`example_after_theorem_1_1` |
| `Φ_195` 的显式形式（由 `Φ_15(x^13) = Φ_195(x)Φ_15(x)` 用 `ring` 验证后约去 `Φ_15`）及其间隙（`decide +kernel` 在显式系数上检查，不用 `native_decide`） | Lean + 内核计算 | `cyclotomic_195_eq`、`gaps_cyclotomic_195`、`maxGap_cyclotomic_195` |
| 未形式化的两处无编号评注：§4 末尾关于"`m` 偶且无平方因子、`p < r` 时的实际最大间隙"的说明；§5 末尾"`m = 2` 时唯一的块是 `1 − x`"的一句话 | 文献（未形式化） | — |
| Thm 1.1：`m < 80`（奇、无平方因子）、`p < 260` 的 1717 组；Cor 1.2：`m < 130`（奇、有平方因子）、`p < 200` 的 535 组；Thm 4.1：`m < 130`（偶）、`p < 200` 的 2810 组（含论文 Example 4.2）；§5：`m < 70`、`p < 60` 的 936 组（式 (5.1) 与两个命题中零段的起点集合）。直接计算 `Φ_{mp}` 的系数，陈述全部吻合；`Φ₂₅₅` 的最大间隙为 `(7,15)`、`(113,121)`，与论文例子一致 | 外部计算 | `scripts/cyclotomic_gap/check_gaps.py` |

**和论文证明的不同之处**（结论相同，只是证明写法不同）：
1. Lemma 2.2：论文证 `|P_i(η)|² ∉ ℚ`；这里证等价的 `P_i(η)·P_i(η⁻¹)` 不是整数，避免复共轭（`P_i` 系数为实数且 `η̄ = η⁻¹`）。
2. 分圆多项式的回文性、`Φ_{2k}(x) = Φ_k(−x)`（`k > 1` 奇）在 Mathlib 中没有，本项目用"极小多项式整除 + 比较次数与首项系数"自证。
3. `u₁ = −μ(m) ≠ 0`：论文用 Möbius 乘积公式；这里对素因子归纳，只证到 `u₁ = ±1`。
4. `1/Φ_m = Σ x^{hm}U(x)`：没有用形式幂级数，改为证 `Φ_m·(Φ_{mp} − U·Σ_{h<N} x^{hm})` 被 `x^K` 整除（`K` 取所需的次数），再用 `x ∤ Φ_m` 消去 `Φ_m`。
5. §5 的零段用"从剩余类 `t` 起连续 `ℓ` 个循环位置为零"表示（论文写"止于某剩余类"，两者差 `ℓ − 1`）；旋转与 `(5.2)` 的论证合并成窗口引理 `window_dvd`。
6. "奇数阶的有理单位根只能是 1"落实为：整数 `c = ζ^t`（`ζ` 为本原 `m` 次根，`m` 奇）推出 `c = 1` 且 `m ∣ t`；偶数情形推出 `m ∣ 2t`。

**数值核对（外部计算，不是证明）**：用 Python 按 Möbius 乘积公式独立计算分圆多项式，共核对 5998 组 `(m, p)`：Thm 1.1 1717 组、Cor 1.2 535 组、Thm 4.1 2810 组、§5 936 组，全部吻合。

**陈述的忠实性**：`IsGap f a b` 定义为 `a < b`、两端系数非零、中间系数全为零，与论文"支撑中相邻两元素"一致；`maxGap` 是间隙长度集合的上确界，`numMaxGaps` 是长度等于 `maxGap` 的间隙个数。主定理不需要论文猜想中"`p` 是 `n` 的最大素因子"这一条件（论文的 Theorem 1.1 本身也不需要）。

**先例检索**（2026-12-01，选题时和完成后各查一次）：open-math-agents、formal-conjectures、Mathlib 的 PR/issue，以及 GitHub 仓库搜索（编号、"cyclotomic gap"、"Ambrosino" 等关键词），都没有这篇论文或这些猜想的 Lean 形式化；网络搜索也没有找到；Lean Zulip 归档中没有关于分圆多项式系数间隙、回文性或 `Φ_{2n}(x) = Φ_n(−x)` 的话题（只查了话题标题）。论文没有附代码。数学上的先例：`p > m` 时的长度公式由 Al-Kateeb–Ambrosino–Hong–Lee（[arXiv:1911.11667](https://arxiv.org/abs/1911.11667)，JNT 2021）证明，`m = 3q` 时的个数由 Benoist–Perucca 证明（论文 [8]）。详见 [`notes/arxiv-candidates.md`](notes/arxiv-candidates.md) 与 [`notes/cyclotomic-gap.md`](notes/cyclotomic-gap.md)。

## 消去半群的幂半群同构（arXiv:2611.40845）详细说明

**题目**：半群 `S` 的**大幂半群** `P(S)` 是 `S` 的全体非空子集，乘法为逐点乘积 `XY = {xy : x ∈ X, y ∈ Y}`；`P_fin(S)` 是其中的有限子集。Tamura 的幂半群同构问题问：`P(H) ≅ P(K)` 是否推出 `H ≅ K`。García-Sánchez 与 Tringali（Proc. AMS 153 (2025)）问：对消去半群，`P(H) ≅ P(K)` 或 `P_fin(H) ≅ P_fin(K)` 是否推出 `H ≅ K`。

**论文**：Lingxi Li、Salvatore Tringali、Chen Wang，*On cancellativity and power semigroups*，[arXiv:2611.40845](https://arxiv.org/abs/2611.40845)。v1：2026-11-30，math.RA，9 页；**v2**：2026-12-14，11 页。论文对消去半群给出肯定回答，而且更强：任一同构都把单点集映成单点集。v2 进一步只要求 `H`、`K` **之一**可消去，并证明另一个也可消去；同时在 Theorem 3.2 中加上"覆盖"（`⋃D = S`）的假设；v1 的 Prop 2.3 在 v2 中已删除，新证明不再需要它（见下文）。论文附有 AI 声明（关键想法来自与 AI 的对话）。

**本项目的结果**（`LeanSmallProblems/PowerSemigroup.lean`，约 1850 行；2026-12-15 按 v2 更新）。按 v2 编号，括号里是 v1 编号：

| 结论 | 可信度 | Lean 名称 |
| --- | --- | --- |
| Example 1.5（v1 Ex 1.3）：`P_{≤κ}(S)`、`P_{<κ}(S)`（`κ` 无限基数）是覆盖、遗传、并封闭子半群；`κ = ℵ₀` 时 `P_{<κ} = P_fin`，`κ = max(ℵ₀, \|S\|)` 时 `P_{≤κ} = P` | Lean | `example_1_3_le`、`example_1_3_lt`、`example_1_5_covering_le`、`example_1_5_covering_lt`、`example_1_5_lt_aleph0`、`example_1_5_le_max` |
| Example 1.6（v1 Ex 1.4）：`ℓ(xy) ≤ ℓ(x) + ℓ(y)` 时 `B_ℓ(S)` 是遗传、并封闭子半群；`S = (ℝ, +)`、`ℓ = \|·\|` 时 `B_ℓ` 恰是非空有界集，`[0, 1] ∈ B_ℓ`、`ℝ ∉ B_ℓ` | Lean | `example_1_4`、`example_1_6_real`、`example_1_6_Icc_mem_univ_not_mem` |
| Prop 2.2 式 (1)（v1 Lemma 2.1 是 `C` 至少两个元素的情形）：`S` 消去，`D` 遗传、并封闭，`N_D(A, B) ≥ 2` ⇒ `N_D(A, BC) ≥ \|C\| + 1` | Lean | `prop_2_2`、`lemma_2_1` |
| Prop 2.2 末句：`N_D(A, BC) ≤ 2` ⇒ `C` 是单点集（成立的方向）；"`C` 单点 ⇒ `N_D(A, BC) = 2`" 的反例 | Lean | `prop_2_2_eq_singleton`、`prop_2_2_converse_counterexample` |
| Prop 2.3（v1 Lemma 2.2 只做了 `n = 4`）：`a` 无限阶、`b` 右可消去、`m ≤ n` 时，`X ∪ aX = {aᵐ, …, aⁿ}b` 在 `P(Ŝ)` 中恰有 `F_{n−m}` 个解，每个解有限 | Lean | `prop_2_3_v2`、`card_fibSet`、`withOne_pow_injective`（v1：`mul_eq_iff`、`encard_sol_eq_two`） |
| Prop 2.4（v1 Prop 3.1）：覆盖、遗传子幺半群的单位元是 `{1_S}`，可逆元恰是 `S` 的可逆元组成的单点集 | Lean | `prop_3_1` |
| Lemma 3.1：`H` 消去、`K` 任意，`D`、`E` 覆盖、遗传、并封闭，`Φ : D ≃* E` ⇒ `K` 消去，且 `Φ⁻¹` 把单点集映成单点集 | Lean | `lemma_3_1` |
| **Thm 3.2**：`H`、`K` 之一消去，`D`、`E` 覆盖、遗传、并封闭 ⇒ 两者都消去，且任一同构 `Φ : D ≃* E` 由某个 `φ : H ≃* K` 在单点集上诱导 | Lean | `theorem_3_2_v2`（v1，两边都消去：`theorem_3_2`、`theorem_3_2_iff`） |
| **Cor 3.3**：`P(H) ≃* P(K)` 或 `P_fin(H) ≃* P_fin(K)`，`H`、`K` 之一消去 ⇒ 两者都消去，同构由某个 `H ≃* K` 在单点集上诱导；特别地 `H ≅ K` | Lean | `cor_3_3_large_v2`、`cor_3_3_finitary_v2`（v1：`cor_3_3_large`、`cor_3_3_finitary`、`globally_determined`、`exists_mulEquiv`） |
| v1 Prop 2.3（v2 已删去）：`S` 有无限阶元 `a` 且 `{a} ∈ D` 时，`Y ∈ D` 是单点集 ⟺ 条件 (6) | Lean | `prop_2_3` |

**v2 Proposition 2.2 末句的问题**：v2 写"`C` 是单点集当且仅当 `N_D(A, BC) = 2`"。由式 (1)，`N_D(A, BC) ≤ 2` 推出 `C` 是单点集，Lemma 3.1 只用到这个方向。反方向不成立，因为前提只有 `N_D(A, B) ≥ 2`：取 `S = (ℤ, +)`、`D = P_fin(ℤ)`、`A = {0, 1}`、`B = {0, 1, 2, 3, 4}`、`C = {0}`，`A + Z = B` 有三个解 `{0, 1, 3}`、`{0, 2, 3}`、`{0, 1, 2, 3}`，所以 `C` 是单点集但 `N_D(A, B + C) = 3 ≠ 2`。这不影响 Lemma 3.1、Thm 3.2、Cor 3.3。Lean 中只陈述成立的方向，反例由 `prop_2_2_converse_counterexample` 验证。

**v1 Proposition 2.3 的问题（v2 已修正）**：v1 的 Prop 2.3 用"`S` 有无限阶元 `a`"刻画单点集，但正方向的证明要用到 `{a, a²} ∈ D`，按 v1 的陈述 `D` 不一定含它（反例 `S = (ℤ, +)`、`D = {{0}}`）。v2 删去了这个命题，在 Lemma 3.1 中改用覆盖假设，问题不再存在。Lean 中 v1 版的 `prop_2_3` 加了显式假设 `{a} ∈ D`。

**和论文证明的不同之处**（结论相同）：
1. Lemma 3.1 Case 2（`v` 有限阶）：论文先证 `v` 左可消去，再取对偶得到右可消去，然后 `e = vᵏ` 是 `K` 的单位元。这里不取对偶：由左可消去得到 `e` 是 `K` 的左单位元，于是 `I = Φ⁻¹({e})` 是 `D` 的左单位元；再用 `H` 的消去律证明 `I` 是 `D` 的双边单位元，从而 `e` 是 `K` 的双边单位元。之后与论文相同。
2. Prop 2.3：论文的 Fibonacci 计数引用 Comtet，这里自己证明（`card_fibSet`，按 `N − 2` 是否在解中分两类递推）。陈述对任意幺半群（论文的 `Ŝ`）给出，假设 `n ↦ aⁿ` 单射；`withOne_pow_injective` 说明 `S` 不是幺半群、`Ŝ = WithOne S` 时，`a` 在 `S` 中无限阶即满足这个假设。
3. 覆盖写成 `∀ x, ∃ X ∈ D, x ∈ X`。v1 的 `theorem_3_2`（两边都可消去）证明方式与 v1 论文不同：对 `{x}` 按 `x` 的阶分情形，无限阶时用条件 (6)（取 `A = {x, x²}`），有限阶时用可逆性。`theorem_3_2_v2` 先由 `lemma_3_1` 得到两边都可消去，再调用它。
4. 半群里没有 `a⁰`，用 `apow a n c = aⁿc`（`n ≥ 0`）表示幂。

**陈述的忠实性**：`IsHereditaryUnionClosed D` 要求 `D` 的成员都非空、对二元并封闭、含有成员的所有非空子集，与论文第 1 节的定义一致。`large S`、`finitary S` 就是 `P(S)`、`P_fin(S)`。消去性用 Mathlib 的 `IsCancelMul`。同构用 `MulEquiv`（`D`、`E` 作为子半群的子类型）。

**先例检索**（2026-12-08，选题时和动手前各查一次）：按 arXiv 编号和关键词（"power semigroup"、cancellative、"globally determined" 等）查 GitHub 的 PR/issue 与仓库，没有找到这篇论文的 Lean 形式化；open-math-agents 没有对应 PR。检索只覆盖 GitHub 已索引的内容。详见 [`notes/arxiv-candidates-2026-12-08.md`](notes/arxiv-candidates-2026-12-08.md)。

## 有限群共轭类大小之积的下界（arXiv:2612.10552）详细说明

**题目**：有限群 `G`，`N = |G|`，`k` 为共轭类个数，`C(G) = ∏_{K ∈ Cl(G)} |K|`，`D(G) = ∏_{χ ∈ Irr(G)} χ(1)`，Harada 数 `h(G) = C(G)/D(G)`。Harada 猜想 II 问 `h(G)` 是否总是整数。Hida 与 Kiyota 对 `p`-群提出类大小不等式 `C(G) ≥ (N/k)^{k/2}`，并认为它对所有有限群成立。

**论文**：Louai Harouni，*Commuting pairs and Harada numbers of finite nilpotent groups*，[arXiv:2612.10552](https://arxiv.org/abs/2612.10552) v1（2026-12-03，math.GR，6 页）。Theorem 1.1：`D(G) ≤ (N/k)^{k/2} ≤ C(G)`，任一处取等当且仅当 `G` 交换；由此得到幂零群的 Harada 猜想 II。证明的核心是数有序交换对：每个共轭类在交换对的每个坐标上恰出现 `N` 次，再用几何–算术平均不等式。

**本项目的结果**（`LeanSmallProblems/ClassSizeProduct.lean`，约 1200 行）：

| 结论 | 可信度 | Lean 名称 |
| --- | --- | --- |
| Lemma 2.1：第一（第二）坐标落在共轭类 `K` 的交换对恰有 `N` 个；`\|Ω\| = Nk`；式 (3)（计数形式与边缘分布） | Lean | `lemma_2_1_fst`、`lemma_2_1_snd`、`card_commPairs`、`card_commPairs_fst_eq`、`lawFst_eq` 等 |
| Prop 2.2：`C(G)^{-2/k} ≤ M(G) ≤ k/N`，不交换时两处都严格 | Lean | `prop_2_2`、`prop_2_2_strict` |
| **Thm 1.1（类大小部分，Hida–Kiyota 不等式）**：`(N/k)^{k/2} ≤ C(G)`，取等当且仅当 `G` 交换；整数形式 `N^k ≤ k^k C(G)²` | Lean | `theorem_1_1`、`theorem_1_1_lt`、`theorem_1_1_eq_iff`、`pow_le_mul_sq`、`pow_eq_mul_sq_iff` |
| Cor 2.3：`M(G) = (k/N) q(G)`，`C(G)^{2/k} ≥ N/(k q(G))` | Lean | `M_eq_q`、`cor_2_3` |
| Prop 3.2 的类大小部分：`C(A × B) = C(A)^{k(B)} C(B)^{k(A)}`、`k(A × B) = k(A) k(B)` | Lean | `classSizeProd_prod`、`card_conjClasses_prod` |
| Cor 3.1 的类大小部分：`p`-群的 `C(P)` 是 `p` 的幂 | Lean | `classSizeProd_eq_prime_pow` |
| Prop 4.1 的类大小一侧：`I(X;Y) = (2/k) log C(G) − log(N/k)`；`I ≥ 0`，`I = 0` 当且仅当交换 | Lean | `mutualInfo_eq`、`mutualInfo_nonneg`、`mutualInfo_eq_zero_iff` |
| §5 例子：`k(D₈) = 5`、`\|Ω\| = 40`、`C(D₈) = 8`、`M(D₈) = 19/40`、`q(D₈) = 19/25`、`8^{-2/5} < 19/40 < 5/8` | Lean + 内核计算 | `dihedral4_card_conjClasses`、`dihedral4_classSizeProd`、`dihedral4_M`、`dihedral4_q`、`dihedral4_prop_2_2` |
| Thm 1.1（次数部分）：`D(G) ≤ (N/k)^{k/2}`，取等当且仅当交换；`D(G) ≤ C(G)`；`h(G) > 1` 当且仅当不交换 | Lean（条件定理，见下） | `degree_le`、`degree_eq_iff`、`theorem_1_1_full`、`degree_lt_classSizeProd_iff` |
| Cor 2.3 第三式 `h(G) ≥ q(G)^{-k/2}`；Prop 3.2 `h(A × B) = h(A)^{k(B)} h(B)^{k(A)}`；Cor 3.1（`p`-群 `h(P) = p^e`，`e > 0` 当且仅当不交换）；Prop 4.1 `(2/k) log h = I + D_KL` | Lean（条件定理） | `cor_2_3_harada`、`prop_3_2`、`cor_3_1`、`klDiv_eq`、`prop_4_1` |
| Cor 3.3（幂零群的 Harada 猜想 II）；§4 经 Cambie–Dong–Mazzamurro 定理的另一证明；§5 例子的特征标部分（`D(D₈) = 2`、`h(D₈) = 4`、`h(D₈ × C₃) = 64`） | 文献（未形式化） | — |

**条件定理的假设**：Mathlib 目前没有有限群不可约复特征标的集合 `Irr(G)`，也没有 `|Irr(G)| = k(G)`、次数平方和公式 `Σ χ(1)² = |G|`、`χ(1) ∣ |G|`、直积的特征标是外张量积等结论。条件定理把这些写成假设 `IsDegreeFamily G d`：`d : ι → ℕ` 是一族正整数，`|ι| = k(G)`，`Σ dᵢ² = |G|`，其中某个 `dᵢ = 1`；Cor 3.1 另假设 `dᵢ ∣ |G|`，Prop 3.2 用 `(i, j) ↦ dᵢ eⱼ` 作为 `A × B` 的次数族。对真正的不可约特征标次数，这些假设由特征标理论保证，但本项目没有证明这一点。

**和论文的不同之处**（结论相同）：
1. "`G` 交换"写成 `∀ x y : G, Commute x y`。
2. 式 (3) 的概率写成计数形式和边缘分布 `lawFst`、`lawSnd`。
3. `q(G)` 按论文证明中的公式定义为 `Σ_{(x,y) ∈ Ω} 1/(k² a(x) a(y))`，并证明这些权重在 `G × G` 上总和为 1（`sum_univ_sampling`）。
4. 互信息非负、"为零当且仅当独立"是信息论的一般事实（论文引 Cover–Thomas），本项目没有形式化这个一般事实，而是对本题直接证明 `I ≥ 0` 与 `I = 0 ⟺ G` 交换（由 Thm 1.1 推出）。

**陈述的忠实性**：`classSize x` 是 `x` 所在共轭类的元素个数，`classSizeProd G` 是全体共轭类大小之积（每个类一个因子，与论文式 (1) 一致），`commPairs G` 是有序交换对的集合（含对角线和含单位元的对）。没有读到 Hida–Kiyota 的原文（RIMS 講究録 2148），Hida–Kiyota 不等式按本论文的转述理解。

**先例检索**（2026-12-08，选题时和动手前各查一次）：按 arXiv 编号和关键词（Hida Kiyota、Harada conjecture、Harouni、"class sizes" conjugacy product）查 GitHub 的 PR/issue 与仓库，没有找到这篇论文或 Hida–Kiyota 不等式的 Lean 形式化。检索只覆盖 GitHub 已索引的内容。

## Tephnadze 单位根和引理的最优常数（arXiv:2612.06367）详细说明

**题目**：对 `m ≥ 2`、`0 ≤ q ≤ m − 1`，`Λ_m(q) = (1/m) Σ_{j=0}^{m-1} |Σ_{k=1}^{q} exp(2πijk/m)|`。Tephnadze 在估计 Vilenkin 系的 Lebesgue 常数时证明了 `Λ_m(q) ≤ C_T ln(1 + min{q, m − q})`，`C_T = 7/2`。

**论文**：Oleksiy Karlovych，*Sharp version of Tephnadze's lemma on some sums of roots of unity*，[arXiv:2612.06367](https://arxiv.org/abs/2612.06367) v1（2026-12-01，math.GM，5 页）。Theorem 1：上述不等式对 `C_opt = 2/ln 2 ≈ 2.89` 成立，且这个常数最优。论文附 AI 声明（使用了 AI 工具，论证由作者核对）。

**本项目的结果**（`LeanSmallProblems/TephnadzeLemma.lean`，约 470 行）：

| 结论 | 可信度 | Lean 名称 |
| --- | --- | --- |
| **Theorem 1（上界）**：`Λ_m(q) ≤ (2/ln 2) ln(1 + d)`，`d = min{q, m − q}`；`q ≥ 1` 时严格 | Lean | `theorem_1`、`theorem_1_lt` |
| 式 (9)：`1 ≤ q ≤ m − 1` 时 `Λ_m(q) ≤ q/m + 1 + ln d < 2 + ln d` | Lean | `Lambda_le_aux`、`Lambda_lt` |
| **Theorem 1（最优性）**：`Λ_m(m − 1) = 2 − 2/m`；若不等式对常数 `C` 恒成立则 `C ≥ 2/ln 2`；`2/ln 2` 是最小的可行常数 | Lean | `Lambda_pred`、`optimal`、`isLeast_constant` |
| Tephnadze 原估计（`C_T = 7/2`） | Lean | `tephnadze` |
| 证明各步：内层和的三个估计（式 (2)）、Jordan 不等式（式 (5)）、`j` 与 `m − j` 配对（式 (4)）、和–积分比较（式 (6)–(7)）、`∫_0^{m/2} f = (m/2)(1 + ln d)`（式 (8)） | Lean | `norm_geom_le_card`、`norm_geom_le_sub`、`norm_geom_root_le`、`jordan'`、`sum_pair_le`、`sum_F_le`、`integral_F` |

**和论文证明的不同之处**（结论相同）：
1. 论文先用 `Σ_{k=1}^{m} ω^k = 0` 把 `q` 换成 `d`（式 (1)）；这里不做替换，直接证明内层和的模 `≤ q` 和 `≤ m − q`，合起来即 `≤ d`。
2. `f(t) = min{d, m/(2t)}` 写成分段函数（`t ≤ m/(2d)` 时取 `d`，否则取 `m/(2t)`），`t > 0` 时与原式相同（`F_eq_min`），避免 `t = 0` 处的 `m/0`。
3. 最后一步 `2 + ln d ≤ (2/ln 2) ln(1 + d)`：论文对 `g(x)` 求导；这里用 `x ≤ ((1+x)/2)²` 得 `ln x ≤ 2(ln(1+x) − ln 2)`，再用 `ln x ≥ 0`、`ln 2 < 1`。
4. `theorem_1` 不需要 `m ≥ 2`（`m = 1` 时只有 `q = 0`，两边都是 0）；`isLeast_constant` 的条件照论文写 `m ≥ 2`。

**陈述的忠实性**：`Lambda m q` 逐字按论文定义（`(1/m) Σ_{j ∈ range m} ‖Σ_{k ∈ Icc 1 q} exp(2πijk/m)‖`，`q = 0` 时内层为空和）。最优性用 `IsLeast` 表述：集合是"对所有 `m ≥ 2`、`q ≤ m − 1` 都有 `Λ_m(q) ≤ C ln(1 + d)` 的常数 `C`"。

**先例检索**（2026-12-08，选题时和动手前各查一次）：按 arXiv 编号和关键词（Tephnadze 等）查 GitHub 的 PR/issue 与仓库，没有找到这篇论文的 Lean 形式化。检索只覆盖 GitHub 已索引的内容。

## Cusick 数字和不等式只在二进制成立（arXiv:2612.12249）详细说明

**题目**：记 `s_b(n)` 为 `n` 的 `b` 进制数字和，`Δ_t(n) = s_b(n+t) − s_b(n)`。`μ_t^{(b)}(d)` 为 `{n : Δ_t(n) = d}` 的渐近密度，`c_t^{(b)} = μ_t^{(b)}(ℕ)` 为 `{n : Δ_t(n) ≥ 0}` 的渐近密度。Cusick 猜想（已由 Spiegelhofer–Wallner 等证明）：`b = 2` 时对一切 `t ≥ 1` 有 `c_t > 1/2`。

**论文**：Dawid Tarłowski，*Cusick's sum-of-digits inequality characterizes base two*，[arXiv:2612.12249](https://arxiv.org/abs/2612.12249) v1（2026-12-08，math.NT，6 页）。
- Theorem 1.1：`b ≥ 3` 时，`c_t < 1/2` 和 `c_t > 1/2` 各有无穷多个 `t`。因此"所有 `μ_t` 有公共中位数"当且仅当 `b = 2`。
- Theorem 4.1：给出使 `c_t ≤ 1/2`、`c_t < 1/2` 的最小 `t`。
- Observation 4.2：存在 `t` 使 `c_t = 1/2`，当且仅当 `b` 是 ≥ 4 的偶数。

**本项目的结果**（`LeanSmallProblems/CusickBaseTwo.lean`，约 1650 行）：

| 结论 | 可信度 | Lean 名称 |
| --- | --- | --- |
| **Theorem 1.1**：`b ≥ 3` 时 `{t ≥ 1 : c_t < 1/2}` 与 `{t ≥ 1 : c_t > 1/2}` 都是无穷集 | Lean | `theorem_1_1` |
| **Theorem 4.1**，`b = 3`：`T_≤(3) = T_<(3) = 23` | Lean + 内核计算 | `theorem_4_1_three` |
| **Theorem 4.1**，`b = 4`：`T_≤(4) = 2`，`T_<(4) = 11` | Lean + 内核计算 | `theorem_4_1_four` |
| **Theorem 4.1**，`b ≥ 5`：`T_≤(b) = ⌈b/2⌉`，`T_<(b) = ⌊b/2⌋ + 1` | Lean | `theorem_4_1_ge_five` |
| Theorem 4.1 证明中的数值表（`b = 3` 的 16 个值、`b = 4` 的 9 个值） | Lean + 内核计算 | `table_three`、`table_four` |
| Theorem 4.1 证明中的显式测度 `μ_23^{(3)}`、`μ_2^{(4)}`、`μ_11^{(4)}`（原子、几何尾部、其余为 0） | Lean + 内核计算 | `mu_three_23`、`mu_four_2`、`mu_four_11` |
| 式 (3.1) `c_11^{(4)} = 13/32`、(3.2) `c_23^{(3)} = 110/243` | Lean + 内核计算 | `c_four_11`、`c_three_23` |
| **Observation 4.2**，`b ≥ 3`：存在 `t ≥ 1` 使 `c_t = 1/2` ⇔ `b` 是偶数且 `b ≥ 4`；`H_t(x) ∈ ℤ[1/b]` | Lean | `observation_4_2`、`H_eq_div` |
| `b ≥ 3` 时所有 `μ_t`（`t ≥ 1`）没有公共中位数 | Lean | `no_common_median` |
| 式 (2.1)：`μ_1(1 − (b−1)j) = (b−1)/b^{j+1}`，其余为 0 | Lean | `mu_one_eq`、`mu_one_eq_zero` |
| 式 (2.2)、(2.3)：`μ_{tb+r₀}`、`H_{tb+r₀}` 的递推（论文引用为已知） | Lean | `mu_recursion`、`H_recursion` |
| 式 (2.4)、(2.5)、(2.6)，`μ_{bt} = μ_t` | Lean | `H_one`、`H_small`、`c_small`、`c_pred`、`mu_mul`、`H_mul` |
| 对一切 `b ≥ 2`、`t`、`x`、`d`，`H_t(x)`、`c_t`、`μ_t(d)` 作为密度存在；`c_t = Σ_{0≤d≤s(t)} μ_t(d)` | Lean | `hasDensity_H`、`hasDensity_c`、`hasDensity_mu`、`c_eq_sum_mu` |
| **Theorem 4.1**，`b = 2`：`T_≤(2) = T_<(2) = ∞` | Lean（条件定理，假设 `CusickConjecture`） | `theorem_4_1_two` |
| **Observation 4.2**，`b = 2`：没有 `t ≥ 1` 使 `c_t = 1/2` | Lean（条件定理，假设 `CusickConjecture`） | `observation_4_2_two` |
| 所有 `μ_t` 有公共中位数 ⇔ `b = 2`（`b ≥ 2`） | Lean（条件定理，假设 `CusickConjecture`、`CusickLower`；`b ≥ 3` 一侧不用假设） | `common_median_iff` |
| 式 (1.2)（Cusick 猜想）、式 (1.3) 的第二部分 `μ_t^{(2)}(−ℕ) ≥ 1/2` | 文献（他人已证明；本项目未形式化，作为显式假设） | `CusickConjecture`、`CusickLower`；论文引用 Spiegelhofer–Wallner、Cheng [arXiv:2606.23398](https://arxiv.org/abs/2606.23398)、Tarłowski [arXiv:2608.24948](https://arxiv.org/abs/2608.24948) 等 |
| `μ_t` 是概率测度（`Σ_d μ_t(d) = 1`）且均值为 0 | 文献（论文第 1 页称为已知或容易；本项目未形式化） | — |

**`b = 2` 的假设**（写在文件中，均为 `Prop`，只在条件定理中作为前提出现）：
- `CusickConjecture : ∀ t, 1 ≤ t → 1/2 < c 2 t`，即论文式 (1.2)；
- `CusickLower : ∀ t, 1 ≤ t → 1/2 ≤ density {n | delta 2 t n ≤ 0}`，即论文式 (1.3) 的第二部分。

**和论文证明的不同之处**（结论相同）：
1. 论文用测度递推 (2.2) 计算 `c_t`。这里先证明**周期性**：若 `t < b^L`、`L ≤ M` 且 `s(t) − (M−L)(b−1) < x`，则 `Δ_t(n) ≥ x` 只依赖于 `n mod b^M`（`ge_iff_mod`、`delta_carry`）。于是相应集合是周期集，密度等于一个周期内的计数除以 `b^M`（`hasDensity_of_periodic`）。
2. 具体数值因此化为有限计数。计数用结构递归的 `ds`、`cnt` 写成，由内核 `decide +kernel` 检查（最大周期 `3^7 = 2187`，整个文件编译约 40 秒），没有用 `native_decide`。`ds_eq` 证明 `ds` 与 `Nat.digits` 的数字和一致。
3. 递推 (2.2)、(2.3) 在论文中是引用的已知结果，这里给出证明（`hasDensity_tb`，基于按余数分解密度的 `hasDensity_residue`）。
4. `T_≤(b)`、`T_<(b)` 用 `IsLeast` 表述；`b ≥ 5` 时 `⌈b/2⌉` 写成自然数除法 `(b + 1)/2`。
5. 显式测度的几何尾部用 `mu_tail` 证明：在不进位的余数上 `Δ_t` 足够大、进位修正量足够大时，`μ_t(d − (b−1)) = μ_t(d)/b`。

**陈述的忠实性**：
- `s b n = (Nat.digits b n).sum`；`delta b t n = s b (n+t) − s b n`（整数）。
- 渐近密度 `HasDensity A δ` 定义为 `|A ∩ [0, N)| / N → δ`；`density` 是这个极限（`limUnder`）。文件证明了用到的所有极限都存在。
- `c b t` 是 `{n : Δ_t(n) ≥ 0}` 的密度，即论文的 `H_t(0) = μ_t(ℕ)`。
- 中位数 `IsMedian b t m` 用 `{n : Δ_t(n) ≤ m}` 和 `{n : Δ_t(n) ≥ m}` 的密度表述。

**数值核对与论文的问题**：
- 用 Python 暴力计算核对了 `b = 3, 4` 表中全部 `c_t`、`b = 5…9` 的 (2.6)，以及三个显式测度，与论文一致。
- Lean 证明中这些值也全部通过。
- 没有发现论文陈述有问题。

**先例检索**（2026-12-09，选题时和动手前各查一次）：按 arXiv 编号和关键词（Cusick、sum of digits 等）查了 GitHub 的 PR、issue 与代码，也查了 rainwangphy/aftd-platform、google-deepmind/formal-papers-2026，没有找到这篇论文的 Lean 形式化。google-deepmind/formal-conjectures 中有 `TuDengConjecture.lean`（相关的 Tu–Deng 猜想），不是本文结果。检索只覆盖 GitHub 已索引的内容。

## 重标号乘法表的五格图案（arXiv:2612.25891v1）

Manny Villegas 的 *Five-cell patterns in relabelled ring multiplication tables* 允许行、列和符号各自独立重标号。只计算填入的格子数。`RingPatterns.theorem_1_p_two` 证明定理 1 的 `p = 2` 情形，两个方向的最小值都是 4。

- 在 ℤ/4ℤ 中，行和列都取 1、3，得到棋盘格 `[[1,3],[3,1]]`。在 𝔽₂ × 𝔽₂ 中，两条对角线各自恒定会迫使四格相同（`checkerboard_R`、`not_checkerboard_S`）。
- 在 𝔽₂ × 𝔽₂ 中，行取 (1,1)、(0,1)，列取 (1,1)、(1,0)，四个乘积各不相同。ℤ/4ℤ 中的任意两行两列都做不到（`rainbow_S`、`not_rainbow_R`）。
- `at_most_three` 证明至多三格的任意图案都能在两个环中实现。三个格子的行、列和符号各有五种相等关系。Lean 内核检查全部 125 种组合，对同一位置的符号一致的每种组合，验证两边各有一组可用的行列赋值。重复列出已有格子即可覆盖一格、两格，空图案单独处理。

### 其余结果与核查入口

定义在 [RingPatterns.lean](LeanSmallProblems/RingPatterns.lean)。`Pattern n` 枚举 n 个不同地址，`Same` 比较相等关系，`same_iff_injection` 证明它等价于在已使用标签上的单射。`Occurs` 分别处理行、列和乘积，`Equivalent` 还允许重排观察次序和转置。下表中的声明均在 `RingPatterns` 命名空间。

| 原文 | Lean 入口 | 结论 |
| --- | --- | --- |
| 定理 1、引理 3 | [Minima.lean](LeanSmallProblems/RingPatterns/Minima.lean) 中的 `theorem_1`、`lemma3` | 两个方向最小值在 p = 2 时为 4，在所有奇素数时为 5。满足论文条件的环实现所有至多四格的图案。 |
| 引理 2、单行判据 | [Tests.lean](LeanSmallProblems/RingPatterns/Tests.lean) 中的 `lemma2_A`、`lemma2_B₁`、`lemma2_B₂`、`criterion_U`、`criterion_V` | A 等价于存在非零幂零元，两个 B 均等价于某两个零因子乘积非零。U、V 分别检测非零零因子的零化子或乘法像是否至少有四个元素。 |
| 定理 4 | [Coverage.lean](LeanSmallProblems/RingPatterns/Coverage.lean) 的 `theorem4`、[Appendix.lean](LeanSmallProblems/RingPatterns/Appendix.lean) 的 `classification` | 在有非零零因子且乘 2 单射的交换含幺环中，除五种类型外所有图案均可实现。五个判据完全决定可实现性。 |
| 推论 5 | [Cases.lean](LeanSmallProblems/RingPatterns/Cases.lean) 的 `corollary5`、[Examples.lean](LeanSmallProblems/RingPatterns/Examples.lean) 的 `all_six`、`six_distinct`（Appendix） | 六种集合均有实例且互异。第四个例子以常数项和两个一次项系数构造平凡平方零扩张。 |
| 计数及素数平方阶推论 | [Profiles.lean](LeanSmallProblems/RingPatterns/Profiles.lean) 的 `corollary5_counts`、`prime_counts`，以及 [Primes.lean](LeanSmallProblems/RingPatterns/Primes.lean) 的 `prime_only_Rp`、`prime_only_Sp` | 按原表顺序为 59686、59716、59446、59456、59476、59956。p = 3 共有 59206 种，p ≥ 5 共有 59236 种。只有 A 在模平方环独有，两个 B 在直积环独有，各方向共 240、480 种。 |

**证明方法与原文的差异**

- 先证五格分类，再给四格及以下的图案补上独立的新行、新列和新符号。每种例外都没有孤立格，因此扩充后的图案必定可实现。限制回原格子即可得到引理 3。
- 附录 A、B 的数学结论由另一套证书验证。按首次出现编号得到 52 个词和 1153 个有效支撑，以度数矩区分 20 个代表。每个代表检查 52 个符号词。其中 1019 项各有两套构造，乘积两个坐标均限制在 −1、0、1。其余 21 项对应例外，直接用代数判据处理。按原文把 A 的两项和两个 B 的四项分别计入，即得 1021 和 1023。见 `Cert.verify_all`、`Cert.census`、`appendix_records`、`accepts_iff`、`total_filter`。
- 推论 5 用显式的九元素参数化和商环映射处理基数，适用于无限环。没有逐步移植原文 Python 程序、引理 3 的手工表或中间的环同构论证。
- 独立外部核算对两个九阶乘法表各枚举 25621596 个五格子集，展开全部观察次序后与分类所得集合一致。这一步只作交叉核对。

**复现**。运行 `lake build LeanSmallProblems.RingPatterns.Appendix` 编译本篇全部模块。运行 `python3 scripts/ring_patterns/certificates.py` 可重新搜索并比对 [Data.lean](LeanSmallProblems/RingPatterns/Data.lean) 的压缩证书。Lean 构建直接在内核验证数据。对 45 个声明运行了 `#print axioms`，依赖均在标准三公理内。该工作在 Zenodo v1.4 之后加入。

**独立复核范围**。据用户提供的报告，另一 AI 对[提交 `f1487be` 的 RingPatterns.lean](https://github.com/WSGMReallyAi/lean-small-problems/blob/f1487be05fb8ae221b34be3d979f971348823231/LeanSmallProblems/RingPatterns.lean) 核对了源码哈希、定义和定理陈述，重新编译并通过 LeanChecker 内核重放与公理检查。独立 Python 程序穷举了两个四阶环的一至四格图案，确认三格以内两边的图案集合相同，四格时分别有 30 和 20 种独有的有序图案。这份报告覆盖定理 1 的 p = 2 分支。
