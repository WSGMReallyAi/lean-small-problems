# Sun–Zhu 的阈值问题复核与查重

复核对象是 [df7f420 的 TopKVoting.lean](https://github.com/WSGMReallyAi/lean-small-problems/blob/df7f420094d18e6362ace22996463694d86fb7a0/LeanSmallProblems/TopKVoting.lean)。这次由同一会话重读、重新验证并补等价性证明，未做独立 AI 或人工复核。本笔记也收录对 6fdbcfc 的续查。[最小阈值及直接证明](top-k-golden.md)已取代[初次线性上下界](top-k-linear.md)。后续见[两问的文献重合与 JAIR 条件上界核查](top-k-priority.md)。

## 原题到底要求什么

核实 [arXiv 摘要及版本历史](https://arxiv.org/abs/2607.03564)，本轮所见最新为 Sun 和 Zhu 的 [v2，2026-10-10](https://arxiv.org/pdf/2607.03564v2)。以 PDF 页码为准。第 7 页 §6 第二问要求每个固定 k 存在某个 nₖ，使所有 n>nₖ 满足 Wₖ(n)=2n/k−1。第一问是能否对每个 n 仅以 polar metrics 求出同一最坏值，另见[四组票反例与查重](top-k-polar.md)。主文用 n 表示候选人数。不要把早期索引的随机化题名或其他论文中 n 表示选民数的写法带入本题。

**结论**　旧定理的表述经过了等价改写，在所断言的范围内给出了原题的肯定答案。它比单纯的存在命题多给了一个可取的阈值。新模块 [TopKPaper](../LeanSmallProblems/TopKVoting/Paper.lean) 直接定义论文的 W，形式化了改写的依据和原题的存在量词。以下用 [TopKVoting](../LeanSmallProblems/TopKVoting.lean) 的短名称及 Paper 命名空间定位。

| v2 §2 第 2–3 页 | Lean 对应 | 核对结果 |
| --- | --- | --- |
| n 名候选人，1≤k≤n，每人有序列出 k 个互异对象 | Fin n、Fin k ↪ Fin n | 编号从 0 开始。有限候选集可重标号。旧、新阈值都推出 k<n |
| 只比较榜内先后和榜内对榜外 | Paper.Above、Consistent、Paper.consistent_iff | 旧写法在比较同一对象时多一个反身真式。两个榜外对象无约束，已证等价 |
| 任意有限选民，每人等权 | Paper.Profile、原 Guarantee | 原文用随机选民的期望和票数占比，按非空有限选民理解。空选民时均匀随机选民无定义。Lean 显式要求 Nonempty |
| 所有人和候选人在同一度量空间，脚注 1 允许伪度量 | 对任意 PseudoMetricSpace Y 及两张位置映射取上确界 | 允许距离相等和重合。原文的伪度量可直接放在选民与候选人的不交并上，反向可拉回到该并集。有限像已足够，Type 的宇宙选择不损失任何有限实例 |
| 社会成本是平均距离，除以最小社会成本 | Paper.avg、best、ratio、placement_le | 旧版用总距离，同时与每个对手比较。正的选民数可消去，有限候选集有最小值 |
| 0/0=1，正数/0=+∞ | ratio 用扩展非负实数分支，ratio_le | **只在 D≥1 时**证明乘法界等价。若最小成本为零，则有限界要求赢家也为零。原题目标值在阈值范围内严格大于 1。没有套用 Lean 实数的除零运算 |
| 固定票型和赢家，先对全部相容度量取最坏值 | Paper.distortion | 度量、位置和相容性均在赢家选定后量化。旧版没有把赢家选在度量之后 |
| 机制下确界与逐票型最小失真 | Paper.W、minimax、guarantee_iff、exact_of_least | 先定义 inf_f sup_σ，再以候选集有限、逐票型取最小者证明等于 sup_σ min_w。机制可依赖票型，不能依赖未报告距离。旧版 IsLeast 是实数乘法界的最小值。已证明它在目标值大于 1 时给出同一 W |
| §6 对每个 k 存在阈值，严格 n>nₖ | Paper.eventual | k≥1 显式给出。NeZero n 由正整数 n 自动具备。取 nₖ=⌊(2+√2)k⌋，另有 exact_value 的实数条件。Golden.least_cutoff 取最小值，k=1 见 Golden.plurality |

旧证明的逻辑也逐步复查过。choose 在读入位置之前选定赢家。combine 同时计入上榜者和首选在指定集合外的选民时，只加 max(0,D−2Z)，没有在交集重复计算。finish 的关键差值乘 n² 后为 (n−k)(n−k²−k)−k²，在 n≥k²+k+1 时为正。反向 balanced 的循环票不依赖赢家，选定赢家后再指定直线位置符合对抗顺序。所有结论均不要求多项式时间、匿名性、中立性或严格距离序。

## 续查更正

初查漏掉了一篇有直接推论的论文。用 Exa 追加 Bucklin、generalized Bucklin、4.236、fallback bargaining、截断选票和两篇论文编号交叉检索后，核对了 [Frank–Peters 2608.28340v1](https://arxiv.org/pdf/2608.28340v1) 第 4 页附近的 §2 和第 10–12 页的 §3.2。其定理 3 已给首个达标深度规则及所需的完整排序上界。Lemma 9 也包含两票交集论证。对 M 名选民选 q=⌈M min(k/n,(3−√5)/2)⌉，前 k 名票数总和 Mk 保证不迟于第 k 名就能确定赢家。任一相容位置都可补全为相容的全序，故定理 3 适用。上界加 Sun–Zhu 的 Corollary 4 已能肯定回答原文存在性问题。详见[归约、直接证明及边界](top-k-golden.md)。

检索未定位同时给出一般 k 必要性与最小阈值的先例。Frank–Peters 对特定投票规则的紧性不能直接用作对所有确定性机制的下界。未查到完整判据或相应 Lean 形式化，不构成优先权保证。

## 文献与代码

检索包括 Exa、alphaXiv、OpenAlex、GitHub 代码和本地 Lean 参考源码。用题名、编号、作者与 top-k、k-top、partial rankings、truncated ballots、metric distortion、approval lower bound、plurality veto、matching、2+√2 和 golden ratio 等组合。按问题模型和显式常数筛查，未凭摘要中的“tight”判断重合。

| 来源 | 重合与区别 |
| --- | --- |
| [Sun–Zhu v2](https://arxiv.org/pdf/2607.03564v2)，Theorem 2、Corollaries 4–5、Lemma 10、§6 | 一般下界和循环票已有。k=2 的精确阈值为 5（即从 n=6 起）。Lemma 10 的 n=5 最坏票型也用一个集中上榜的候选人和一个首选对手。新反例沿用这一思路，推广为任意 k 的有限整数构造，未声称发现原型。[作者代码](https://github.com/xyzqm/top2-voting)是 LP 与证书，不是一般 k 的 Lean 证明 |
| [Kempe](https://arxiv.org/pdf/1911.08129) §5 | 已有按上榜率分层、对高频候选人建图的思路，并有同阶的上下界。本文的具体分界与逐人估计另证 |
| [Anagnostides–Fotakis–Patsilinakos](https://arxiv.org/pdf/2107.02489) Theorem 4.5、Conjecture 4.6、Proposition 4.7 | 一般上界 6n/k+1（换成本题变量）。猜想的同一选民子集上的匹配若成立可给 4n/k−1。四组票下界已排除该数值保证，匹配定义的适用范围见[续查](top-k-priority.md) |
| [Kizilkaya–Kempe](https://arxiv.org/pdf/2206.07098) Algorithm 1、Theorem 1 | 否决过程和最后标签的匹配论证均有直接先例。新证明按上榜率筛选、给未列候选人并列末位，并额外证明何时可从部分选票得到所需距离比较。不能直接套用完整排序的失真 3 |
| [k-ApprovalVeto](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p1127.pdf) | 同样用上榜票和否决，但其否决步骤需要知道剩余候选人中谁排最后，通常不能仅由前 k 名获知 |
| [Borodin 等](https://www.ijcai.org/proceedings/2022/17)、[Ebadian 等](https://www.ijcai.org/proceedings/2024/0309.pdf) | 前者研究效用福利，后者研究可选的成对比较查询。输入或目标不同 |
| Atlas Lean 的 [MetricDistortion](https://github.com/facebookresearch/atlas-lean/blob/ed6098ba4cd78163f76f669d562f2a72730c5a91/library/MathlibExt/GameTheory/SocialChoice/MetricDistortion.lean) 和 [DominationGraph](https://github.com/facebookresearch/atlas-lean/blob/ed6098ba4cd78163f76f669d562f2a72730c5a91/library/MathlibExt/GameTheory/SocialChoice/DominationGraph.lean) | 查到完整严格排序下的伪度量模型及支配图。与概念和工具部分重合。本仓库仅依赖 Mathlib 及本项目模块 |

以编号限定 Lean 语言、top-k 与 metric distortion 限定 Lean 语言检索，均未定位直接实现。关于充分性与已知结果的具体关系，以前述续查更正为准。检索时 [OpenAlex 记录](https://openalex.org/W7167571131) 的被引数为零，可能有索引延迟。Consensus 引文接口要求重新认证，未从该接口取得结果。未覆盖未索引的手稿和所有代码仓库。以上只能作为初步文献优先权判断。

## 验证

初次复核的四模块分别为 11、13、8、11 个定理或引理。本轮 TopKLinear 抽出 charge 和 two_sets，保留原有接口。新增 TopKGolden 的 15 个定理或引理。五模块共 60 项，经隔离重编和普通导入，两份公理输出相同，均只用标准公理。MCP 首次检查 least_cutoff 曾报 sorryAx，直接导入检查未复现，重启 MCP 后重新验证 least_cutoff、plurality 也仅有标准三公理。Lean MCP 用于诊断、检查目标及抽查主定理。独立输出目录重编和全仓构建情况见交接笔记。未运行论文附带的枚举或其他枚举。后续复核建议先查 Paper.guarantee_iff、Linear.missing、Linear.local_bound、Linear.shortlist、Barrier.aligned、Golden.bridge、Golden.quota 和 Golden.exact_iff。
