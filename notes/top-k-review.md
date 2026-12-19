# Sun–Zhu 的阈值问题复核与查重

复核对象是 [df7f420 的 TopKVoting.lean](https://github.com/WSGMReallyAi/lean-small-problems/blob/df7f420094d18e6362ace22996463694d86fb7a0/LeanSmallProblems/TopKVoting.lean)。这次由同一会话重读、重新验证并补等价性证明，未做独立 AI 或人工复核。新结果见[线性上下界](top-k-linear.md)。

## 原题到底要求什么

核实 [arXiv 摘要及版本历史](https://arxiv.org/abs/2607.03564)，本轮所见最新为 Sun 和 Zhu 的 [v2，2026-10-10](https://arxiv.org/pdf/2607.03564v2)。以 PDF 页码为准。第 7 页 §6 第二问要求每个固定 k 存在某个 nₖ，使所有 n>nₖ 满足 Wₖ(n)=2n/k−1。第一问是能否对每个 n 仅以 polar metrics 求出同一最坏值，是不同的问题。主文用 n 表示候选人数。不要把早期索引的随机化题名或其他论文中 n 表示选民数的写法带入本题。

**结论**　旧定理的表述经过了等价改写，在所断言的范围内给出了原题的肯定答案。它比单纯的存在命题多给了一个可取的阈值。新模块 [TopKPaper](../LeanSmallProblems/TopKPaper.lean) 直接定义论文的 W，形式化了改写的依据和原题的存在量词。以下用 [TopKVoting](../LeanSmallProblems/TopKVoting.lean) 的短名称及 Paper 命名空间定位。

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
| §6 对每个 k 存在阈值，严格 n>nₖ | Paper.eventual | k≥1 显式给出。NeZero n 由正整数 n 自动具备。取 nₖ=⌊(2+√2)k⌋，另有 exact_value 的实数条件 |

旧证明的逻辑也逐步复查过。choose 在读入位置之前选定赢家。combine 同时计入上榜者和首选在指定集合外的选民时，只加 max(0,D−2Z)，没有在交集重复计算。finish 的关键差值乘 n² 后为 (n−k)(n−k²−k)−k²，在 n≥k²+k+1 时为正。反向 balanced 的循环票不依赖赢家，选定赢家后再指定直线位置符合对抗顺序。所有结论均不要求多项式时间、匿名性、中立性或严格距离序。

## 文献与代码

检索包括 Exa、alphaXiv、OpenAlex、GitHub 代码和本地 Lean 参考源码。用题名、编号、作者与 top-k、k-top、partial rankings、truncated ballots、metric distortion、approval lower bound、plurality veto、matching、2+√2 和 golden ratio 等组合。按问题模型和显式常数筛查，未凭摘要中的“tight”判断重合。

| 来源 | 重合与区别 |
| --- | --- |
| [Sun–Zhu v2](https://arxiv.org/pdf/2607.03564v2)，Theorem 2、Corollaries 4–5、Lemma 10、§6 | 一般下界和循环票已有。k=2 的精确阈值为 5（即从 n=6 起）。Lemma 10 的 n=5 最坏票型也用一个集中上榜的候选人和一个首选对手。新反例沿用这一思路，推广为任意 k 的有限整数构造，未声称发现原型。[作者代码](https://github.com/xyzqm/top2-voting)是 LP 与证书，不是一般 k 的 Lean 证明 |
| [Kempe](https://arxiv.org/pdf/1911.08129) §5 | 已有按上榜率分层、对高频候选人建图的思路，并有同阶的上下界。本文的具体分界与逐人估计另证 |
| [Anagnostides–Fotakis–Patsilinakos](https://arxiv.org/pdf/2107.02489) Theorem 4.5、Conjecture 4.6、Proposition 4.7 | 一般上界 6n/k+1（换成本题变量）。猜想的同一选民子集上的匹配若成立可给 4n/k−1。我们的匹配用全体选民的短名单标签，未证明这个匹配猜想 |
| [Kizilkaya–Kempe](https://arxiv.org/pdf/2206.07098) Algorithm 1、Theorem 1 | 否决过程和最后标签的匹配论证均有直接先例。新证明按上榜率筛选、给未列候选人并列末位，并额外证明何时可从部分选票得到所需距离比较。不能直接套用完整排序的失真 3 |
| [k-ApprovalVeto](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p1127.pdf) | 同样用上榜票和否决，但其否决步骤需要知道剩余候选人中谁排最后，通常不能仅由前 k 名获知 |
| [Borodin 等](https://www.ijcai.org/proceedings/2022/17)、[Ebadian 等](https://www.ijcai.org/proceedings/2024/0309.pdf) | 前者研究效用福利，后者研究可选的成对比较查询。输入或目标不同 |
| Atlas Lean 的 [MetricDistortion](https://github.com/facebookresearch/atlas-lean/blob/ed6098ba4cd78163f76f669d562f2a72730c5a91/library/MathlibExt/GameTheory/SocialChoice/MetricDistortion.lean) 和 [DominationGraph](https://github.com/facebookresearch/atlas-lean/blob/ed6098ba4cd78163f76f669d562f2a72730c5a91/library/MathlibExt/GameTheory/SocialChoice/DominationGraph.lean) | 查到完整严格排序下的伪度量模型及支配图。与概念和工具部分重合。本仓库仅依赖 Mathlib 及本项目模块 |

以编号限定 Lean 语言、top-k 与 metric distortion 限定 Lean 语言检索，均未定位直接实现。未找到其他工作给出 §6 第二问的一般答案、这里的线性上下界或等价的完整形式化。检索时 [OpenAlex 记录](https://openalex.org/W7167571131) 的被引数为零，可能有索引延迟。Consensus 引文接口要求重新认证，未从该接口取得结果。未覆盖未索引的手稿和所有代码仓库。以上只能作为初步文献优先权判断。

## 验证

旧模块保留原文。新模块另证线性充分条件、与论文定义的等价性、整数反例和阈值必要条件。四模块分别为 11、13、8、11 个定理或引理。Lean MCP 用于诊断、检查目标及抽查主定理。独立输出目录重编和全仓构建情况见交接笔记。未运行论文附带的枚举或其他枚举。后续复核建议先查 Paper.guarantee_iff、Linear.missing、Linear.local_bound、Linear.shortlist 和 Barrier.aligned。
