# Clifford 相关表压缩分类的第一版查重记录

**新版入口**　[第二版 PDF](chsh-review.pdf) · [逐项回复与追加检索](chsh-round2.md) · [声明原始输出](../scripts/chsh/statements.txt)。下文页码和验证项数针对第一版。

[第一版 PDF](https://github.com/WSGMReallyAi/lean-small-problems/blob/11ce5111277d71d2bbe75037c69ff29abcf9a5ee/notes/chsh-review.pdf) · [第一版 LaTeX](https://github.com/WSGMReallyAi/lean-small-problems/blob/11ce5111277d71d2bbe75037c69ff29abcf9a5ee/notes/chsh-review.tex) · [分模块证明索引](chsh-closure.md) · [审查用 Lean 双向命题](../LeanSmallProblems/CHSH/SpinReview.lean) · [公理检查脚本](../scripts/chsh/Review.lean)

复核稿第 1 版。证明版本固定为 [4d24ee50e3b6605948602485855297d0587a5844](https://github.com/WSGMReallyAi/lean-small-problems/tree/4d24ee50e3b6605948602485855297d0587a5844)。截至本轮检索，尚未找到在相同量词下给出完整分类的先例。已知结果覆盖若干关键部分，尤其三维秩归约和正交三轴的猜测游戏分离。不能据此确认首创。这里的查重是数学结果与文献的比对，未用商业论文库计算文本相似度。

## 复核对象

对任意实内积空间 E 中的单位方向族，要求 Alice 的 Clifford 族在整个 E 上定义。每个标签独立选择一个方向和一名接收者，保留一个有符号的二元相关值。接收者回复为对称收缩，与 Alice 对易，跨所有者对易。允许重选表示和状态，要求同一张表中至多一名接收者使用非标量算符。完整分类将任意标签与所有者分配的普遍可压缩性、两人各持全族一份、两人各复制任一至多四轴子族、秩至多三且可逐轴翻号进入 45° 闭球冠四项等同。指标集可以无限。局部条件量化该子族上的全部可行表，不能简写成检查给定表的任意四项。

英文稿第 2 页给定义，第 3–6 页证明充分性和球冠必要性，第 7–8 页给任意独立四轴障碍，第 9 页给局部到全局归约，第 10 页给可独立手算的 8×2×2 反例。第 11–13 页是文献比较、给审稿人的问题与复现步骤。

## 本轮优化和验证边界

- 形式化补入 Global.compress_strategy、resize_single、obstruction。正向允许标签、所有者和输入态空间位于彼此独立的宇宙。反向把任意候选单接收者实现限制到反例的有限方向张成空间，重建后延拓，排除通过增大候选态空间的 Lean 宇宙消除反例的可能。不要只看 Universal 的固定宇宙封装。
- 第 3 页直接在正交基的有限子集上写左右乘法，消除纸笔证明里引用无限维极限构造的需要。第 6 页额外给出交换混合构造内的最优公共值 1/(2√(1−p²))，未主张所有量子策略的最优值。这两处是独立纸笔推导。Lean 用递归 Clifford 对、超滤子延拓和 a=2p² 的多项式严格间隙。几何矩阵替换在 Lean 中用两向量合并实现。
- 在上述提交对应的源码上，lake build LeanSmallProblems.CHSHSpinReview 和全仓 lake build 均通过。全仓有无关的 Erdos677 既有 sorry 警告。本专题 24 个模块的 165 条公理输出均只有 propext、Classical.choice、Quot.sound。审计脚本打印依赖供检查，先前模块通过依赖链间接覆盖。Lean 未要求实内积态空间完备。论文与 Lean 陈述的对应性尚待独立审核。
- PDF 使用英文，标明 AI 参与和待复核状态。LaTeX 编译通过，检查了页面、内外链接目标与提取文本。可用 latexmk -pdf chsh-review.tex 复现。

## 查重路径与结论

本轮用 alphaXiv 搜索完整命题，用 Exa 追查相邻概念，再下载原文对读。沿用[三维加权界](chsh-three.md)、[三人判据](chsh-priority.md)与[两人两设置](chsh-support.md)的线索。检索词组包括 one-at-a-time guessing、super bipartite advantage、monogamy of squared correlations、quantum steering、spin factors、asymmetric cloning、Pauli compatibility、joint numerical range、real projective caps、spherical Helly 和 Clifford trace。未穷尽付费期刊、未公开稿件或不同语言中的等价表述。

| 直接核对的来源 | 已有覆盖 | 与本稿需区分的量词或方法 |
| --- | --- | --- |
| [Schleppy–Soljanin，定义 5、第 15 页、定理 III.2 和 IV.1](https://arxiv.org/pdf/2608.17201) | 一次选一人猜测，去掉一人后裁判与其余人解耦的基准，三 Pauli 轴双人等权值 5/6 且严格优于此基准 | 固定空间张量模型中，解耦保证旁观者的边缘相关可用标量重现。反向可把标量旁观者放在独立因子。其目标由设置和选人概率相乘，固定裁判，未由此推出逐标签可行集的等价。这里也未解出一般乘积权猜测游戏 |
| [Chiribella，推论 2 式 (21)](https://arxiv.org/pdf/2311.10929) 与 [Oszmaniec 等，引理 7](https://arxiv.org/pdf/1609.06139) | 真实分块谱面体的极点秩界直接给出所用限制。两个所有者块加松弛块，固定和与两个迹，则上界 16，三个秩至少二将给 18。无迹扰动有先例 | 不将秩归约列作新定理。应继续检查投影估计与独立逐标签加权平方界的组合 |
| [Toner–Verstraete，定理 1](https://arxiv.org/pdf/quant-ph/0611001)、[Kurzyński 等](https://arxiv.org/pdf/1010.2012)、[Reid，式 (13)](https://arxiv.org/pdf/1310.2729) | 两个 CHSH 总分的区域、反对易平方约束、多观察者推断方差关系 | 分别限制聚合得分、反对易族或特殊设置，未定位由全部测试恢复同一名非标量接收者的逆向构造 |
| [Xu–Schwonnek–Winter，定理 6](https://arxiv.org/pdf/2308.00753)、[McNulty–Facchi–Pascazio，式 (34)–(36)](https://arxiv.org/pdf/2611.06592) | 图反对易条件下的平方期望体与固定 Pauli 族的谱支持公式 | 图表示未必分解为指定 Clifford 方向乘以接收者算符，固定 Pauli 族也不涵盖回复算符优化 |
| [Robinson，第 1 页](https://arxiv.org/pdf/1707.00188) | Clifford 代数上的偶迹、左右乘法和内积相容性 | 第 3 页的显式写法属于标准表示方法，不主张这一工具首创 |
| [Zhou，定理 1](https://arxiv.org/pdf/2612.28187)、[Cheng–Hall](https://arxiv.org/pdf/1610.09302)、[Hashagen](https://arxiv.org/pdf/1607.03723) | 共同概率补全、三比特相关张量各向异性和非对称克隆 | 检索得到的相邻问题。未找到将这些结果直接转化为本稿闭球冠和秩阈值的论证 |
| [Polyanskii](https://arxiv.org/pdf/2006.02192) | 不可分球冠族由半径和控制的覆盖 | 与逐轴翻号下固定半径的可行中心不同。普通 Helly 定理和紧性本身是标准工具 |

## 可直接交给复核者的问题

请独立审查第 2 页定理 1，先判断数学证明能否成立，再核对 Lean 的定义和量词。优先寻找反例或缺失假设，重点看第 4 页是否偷偷用了同一人的两次回复对易、第 8 页三阶系数符号、第 9 页正交退化、以及任意维延拓是否保持全部标量回复。请独立计算第 10 页的四个相关值。若有先例，给出定理编号与逐项归约。请将数学错误、形式化陈述偏差、文献归属问题和行文建议分开，注明页码与可复现依据，并明确哪些检查没有实际执行。
