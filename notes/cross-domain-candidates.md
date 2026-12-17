# 跨学科候选第一轮

仅做选题。工作量按现有 Mathlib、单个代理会话粗估，均无需搜索枚举。查重限 GitHub 公开仓库名称、描述、部分 README 与源码，未覆盖未索引代码、所有证明器及最新勘误，不能认定首创。

## A　数据流算法，优先推荐

Anderson 等，[A High-Performance Algorithm for Identifying Frequent Items in Data Streams](https://doi.org/10.1145/3131365.3131407)，按 [arXiv v2](https://arxiv.org/pdf/1705.07001) Algorithm 3、Lemma 4、Theorem 2 定位。正实权更新。目标是 MED 的确定性尾部误差界，不含哈希表计时、抽样和合并。

令 r 为论文 k*，满表时 d 为第 r 大计数（计重数）。先证每次更新后对每个键 i 有 0 ≤ fᵢ − ĉᵢ ≤ D，且 rD ≤ N − C，其中 D 为历次 d 之和，N 为总输入权重，C 为表内总量。减计数时至少 r 项各损失 d，新键补入 max(Δ−d,0)，故两条不变量同时保持。Δ=d 时原文允许保留零值键，建模时应显式区分成员资格和计数。

对任意 j 元集合 S，∑S f ≤ C + jD，因此 (r−j)(fᵢ−ĉᵢ) ≤ N−∑S f（j<r）。取最高频的 j 项即得原结论。用 Finset.sum、List 归纳，先抽象出阈值的两个计数条件，再用排序实现。预计不变量和推论 1 个会话，含具体更新与排序共 2–3 个。

部分重合。搜 Misra-Gries、heavy hitters、reduce-by-median、1705.07001。[StreamingComplexity](https://github.com/mcmorrod-web/lean-complexity-theory/blob/HEAD/LeanComplexity/StreamingComplexity.lean) 与 [Theorem 143](https://github.com/rajathgadagkar/complexity-theory-lean/blob/HEAD/theorems/143-misra-gries-count-min-streaming/Theorem.lean) 有单位更新版本，未定位到上述加权 MED 尾界。

## B　公平性统计，最小试题

Chouldechova，[Fair prediction with disparate impact](https://arxiv.org/pdf/1610.07524)，[期刊版](https://doi.org/10.1089/big.2016.0047)，式 (2.4)。从二元混淆矩阵计数推出
FPR = p/(1−p) · (1−PPV)/PPV · (1−FNR)。
要求正负类均非空且 TP>0。两组 0<PPV<1 相同、FNR 相同时，FPR 随基准率 p 严格递增。PPV=1 时 FPR 可同时为零。先证交叉相乘式，再用 field_simp。约半个到一个会话，仅覆盖公式与推论。

## C　机器学习，需先核对陈述

Pleiss 等，[NeurIPS 2017 正式版](https://papers.nips.cc/paper_files/paper/2017/file/b8b9c74ac526fffbeb2d39ab038d1cd7-Paper.pdf) 式 (2)、Theorem 1，[附录 S5.1](https://arxiv.org/pdf/1709.02012)。令 x,y 为广义假阳性、假阴性率。校准给出 (1−μ)x=μy。取 g=x+y，g′=(2−μ)x+(1−μ)y。两者之差在校准时恒为零。

两组各三人，分别一人、两人为正例。各组恒报本组 μ，故校准且 (x,y)=(μ,1−μ)，两个成本都等于 1，分类并不完美。若两组都恒报 1/2，则 g 均为 1，g′ 分别为 7/6、5/6，故在全体分类器上两约束确实不同。已用 Python Fraction 核算。若 distinct 限于校准后的可行域，此例不满足前提。尚需查勘误和后续文献，不宣称新反例。

可证的版本：对每组令 λ=aμ+b(1−μ)，第二套成本对应 λ′。校准后 (x,y)=t(μ,1−μ)，若 λ₁λ′₂ ≠ λ₂λ′₁，则两条等成本式迫使 t₁=t₂=0。代数层约半个会话，含有限样本校准定义和反例约 1–2 个会话。

B、C 搜 Chouldechova、predictive parity、equalized odds、On Fairness and Calibration 及 Lean 相关词。发现[相邻的校准与排序项目](https://github.com/rcprati/discrimination-calibration-ranking)，暂未定位到上述具体命题。