# 跨学科选题第二轮

按 arXiv PDF 查陈述，按编号、标题和领域词搭配 Lean、GitHub 检索，另查本地 Mathlib 源码。下列均为选题评估，未编译外部仓库，未找到不等于不存在。工作量为目标片段的粗估 Lean 行数，不含全篇。前三项均可不枚举。

## A　公平分配（首选）

[Teh v1](https://arxiv.org/abs/2607.23367v1)，先做 Lemma 4.3 四格交叉相交判据（约 150–350 行），再接 Lemma 4.2 与 Theorem 4.4（合计约 400–900 行）。两人、至多七件物品、估值严格递增即可同时保证 EF1 与帕累托最优。可用 Finset 的补集、交集、基数和已核到的 Finset.exists_max_image。用一方拿到的子集参数化整个分配。[fair-division-lean](https://github.com/sjxer723/fair-division-lean) 已做消圈和轮流选取的 EF1，概念部分重合，未查到同一阈值定理。原文八件物品表格若逐项验证会涉及有限检查，本轮未做。另推导了[一般删除预算的双向界](efk-threshold.md)，含无枚举反例，整体估计 1000–2200 行。

文末两个后续问题为三人估值都严格递增时判定是否仍 NP-hard，以及至少三人时首次不相容的最小物品数。暂未查到解决。前者须先固定估值编码及归约模型，后者可对 Fin n 个代理和 Fin m 件物品定义存在严格单调估值使所有分配违反公平或 PO，再证明 m 最小。原文提到的 Open Problem 3.4 已由本文回答。

## B　同步自动机中的线性代数

[Szykuła](https://arxiv.org/abs/2608.24245) Lemma 19、21。先证非零二元向量的有限集 X 满足 |X|+1 ≤ 2^d，d 为实线性张成空间维数，蕴含原文对数界。限制坐标泛函到张成空间，因能分离点而张成对偶，用 exists_linearIndependent 抽取 d 个基坐标，投影对 X∪{0} 单射。此为经典立方体截面思路，不主张新颖。约 250–550 行。再用不交的二进制大小块与最后一个余块实现权重 1 至 k，配合加强界得到最小维数，另约 400–900 行。取 1≤k≤n。[CernyAutomata](https://github.com/mathdiscoveries/cerny-synchronizing-automata) 与 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/CernyConjecture.lean) 有相关自动机工作，未查到这组引理的直接形式化。

综述有多项开放题。重点保留 Conjecture 8，按图定义 Fin (3*k+6) 上两个转移，证明存在同步词且压缩指定状态与某个其他状态的最短长度为 4*(k+2)，给定词达到。原文称已检查 n≤21，非本轮验证。Open Problem 22 问迭代构词中初始子空间维数的紧上界，需先固定迭代选择规则，再对可达序列的 finrank 取界。两题暂未查到后续解答，立方体引理本身不能解决后者。其余主题包括 Černý、避开状态、子集压缩、算法时间与随机阈值（1、2、4–6、9、11–13、16–17），未逐题查后续状态。

## C　化学图论（短题）

[New improved lower bounds for Zagreb indices of graphs v1](https://arxiv.org/abs/2508.14678v1) Lemma 1、Corollary 1。剔除不同下标 j,k，余项均值为 u，则平方和恰为 xⱼ²+xₖ²+(n−2)u² 加余项离均差平方和。展开即式 (7)，等号恰在余项全相等时成立。保留下标以免去重。代入顶点度数，用 SimpleGraph.sum_degrees_eq_twice_card_edges 得第一 Zagreb 指数下界。合计约 180–400 行。[已有 Lean 工作](https://github.com/adnanrh/experiment-004-zagreb-indices) 比较归一化第一和第二指数，定义重合，未查到同一结果。未见明确开放题。

Theorem 2 式 (22) 的 j≠k≠ℓ 应写成两两不同。若只解作相邻不等，星图 K₁,₃ 取 α=1、j=ℓ 为中心、k 为叶，左边 12，右边 9+3+2+6=20。原证明在删去 ℓ 后选两个下标，支持两两不同的意图。此为记号风险，不据此断定作者预期的结论错误。

## 暂缓　量子信息

[子熵与线性熵间隙比较](https://arxiv.org/abs/2611.35714v1) Lemma 3.1 的常数 1/3 很吸引人，但附录 B 涉及区间覆盖，致谢明确提到 Lean 验证，未核实全篇覆盖。[lean-subentropy](https://github.com/ispnp/lean-subentropy) 对应另一篇论文的 Theorem 22，不能据此算作本篇已完成。预计重做附录需数千行以上及有限证书核验，未开展。正文所述次可加性历史问题已有相关解答。
