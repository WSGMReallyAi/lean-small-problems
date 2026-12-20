# 多来源转移的联合可行域与最小删除预算

[偏好定义](fair-shared.md) · [单来源结论](fair-share-range.md) · [一般阈值问题](fair-join.md) · [Lean 复验脚本](../scripts/fair/CheckFlow.lean)

后续的[多件可替代共用品](fair-pool.md)给出不限路线时的全预算分类，并独立证明一般需求上限下的局部 PO 检验紧界。下文仍讨论共用一件、指定中央物品转移的情形。

## 研究范围

沿用前一轮的偏好族。正整数 $k$ 决定偏好。每个组 $i$ 有两名成员、$N=4k+3$ 件专属物品 $M_i$，其中两个标记块各有 $k+1$ 件，其余 $C=2k+1$ 件为中央物品。$g$ 个组共用一件 $z$。故 $n=2g$、$m=gN+1$。组数可为任意有限正整数。

本轮允许任意多个组同时转出中央物品。标记块留在本组，$z$ 在指定组 $a$ 的 $+$ 成员手中。组内可以自由分配其他物品。三个层次的要求如下。

- 规定每件中央物品到哪个组，等价于先固定各组的物品集合 $U_i$，它们构成完整划分。
- 只规定非负整数矩阵 $q$。其中 $q_{ij}$ 为 $i$ 组的中央物品中交给 $j$ 组的件数，含对角线上的留存量。
- 只规定每组的转出、接收总数 $r_i,v_i$。可以自由选择具体路线。

在每种要求下，都要找到同一个完整分配满足指定值、公平及帕累托最优（PO）。**检验 PO 时允许任意可行对手分配**，包括改变路线、移出标记块、改变 $z$ 持有人、剩下部分物品的分配。

实际删除预算记为 $\ell$，取 $0\le\ell\le k$。每个被比较的包对任意至多 $b$ 名观察者共用一次删除，$b\ge1$。允许按观察者集合选删除。结论的正向构造进一步保证同一删除适用于全部观察者。$\ell=0$ 就是完全无嫉妒。

## 可直接使用的判据

给定矩阵时先检查每行和为 $C$。取

$$
r_i=C-q_{ii},\qquad v_i=\sum_j q_{ji}-q_{ii},\qquad t=r_a.
$$

给定逐件去向时先数出同样的矩阵。只给总数时，直接使用非负整数 $r_i,v_i$。三种输入都要求

$$
\sum_i r_i=\sum_i v_i,\quad r_i\le C,\quad t\ge2,\quad
r_i v_i=0,\quad v_i<t\qquad(\forall i).
$$

前两项在已合法指定去向或矩阵时自动成立。记

$$
d_{k,t}(r)=
\begin{cases}
0 & r\le1,\\
\mathbf 1_{\{r=2\}} & r\ge2,\quad 2t+r\ge 2k+3,\\
r+1 & r\ge2,\quad 2t+r<2k+3.
\end{cases}
\qquad L=\max_{i\ne a} d_{k,t}(r_i).
$$

空集上的最大值取零。**上述条件加上 $L\le\ell$ 是充要条件。** 若基础条件成立且 $L\le k$，$L$ 就是最小预算，同一分配可以在所有更大预算下继续使用。若 $L>k$ 或基础条件失败，则整段 $[0,k]$ 内无解。这里没有把无解外推到 $\ell>k$。

这说明哪些信息可以舍去。路线决定物品交给谁，判断可行性只需要收支总数。一旦基础条件成立，最小预算只依赖 $k,t$ 和其他组的转出数，接收量的具体分布不再影响预算。同一个 $r_i$ 的组数也不会改变最大值。观察者人数 $b$ 不改变可行域。同一对收支总数的任意合法矩阵和逐件去向具有相同答案。

例如，只有 $a$ 转出时，$L=0$。每个接收量小于 $t$ 恰好要求至少两个接收组，恢复[单来源判据](fair-share-range.md)。若有另一组恰好转出两件，完全无嫉妒一定失败。此组所需预算在 $t\ge k+1$ 时为一件，在 $t\le k$ 时为三件，仍须核对预算范围和其他组的要求。

## 为什么这些条件必要

1. **不能同时转出和接收。** 如果本组有一件专属物品 $x$ 在外，又有人持有普通外来物品 $y$，可以用 $x$ 替换 $y$。该成员的专属物品严格增加。其他人保住各自在意的物品和原件数即可，余下物品可以重新填补。下节的补足引理说明这能同时做到。这里仅用 PO。
2. **接收上限。** 普通 EFk 已排除最高等级 5，且 $a$ 必须缺少专属物品。由第一步，$a$ 有 $N+1-t$ 件。它拿回全部专属物品并让出 $z$ 时能改善。另一组用自己的全部专属物品和 $z$ 也能改善。若两组原有总数至少 $2N+1$，补足其他组后即为帕累托改善。故每个接收组都有 $v_i<t$。至少有一组接收，推出 $t\ge2$。
3. **另一个来源组。** 设其转出 $r\ge2$ 件，留下 $s=N-r$ 件。若 $\ell\le r$，较大包的持有人不能达到 4 级。否则该包至少 $2k+2$ 件，删去 $\ell$ 件后仍比另一包大，另一人必须达到正等级。此人至多有 $2k$ 件，只能持有自己的完整标记块，这会使前一人达不到 4 级的计数门槛。于是较大包等级低于 3，较小包至多 1 级。把 $z$ 给较大包的持有人，并给他自己的标记块。另一人拿自己的标记块，补到原件数与 $k+1$ 的较大值。若较小包有 $p$ 件，此方案只需 $k+2+\max(k+1,p)$ 件。与 $a$ 让出 $z$ 的方案合用，PO 要求
   $$(N+1-t)+s<N+k+2+\max(k+1,p).$$
   用 $2p\le s$ 和 $t\ge2$ 得 $s\le2(k+t)$，即 $2t+r\ge2k+3$。因此这个不等式失败时至少要删 $r+1$ 件。
4. **零预算的额外限制。** 在 $r\ge2$ 且完全无嫉妒时，两人都至多 1 级，且各有至少 $k+1$ 件。按原件数重新分发，让两人都拿到自己的标记块，PO 迫使原来已都达到 1 级。此时谁拿到 $2k+1$ 件，搭档看他的包就至少有 2 级，故两人都至多 $2k$ 件，排除 $r=2$。

## 构造与充分性

$a$ 组和保有全部专属物品的组沿用[上轮分法](fair-share-range.md#构造和-po-证明)。额外来源组有以下选择。

| 条件 | 分法与删除 |
| --- | --- |
| $r=1$ | 互拿对方的标记块，各补到 $2k+1$ 件，等级 2、2。 |
| $r\ge2$ 且 $2t+r\ge2k+3$ | 各拿自己的标记块，均分余下物品，件数差至多一。两人均为 1 级。只有 $r=2$ 时需要从较大包删一件。 |
| $r\ge2$ 且 $\ell\ge r+1$ | 互拿对方的标记块，分成 $2k+2$ 与 $2k+1-r$ 件，等级 4、0。从大包删 $r+1$ 件，至少删掉标记块里一件。两包同样大，搭档在删后只看到 0 级。 |

其他组的包只可能含本组的中央物品，在本组看来等级为零。最后一行中等级为零的人仍有 $2k+1-r>r$ 件专属物品，足够压过任何外组的包。

对任意弱改善，每个非 $a$ 组要么不能减少件数且等量时无人严格变好，要么必须拿到 $z$，并且与 $a$ 合计所需件数严格超过两组原有总数。后一种情况至多出现一次，其他组也无法省下物品补偿它。前一种情况由总数守恒排除严格改善。这一步把多种组内等级统一在同一个 Guard 条件下。

从收支总数上升到矩阵时，把所有转出位置与接收位置作任意双射。因收支互斥，所得路线必定没有回到本组的外流。再加回对角留存数。由矩阵还原物品时，逐行把中央物品与该行指定的全部位置作双射。因此所有坐标可以联合实现。

## 更一般的 PO 判据

这一部分单独成立。允许任意有限组数、任意有限成员数、任意有限物品和不同的组大小。每人 $i$ 有一个关注集合 $K_i$。除严格包含时效用严格上升外，还要求

$$
B\cap K_i\subseteq D,\quad |B|\le |D|\quad\Longrightarrow\quad u_i(B)\le u_i(D).
$$

因此，集合外的物品可按件数替换。取一个集合包含所有同时被不同组关注的物品，记其大小为 $s$。对完整分配 $X$，以下检验与 PO 等价。

选至多 $s+1$ 组提出新包，其余人的提案仍为原包。每人只提交弱改善提案 $Y_i$。只要求各 $Y_i\cap K_i$ 两两不交。检验提案总件数不低于原总数，且相等时无人严格变好。所有这类检验都通过，恰好等价于 $X$ 帕累托最优。

这里的局部性限制的是**提出新需求的组数**。实现提案时允许为其他人调换不关注的物品。若要求其余人的实物原封不动，便不能直接套用这个结论。

- 必要性来自补足引理。先给每个人提案中关注的物品。总件数未超预算时，把剩余需求位置单射到未分配物品即可。若总量严格下降，额外添一件就得到严格改善。
- 充分性来自连通分解。把每件共用品从原持有组连到新持有组，未分配的共用品不连边。至多 $s$ 条边，所以每个连通部分至多 $s+1$ 组。在每部分内部改用新包，外部暂用原包，其关注物品不冲突。逐部分相加后不能有总节余，总数相等时也就不能有严格改善。
- 在本文偏好族取 $K_i=M_{\mathrm{组}(i)}\cup\{z\}$，只需检验至多两组。一般判据允许多件共用品，但上文的公平性与最小预算公式只用于一件共用品。

### 组数界的紧性（仅纸笔）

对任意 $s\ge1$，取编号 $0,\ldots,s$ 的单人组和物品 $x_1,\ldots,x_s$ 及两件无人特别关注的物品。初始让第 0 人拿两件普通物品，第 $i>0$ 人拿 $x_i$。每个人的效用都是总件数加一个奖励。第 0 人拿到 $x_1$ 奖励 2。第 $1\le i<s$ 人拿到 $x_i,x_{i+1}$ 中至少一件奖励 2。第 $s$ 人拿到 $x_s$ 奖励 1。关注集合恰为各自奖励涉及的物品。这些偏好满足上面的两个条件。

将 $x_i$ 全部移到前一人手中，两件普通物品给末人，第 0 人严格变好，其他人不变。另一方面，总数不超原量的弱改善提案中，正编号的人各至少要一件。若第 0 人没有 $x_1$，他至少要两件，故所有人件数和效用保持原状。若第 0 人获得 $x_1$，其他人合计至多多用一件。每个中间人丢掉奖励要用至少三件，故只能依次改拿下一件。最后一人也失去 $x_s$。于是所有 $s+1$ 组都须改变提案。这说明对上述一般模型不能把检验上限统一缩到 $s$ 组。这个紧性构造未计入 Lean 验证项。

## Lean 入口与核验

- [FairFlowFill](../LeanSmallProblems/FairFlowFill.lean)、[FairFlowComponent](../LeanSmallProblems/FairFlowComponent.lean)、[FairFlowTest](../LeanSmallProblems/FairFlowTest.lean) 给出补足、连通分解和 Flow.efficient_iff。
- [FairFlowMarket](../LeanSmallProblems/FairFlowMarket.lean)、[FairFlowExchange](../LeanSmallProblems/FairFlowExchange.lean) 证明 Family.two_tests、no_transit、exchange、pair_bound。
- [FairFlowWings](../LeanSmallProblems/FairFlowWings.lean)、[FairFlowBounds](../LeanSmallProblems/FairFlowBounds.lean)、[FairFlowBudget](../LeanSmallProblems/FairFlowBudget.lean) 证明必要性。Network 指定实物，ValidAt 使用池子大小表述不等式。
- [FairFlowCost](../LeanSmallProblems/FairFlowCost.lean)、[FairFlowPO](../LeanSmallProblems/FairFlowPO.lean)、[FairFlowPlan](../LeanSmallProblems/FairFlowPlan.lean)、[FairFlowRange](../LeanSmallProblems/FairFlowRange.lean) 给出 Guard、全局 PO、完全无嫉妒构造和 Network.exact_iff。
- [FairFlowMatrix](../LeanSmallProblems/FairFlowMatrix.lean)、[FairFlowRealize](../LeanSmallProblems/FairFlowRealize.lean) 在物品集合、矩阵和件数间转换。AllowedAt 使用对角和列和，Family.matrix_iff 对应零预算。
- [FairFlowTrim](../LeanSmallProblems/FairFlowTrim.lean)、[FairFlowRelax](../LeanSmallProblems/FairFlowRelax.lean)、[FairFlowJoint](../LeanSmallProblems/FairFlowJoint.lean) 实现统一删除，Network.joint_iff 和 Family.joint_iff 给出指定实物与指定矩阵的联合判据。
- [FairFlowMinimum](../LeanSmallProblems/FairFlowMinimum.lean) 的 Family.budget_iff 使用收支量和最小预算，Network.at_minimum 证明可固定同一分配。[FairFlowMargins](../LeanSmallProblems/FairFlowMargins.lean) 的 Family.margins_iff 处理只指定两组总数向量的要求。

已运行 Lean MCP 诊断、主定理验证、全仓 lake build 和 lake env lean scripts/fair/CheckFlow.lean。19 个新增模块的 73 个引理和定理只依赖 propext、Classical.choice、Quot.sound。原有 Erdos677.lean 警告与本文无关。未枚举，未做独立复核、人工核对或专项查重。

下一步可研究允许标记块跨组时，哪些信息必须保留。收支互斥和两组总量上界仍成立，原来的组内分法可能缺少必需的标记块。还可以研究多件共用品对公平性阈值的影响。一般严格递增偏好下的保证阈值仍开放。
