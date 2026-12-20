# 固定一套偏好后，哪些删除预算表可以共存

[问题来源](fair-source.md) · [单份分配的预算表](fair-deletion.md) · [首次失败界](fair-clone.md) · [Lean 公理清单](../scripts/fair/CheckScene.lean)

## 同一帕累托效用向量下的完整分类

固定有限参与者集 $I$，$n\ge2$。每件物品只归一人，分配完整。PO 排除任何可行分配带来的帕累托改善，包括不分完的竞争方案。对分配 $X$，$p^X_j(S)$ 是让 $S$ 中所有观察者同时不嫉妒目标 $j$ 所需的最少删除件数。同一次检查使用同一删除集。

称表 **合法**，若各行按包含单调，对并集次可加，$p_j(\{j\})=0$，且图 $i\to j\iff p_j(\{i\})>0$ 无环。这是[单份表的充要条件](fair-deletion.md)。

给定任意表集 $\mathcal P$。允许选择有限物品集、一套严格递增、归一化、自然数值、边际收益递减的偏好和一份完整 PO 分配 $X$。记

$$
\mathcal F(u,X)=\{p^Y:Y\text{ 可行且对每个 }i,\ u_i(Y_i)=u_i(X_i)\}.
$$

**[atPoint_iff](../LeanSmallProblems/FairSceneFiber.lean)**　能使 $\mathcal F(u,X)=\mathcal P$ 当且仅当 $\mathcal P$ 有限、非空且每一张表都合法。所有这样的 $Y$ 自动完整且为全局 PO。定理排除了该效用向量处出现额外的表。偏好可以随整族目标调整，选好后对所有表和全部检查保持固定。

**例子。** 两人时可以让同一套偏好在同一个 PO 效用向量处恰有两种统一需求 $(0,k)$ 和 $(k,0)$，$k>0$。两项分别能取到零，同时取零无法实现。因此压缩时必须保留联合可达的向量，逐项最小值不能回答存在性问题。

## 更一般的联合实现

[Menu](../LeanSmallProblems/FairSceneMenu.lean) 和 [joint_iff](../LeanSmallProblems/FairSceneJoint.lean) 允许一个任意指标集 $T$。每个 $t$ 指定一张表 $p^t$，还指定每个人对这些方案的排序分数 $w^t_i\in\mathbb N$。要求用同一个有限市场实现所有表和所有两两比较，包括平局。分数只表示顺序。还要求每份指定分配为 PO。充要条件如下。

1. 所有表合法。
2. 没有一个分数向量帕累托支配另一个。相等允许。
3. 不同的 $(p^t,w^t)$ 只有有限多个。无限指标可重复使用同一分配。

充分性还可以保证一个额外性质。任何可行的 $Y$，只要每个人至少达到自己在**某一份**指定分配里的效用，$Y$ 就一定是指定分配之一。各人可选不同参照。于是对任意个人参照指标 $a_i$ 和任意检查族 $\mathcal T$，存在满足保底条件的完整 PO 解等价于存在一个未被分数支配的 $t$，使

$$
 \forall i,\quad w^t_i\ge w^{a_i}_i,\qquad
 \forall (j,S,\ell)\in\mathcal T,\quad p^t_j(S)\le\ell .
$$

这里保底条件是 $u_i(Y_i)\ge u_i(X^{a_i}_i)$。当全部分数相同时，得到开头的完整分类。也允许指定存在支配关系的有限分数族，此时 [Menu.efficient_iff](../LeanSmallProblems/FairSceneMenu.lean) 恰好选出 PO 项。

### 构造如何排除混搭

设全部删除需求至多 $b$。每份分配中每人至少有 $2b+1$ 件，来自不同分配的任意两个包至少共享 $2b+1$ 件。故两人不可能分别拿到不同分配中的包且各自仅缺至多 $b$ 件。同一分配中的同一个包也不能由两人分别拿到这么多。

在每份分配中按[删除见证条件](fair-deletion.md)给每个目标和观察者组选择最小删除集。称一名参与者的包达到门槛，若包含某份指定分配中自己的整个包，或者某份指定分配中的目标包只缺至多 $b$ 件且缺失集没有覆盖任何包含本人的观察者组的见证。后一种情况只能指向本人严格嫉妒的目标。

[Frame.rigid](../LeanSmallProblems/FairSceneFrame.lean) 证明若所有人都达到门槛，交叠条件迫使他们都使用同一份分配。考虑未保全自己原包的所有人。其中有一人不嫉妒该集合中任何人，他也无法取得已保全原包者的包，矛盾。故整份分配被唯一确定。

[Frame.records](../LeanSmallProblems/FairSceneScore.lean) 把自己的各个指定包放在中档，按个人分数排序。未达到门槛的包为低档，其余达到门槛的包为高档，低档和高档各按件数排序。包含关系保证严格递增。在各指定包的子集上，与本人原包的比较恰好给出所需删除表。最后逐人做等序表示。

### 物品数与方案数

设 $c\ge1$ 且 $|T|\le2^c$。给每份分配选择不同的 $c$ 位二进制标签。对每位、每对有序参与者放 $s$ 件物品，按标签该位选择第一人或第二人。两份不同标签总有一位能给任意两个指定包贡献 $s$ 件共同物品。

- [layout](../LeanSmallProblems/FairSceneJoint.lean) 取 $s=2b+1$，另用每人 $2^n b$ 件容纳所有组的互不相交见证，总数 $cn^2(2b+1)+n2^n b$。先固定所有分配，再任选满足界的表和排序。
- [grid_exists、Grid.tables、Grid.vectors](../LeanSmallProblems/FairSceneGrid.lean) 让交叠物品兼作删除见证。只需 $cn^2s$ 件，条件为 $s>2b$ 且每行所需宽度至多 $cns$。只指定每个目标的统一需求时，每份向量有一个零坐标就足够，直接取 $s=2b+1$。
- [Menu.count](../LeanSmallProblems/FairSceneDistance.lean) 利用完整分配的归属函数证明不同的表与分数对至多 $n^m$ 个。因此固定人数和预算上限，随不同方案数增长，对数级供给的阶数不可普遍改进。此处允许不同的排序分数向量。固定 $n,b$ 时不同预算表本身只有有限多个。

### 对局部换物的限制

[isolated](../LeanSmallProblems/FairSceneDistance.lean) 对任意有零坐标的需求向量 $d$ 和任意自然数 $R$，同时给出同一市场里的完整 PO 分配 $A,B$。$A$ 的统一需求恰为 $d$，$B$ 完全无嫉妒，人人对二者同价。任何从 $A$ 出发、无人受损的不同可行分配 $Y$，都满足

$$
 \forall i,\qquad |A_i\setminus Y_i|>R .
$$

因而要求每一步都无人受损的局部改进法可能连第一步都走不了。市场规模随 $R$ 增长。这一结论未排除允许暂时损失、切换效用向量或直接重构的算法。

## 预算可行域的分类

给任意有限指标集 $J$ 和任意固定的读数函数 $\pi:p\mapsto\mathbb N^J$。从某个 PO 分配 $X$ 出发要求无人受损，所有可行预算为

$$
 U=\{d:\exists p\in\mathcal F(u,X),\ \pi(p)\le d\}.
$$

[region_iff](../LeanSmallProblems/FairSceneRegion.lean) 证明某个有限市场可实现给定 $U$ 当且仅当它非空、对增加预算封闭，且每个极小向量都是某张合法表的读数。极小向量由 Dickson 引理保证有限，任选各自的表后应用同点联合实现。两个常用特例见 [uniform_region、matrix_region](../LeanSmallProblems/FairSceneBudget.lean)。

| 检查 | 每个极小向量的精确条件 |
|---|---|
| 全体统一删除，预算按目标给定 | 至少一个坐标为零 |
| 有向矩阵，逐观察者和目标分别删除 | 由正项定义的有向图无环 |

## 固定物品数下的一张表

这一节允许选择偏好，只指定一份分配的表。对行函数 $f$，令 $w(f)$ 为容纳一族集合 $W(S)$ 的最小物品数，要求 $|W(S)|=f(S)$，并且对任何删除集 $D$ 都有

$$
 f\left(\bigcup_{W(S)\subseteq D} S\right)\le |D|.
$$

[fixed_width](../LeanSmallProblems/FairSceneWidth.lean) 把前一轮的见证条件压缩到每个目标一个数字。给定完整分配 $X$ 和合法表 $p$，写 $w_j=w(p_j)$、$d_{ij}=p_j(\{i\})$。可实现当且仅当每包至少 $w_j$ 件，而且每个空包持有人 $i$ 都有 $d_{ij}=|X_j|$ 对所有 $j$ 成立。宽度只依赖各自的行，一般行的求值仍涉及集合优化。

只指定总件数时，[table_supply、matrix_supply、uniform_supply](../LeanSmallProblems/FairSceneSpectrum.lean) 给出精确可行集。完整表要求合法。若只给矩阵，要求正项图无环，取 $w_j=\max_i d_{ij}$ 即可。[fixed_matrix](../LeanSmallProblems/FairSceneMatrix.lean) 证明所有组可以同时达到逐人成本的最大值。两种情况的件数判据相同，满足下面任意一条即可。

1. $m\ge\sum_j\max(1,w_j)$。
2. $m=\sum_j w_j$，且每个 $w_i=0$ 的观察者都对每个 $j$ 有 $d_{ij}=w_j$。

**只给精确统一删除需求向量** $a$ 时，判据简化为

$$
 (\exists j,\ a_j=0)\quad\land\quad
 \left(m=\sum_j a_j\quad\lor\quad m\ge\sum_j\max(1,a_j)\right).
$$

例如 $(0,0,3)$ 的可行总件数为 3 以及所有至少 5 的整数。只要有空包持有人，就必须删空每一个被比较的包。没有空包时两个零坐标也必须各占至少一件。这里指定的是精确需求，允许的删除上限和普遍保证随件数有不同的量词。

**[binary_width](../LeanSmallProblems/FairSceneBinary.lean)**　若 $f(I)\le2$，令 $P$ 为按包含极大的、需求恰为 1 的观察者组。则 $w(f)=\max(f(I),|P|)$。每个这样的组需要一件不同的见证物品，否则两组的并也只需一件。反向给每个极大组一件，其子组若需求为 1 就沿用，需求为 2 的组可任选两件，零需求取空集。次可加性保证加入零需求观察者不改变成本。

例如目标外有 $N$ 位观察者，取 $1\le r<N$。非目标观察者数为 0 时费用为 0，为 1 至 $r$ 时费用为 1，其余费用为 2。这一行满足行条件，极大组有 $\binom Nr$ 个。其他目标取零行即可保持无环。因此统一需求为 2，所需宽度仍可随人数指数增长。该例是公式的手算推论。

## 范围与复验

原问题给定任意偏好后，允许跨不同的 PO 效用向量寻找公平分配。上面给出的是同一个效用向量上的完整分类，以及多个指定效用向量的联合构造。构造可能还有其他 PO 效用向量。[后续的整个前沿分类](fair-atlas.md) 已处理所有 PO 分配、排序和预算表的联合约束，并证明任意两次失败的跨点改善定理。一般首次失败阈值和人均极限的精确值未定。

Lean 代码 355586b。复验用 [CheckScene](../scripts/fair/CheckScene.lean) 与 [CheckDemand](../scripts/fair/CheckDemand.lean)。全仓构建通过，原有 Erdos677.lean 第 64 行有 sorry 警告。新模块无占位证明。两份公理清单分别 76 项和 70 项，只有标准公理或无公理。未枚举，未独立复核或重新查重。
