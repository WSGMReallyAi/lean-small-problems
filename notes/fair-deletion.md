# 一个顺序和一个集合函数能保留哪些公平性信息

[问题与来源](fair-source.md) · [旧检查族](fair-reserve.md) · [首次失败界的改进](fair-clone.md) · [Lean 公理检查](../scripts/fair/CheckDemand.lean)

[后续的多方案联合实现](fair-scene.md) 已刻画同一个 PO 效用向量下所有可达表，并把固定一张表的物品数要求压缩到各行宽度。

## 可以直接使用的表示

有限参与者集 $I$，有限物品集 $G$，效用在真包含下严格递增，值域可为任意线性序。固定可行分配 $X$。每次检查选目标 $j$、观察者集合 $S$ 和预算 $\ell$。同一次检查内的所有人共用一份删除集，不同检查之间允许另选。定义

$$
p_j(S)=\min\{|D|:D\subseteq X_j,\ \forall i\in S,\ u_i(X_j\setminus D)\le u_i(X_i)\}.
$$

删掉整个包总是可行。给定任何检查族 $\mathcal T$，全部通过恰好等于逐项有 $p_j(S)\le\ell$。[record、Records.tests、solves_iff](../LeanSmallProblems/FairDemandTable.lean) 还说明，固定偏好后若要判断是否存在解，须在**同一个**完整 PO 分配产生的表上满足全部检查。所有完整 PO 分配可达的表组成一个集合，按坐标取各自最小值会丢失联合约束。

若 $X$ 为全局帕累托最优（PO），令 $E_j=\{i:p_j(\{i\})>0\}$，即严格嫉妒 $j$ 的人。嫉妒边从 $i$ 指向 $j$。图无环，否则可以沿环轮换严格改善。把人按边方向排成顺序 $r$，从 0 编到 $n-1$。写 $L_j=\{i:r(i)<r(j)\}$。对非空集合 $A$，取末位 $a$ 记 $Q(A)=p_a(A)$，另记 $Q(\varnothing)=0$。则

$$
\boxed{p_j(S)=p_j(S\cap E_j)=Q\big(\{j\}\cup (S\cap L_j)\big).}
$$

因为没有嫉妒的人在删除后也不会嫉妒，且 $E_j\subseteq L_j$。顺序可按分配选择，选定后适用于所有检查。[Valid.reduce](../LeanSmallProblems/FairDemandSupport.lean) · [Valid.compress、packed_tests、prefix_iff、small_iff](../LeanSmallProblems/FairDemandOrder.lean) · [预算接口](../LeanSmallProblems/FairDemandRules.lean)

| 想判断的性质 | 需读取的量 |
|---|---|
| 普通 EFk | 所有两人集合的 $Q$ 值不超过 $k$ |
| 有向预算矩阵 $B_{ij}$ | 对 $r(i)<r(j)$ 检查 $Q(\{i,j\})\le B_{ij}$，其他方向自动通过 |
| 每次至多 $b$ 人共用删除集，预算 $k$ | 所有 $2\le \lvert A\rvert\le b+1$ 的 $Q(A)\le k$ |
| 全体统一删除，目标预算 $K_j$ | 每个前缀 $Q(L_j\cup\{j\})\le K_j$ |
| 全体统一删除，共同上限 $k$ | 非空市场只需比较最大前缀值与 $k$ |

用于最后一行时只需每个目标的一项，甚至无须排序。只看统一删除时也可以直接用 $p_j(I)$。这里减少的是所需信息，没有给出计算单项最小删除数或寻找 PO 分配的多项式时间算法。指定物品身份、不同删除成本、跨测试强制使用同一批实物、物品转移后的偏好不能直接由这份摘要恢复。

## 完整的联合取值条件

[Valid](../LeanSmallProblems/FairDemandTable.lean) 和 [possible_iff](../LeanSmallProblems/FairDemandRealize.lean) 证明，对任意有限 $I$，自然数表 $p$ 能在**同一**完整 PO 分配上同时实现，当且仅当下列条件成立。这里允许选择有限物品集，偏好甚至可以要求归一化、自然数值、严格递增、边际收益递减。

1. 对每个 $j$，有 $p_j(\{j\})=0$，按包含单调，且 $p_j(A\cup C)\le p_j(A)+p_j(C)$。
2. 每个非空参与者子集都有一人不嫉妒其中任何人，等价于上述图无环。

固定顺序后给出 $Q$，只需对用框中公式还原的各行检查第一条，第二条自动满足，见 [decode_iff](../LeanSmallProblems/FairDemandOrder.lean)。空集取零作为约定，解码不读空集。若给的是有限个约束的同时实现问题，可保留未指定表项作为待定自然数。

### 指定分配和件数时

[fixed_iff](../LeanSmallProblems/FairDemandFixed.lean) 给出额外的充要条件。对指定的完整分配 $X$，每个 $j,S$ 选一个见证 $K_j(S)\subseteq X_j$，大小恰为 $p_j(S)$。要求

$$
p_j\!\left(\bigcup_{K_j(S)\subseteq D} S\right)\le |D|\qquad(D\subseteq X_j).
$$

若 $X_i$ 为空，所有包含 $i$ 的 $S$ 还须有 $K_j(S)=X_j$。若只指定件数，取该件数的物品集，对分配和见证一起量化即可。这保留了一个有限集合存在性问题，尚未化成最小件数的闭式公式。

**证明要点。** 必要性取原分配上每组的一份最小见证。删掉 $D$ 会同时满足所有见证包含在 $D$ 中的组，空包持有人在任何非空余包面前都严格嫉妒。

反向构造对每名 $i$ 定义安全包 $Y$。对每个目标 $j$ 都能找到包含 $i$ 的一个 $S$，使 $K_j(S)$ 与 $Y$ 不交。安全性向下封闭。给不安全包等级 2，安全且包含 $X_i$ 的包等级 1，其他包等级 0，同级以件数打破平局。自己的包安全。对 $Y\subseteq X_j$，可接受性恰好等于安全性，空包条件保证这一点也适用于 $X_i=\varnothing$。取 $D=K_j(S)$ 给出预算上界，上式给出下界。

若某次弱改善中有人没有保全自己的原包，在这些人中选一位不嫉妒其中任何人的参与者。对圈内目标其单人见证为空，圈外人的原包都还在原主手中，因此此人得到的包安全且等级为 0，矛盾。若每个人都保全原包，完整性排除了严格改善。最后按序转为归一化自然数值边际递减效用。[安全性与见证](../LeanSmallProblems/FairDemandMasks.lean) · [效率与等序表示](../LeanSmallProblems/FairDemandFixed.lean)

**物品数可调时**，每个 $j$ 分到一个私人标记和两两不交的块，每个 $S$ 对应一块，大小为 $p_j(S)$。取块本身作见证，上式由有限次次可加性给出。该构造用 $n+\sum_{j,S}p_j(S)$ 件，不保证最省。

## 哪些检查可以删除

对所有上述完整 PO 分配，检查族 $\mathcal T$ 能推出另一条指定检查，当且仅当可以对同一目标按以下规则有限推导。[entails_iff](../LeanSmallProblems/FairDemandRules.lean) 允许任意检查族，物品数可变。

- 直接引用已给检查，或从目标本人零预算开始。
- 缩小观察者集合并允许增加预算。
- 两次检查的观察者集合取并，预算相加。

充分性来自行条件。若预算 $\ell$ 的目标推不出，把每个观察者集合能推出的最小预算截到 $\ell+1$，推不出任何预算也取 $\ell+1$。这一行满足行条件，其余行全部为零，图自动无环。联合实现定理给出通过全部前提但违反结论的反例。此处的蕴含要求保持同一分配，若允许更换分配或固定很小的件数，必要性不由本定理给出。

## 为什么不能只保留单人矩阵

[packed_bits](../LeanSmallProblems/FairDemandOrder.lean) 固定任何人员顺序，固定 $4n^2$ 件物品和同一份完整分配，固定嫉妒图为所有从前到后的边。对大小至少为二的所有子集任意指定一族 $\mathcal B$。可以同时选出一套上述严格递增、归一化、自然数值、边际递减偏好，使该分配为 PO，并使

$$
 Q(A)=n+|A|-1+\mathbf 1_{A\in\mathcal B}\qquad(|A|\ge2).
$$

Lean 的 packed_bits 直接陈述按 $n+|A|$ 读出每一位，具体值见 price 和 joint。于是固定顺序仍有 $2^n-n-1$ 个可独立写入的二元选择。这是按位计的信息下界，允许用大整数编码时不能解读为需要同样多个整数变量。若只要单个目标，[independent、read_bit](../LeanSmallProblems/FairDemandIndependent.lean) 仅用 $4n$ 件。若固定任意无环图，[all_bits](../LeanSmallProblems/FairDemandSupport.lean) 同时允许每个目标的每个非空 $S\subseteq E_j$ 独立变化。分配和图保持固定，偏好随整族选择变化。

例如按 $1,2,3$ 排序，两人集合的三项都取 4。只切换三人集合那一位，就可把统一删除的最小共同上限从 5 变为 6，而单人预算矩阵完全相同。

**编码。** 对一个目标，给非空观察者组 $S$ 的见证包括 $|S|$ 件成员物品和 $n$ 件标记，每人从两个标记中取一个表示是否在组内。若该组的位为 1，再加一件指定物品。若某删除集同时包含多个不同组的见证，它含有并集全部成员物品，并至少多包含一件标记，足够支付并集可能需要的额外一件。这证明重叠条件。各目标独立使用一套物品并限制到其嫉妒者，得到全图结论。[代码与计数](../LeanSmallProblems/FairDemandBits.lean) · [重叠检验](../LeanSmallProblems/FairDemandIndependent.lean)

## 边界与复验

以上刻画允许选择偏好来实现一份 PO 分配。原来的普遍保证要求给定任意偏好后仍存在合适 PO 分配。下一步需要约束同一偏好在不同 PO 分配间的可达表，尤其是所有前缀同时受限时的情形。一般首次失败阈值和人均极限的精确值仍待证明。

Lean 代码提交 49c7559。运行 `lake build`、`lake env lean scripts/fair/CheckDemand.lean` 和 `lake env lean scripts/fair/CheckClone.lean`。两份公理清单各 70、59 项，有重叠。未进行枚举、独立复核或本轮新颖性检索。
