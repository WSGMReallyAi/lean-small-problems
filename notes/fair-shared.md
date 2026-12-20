# 四人共用一件物品的反例与人均上界

[Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) · [统一删除 sEF1](https://arxiv.org/abs/1907.02583) · [两人精确阈值](efk-threshold.md) · [此前的反例拼接和人均极限](fair-join.md)

后续的[多组共用一件与接收向量](fair-share-range.md) 已证明，同一偏好构造直接增加到三组或更多组时，有完全无嫉妒且 PO 的分配。文末两组证明的适用范围由此得到精确分界。

**后续进展**　[个人认可集合](fair-access.md) 给出两人组模型对任意认可集合的正预算判据，并将一般问题的人均首次失败上界降至 $2k+3/2+k/(4k+1)$，适用于所有正整数 $k$。

**后续进展**　[任意多对共用一件](fair-reserve.md) 改变组内偏好后，将一般问题的首次失败上界降至 $g(4k+3)+1+(n\bmod 2)(3k+1)$，其中 $g=\lfloor n/2\rfloor$。人均极限上界为 $2k+3/2$。下文保留原构造的结果。

## 结论

固定 $k\ge1$，令 $B_k(n)$ 为统一 EFk 与全局帕累托最优（PO）首次不能普遍保证的物品数，$n\ge2$。物品不可分，分配完整，效用在真包含下严格递增，不可比的包允许同价，PO 还要排除不完整分配的改善。上一次得到人均极限 $\rho_k=\inf_{n\ge2}B_k(n)/n$。这次证明

$$
B_k(4)\le8k+7,\qquad
1\le\rho_k\le 2k+\frac74 < \frac{B_k(2)}{2}=2k+2.
$$

因此**两人不可能达到人均下确界**。四人是否达到、四人的首次失败件数是否恰为 $8k+7$，目前都不知道。

**更弱的普通 EFk 也有反例。** 对所有 $n\ge2$，只要

$$
m\ge \left\lfloor\frac n2\right\rfloor(4k+4)
 +(n\bmod 2)(3k+1)-\left\lfloor\frac n4\right\rfloor,
$$

就存在归一化、自然数值、严格递增、边际收益递减的效用组，使得没有完整分配同时满足普通 EFk 与 PO。普通 EFk 允许每个观察者针对同一目标包选择不同的删除集，因此同一反例也排除了统一 EFk 与 PO。这里不要求加性。公式对 $k=0$ 仍是充分条件，此时一件物品就足以构成反例。

| 人数 | $k=1$ 的反例件数上界 | $k=5$ 的反例件数上界 |
| --- | ---: | ---: |
| 2 | 8 | 24 |
| 4 | 15 | 47 |
| 8 | 30 | 94 |

每四个人比直接拼两人反例省一件。这也约束了**任意起点**，由次可加性有 $B_k(n+4)\le B_k(n)+8k+7$。所以从任意 $n\ge2$ 开始的连续两次加两人，至少有一次的增量严格小于 $B_k(2)$。以上关于极限和增量的记号都指统一 EFk。

## 两组人的偏好

每组两人，有本组专属的物品集合 $M$，共 $4k+3$ 件。组内两人分别标号为 $i,j$。在 $M$ 中给每人标记一块 $W_i,W_j$，各 $k+1$ 件且互不相交。另有一件 $z$ 由**两组共用**，总数为 $2(4k+3)+1$。专属只指效用构造，实际分配允许跨组持有。

记 $T_i=M\setminus W_i$，$c_i(A)=|A\cap T_i|$。对包 $A$，参与者 $i$ 取下表满足条件的最高等级。

| 等级 | 条件 |
| ---: | --- |
| 5 | $T_j\subseteq A$ |
| 4 | $c_i(A)\ge 2k+2$ |
| 3 | $\{z\}\cup W_i\subseteq A$ |
| 2 | $W_j\subseteq A$ 且 $c_i(A)\ge 2k+1$ |
| 1 | $W_i\subseteq A$ |
| 0 | 其他情形 |

等级相同时优先比较本组物品数，再比较整包件数。所有条件都向上封闭，字典序保证严格递增。最后一个比较项保证拿到外组物品也会严格变好。字典序本身只用来固定偏好，通过 [FairCover](../LeanSmallProblems/FairCover.lean) 的 cover_iff_dr 可另取边际收益递减的整数值见证。

## 两条局部引理

**公平排除等级 5。** 如果 $i$ 持有整个 $T_j$，则 $j$ 在 $T_j$ 中一件也没有，而且 $|T_j|=3k+2$。从 $i$ 的包任删至多 $k$ 件，仍至少留下 $2k+2$ 件 $T_j$ 物品，达到 $j$ 的等级 4。$j$ 自己达不到 4，也达不到 5，因为 $T_i,T_j$ 有 $2k+1$ 件公共物品。这违反普通 EFk。

**给一组完整的 $M$ 和 $z$，可以让双方严格改善。** 若双方都靠计数达到等级 4，合计至少需 $4k+4$ 件本组物品。若 $i$ 持有 $z$ 及 $W_i$，$j$ 既没有 $z$，又至多只能拿到 $T_j$ 的 $2k+1$ 件。故总有一人低于 3。给这个人 $W_i$ 和 $z$，给另一人 $T_i$，分别达到至少 3 和 5。改善后的分配只用于反驳 PO，无需公平。

**放弃 $z$ 的一组也能改善。** 假设这组未保有全部本组物品，持有 $z$ 的人为 $i$，搭档 $j$ 没有外组物品。收回全部 $M$ 后，仅用 $M$ 就可以使双方都不变差且至少一人严格变好。

1. 若一人等级为 0，给他自己的标记块，给搭档该块在 $M$ 中的补集，分别达到至少 1 和 5。
2. 否则双方至少为 1。由于缺少本组物品，两人的计数之和至多 $4k+2$。若一人计数达到 $2k+2$，另一人就不能达到等级 2 的计数要求，也不能持有自己的标记块，否则前者计数至多 $2k+1$。这与双方都至少为 1 矛盾。故 $i$ 低于 4，无 $z$ 的 $j$ 低于 3。
3. 给 $i$ 一份含 $W_j$ 的 $2k+2$ 件 $T_i$ 物品，给 $j$ 剩余 $2k+1$ 件。前者升至至少 4，后者拿到含 $W_i$ 的 $T_j$ 子集，至少为 2。
4. 若 $j$ 原来恰为 2，要检查同级比较。他原有整个 $W_i$，因此 $i$ 必靠等级 2 的条件达标，持有整个 $W_j$。双方计数都至少 $2k+1$，合计上限迫使两人计数恰好都为 $2k+1$。原来 $j$ 既没有外组物品，也没有 $W_j$ 或 $z$，所以新包在同级比较中也不会变差。

## 为什么可以收回跨组物品

若两组都有人持有对方的专属物品，交换这样的一对物品，会增加双方本组物品数，等级不降，故违反 PO。考虑持有 $z$ 的那一组。如果该组没有专属物品外流，仅改变这一组的分配就能让双方严格改善。若有外流，该组不持有任何外组物品，可以收回本组物品并放弃 $z$。另一组拿到自己的全部专属物品和 $z$ 后也能严格改善。两种情形都排除 PO。

这一论证使用了只有两组的事实。若增加更多组，一组流出的物品可能同时被多个组持有，现有证明不能保证一件 $z$ 足以补偿它们。

## 任意人数和共同删除的人数参数

[FairObservers](../LeanSmallProblems/FairObservers.lean) 的 Observers b k 要求对每个目标包、每个至多 $b$ 人的观察者集合，存在对该集合共用的至多 $k$ 件删除集。不同观察者集合可以选不同的删除集。$b=1$ 等价于普通 EFk，$b\ge n$ 等价于统一 EFk。投影时用观察者集合的像和删除集的原像，保持 $b$ 不变。

[FairMonotone](../LeanSmallProblems/FairMonotone.lean) 的 restrict_grouped、[FairJoin](../LeanSmallProblems/FairJoin.lean) 的 sum_grouped、[FairEntrant](../LeanSmallProblems/FairEntrant.lean) 的 entrant_grouped 将原来的证明推广到这个参数，其中新增一人的证明要求 $b\ge1$。原有统一 EFk 接口保留。

对 $b=1$，每四人用一次新构造，余下部分至多用一个两人反例和一次新增一人的构造。三人由两人加一人得到。投影的逆否命题使任意更大件数也存在反例。最后用 cover_iff_dr 在目标人数和件数上得到单个归一化整数值反例。由于连普通 EFk 都不能实现，这个效用组对所有 $b\ge1$ 同时有效。

## 证明入口与核验

- [FairSharedRank](../LeanSmallProblems/FairSharedRank.lean) 定义等级、同级排序并证明严格递增。
- [FairSharedPair](../LeanSmallProblems/FairSharedPair.lean) 的 fair_low、with_token、surrender 给出两条局部改善及其前提。
- [FairSharedMarket](../LeanSmallProblems/FairSharedMarket.lean) 的 impossible 合并两组并排除双向流动。
- [FairFourBound](../LeanSmallProblems/FairFourBound.lean) 的 four_bad、four_dr、density_four 和 two_not_minimal 给出具体四人反例、边际递减版本和严格的人均改进。
- [FairOrdinaryBound](../LeanSmallProblems/FairOrdinaryBound.lean) 的 Ordinary.counterexample、improved_supply、step_saving 和 two_step_gap 给出任意规模反例、统一 EFk 上界和增量限制。

Lean MCP 使用 lean_diagnostic_messages 检查局部证明，lean_verify 抽查 four_dr、density_four、Ordinary.counterexample 和 two_step_gap。另用 Lake 独立构建专题和全仓，对六个新增模块和三个修改模块中的 83 个定理与引理运行 #print axioms，仅用标准公理。专题无 sorry，仓库已有 Erdos677.lean 警告。未做实例枚举、独立复核、人工核对或本轮专项文献查重，不作优先权判断。

下一步可以尝试进一步降低反例的人均件数，或者证明对应的存在性下界。无条件 $k=5,\ m\le n+10$ 仍未解决。
