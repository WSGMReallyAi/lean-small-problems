# 全组件数等号、实际需求的同步换包与系数界

[Teh 多人问题](https://arxiv.org/abs/2607.23367v1) · [原定义](../LeanSmallProblems/FairMany.lean) · [此前严格界](fair-ceiling.md) · [共同命中集](fair-latch.md) · [总定理](../LeanSmallProblems/FairLeafBoundary.lean) · [双系数](../LeanSmallProblems/FairLeafFinal.lean) · [公理检查](../scripts/fair/CheckLeaf.lean)

人数 $n\ge1$，物品数 $m$，预算 $k\ge1$，均有限。每人的效用取值于线性序，对真包含严格递增，可各不相同，不可比的包允许并列。要求同一份完整分配全局 PO，且每个目标包各有一个至多删 $k$ 件后对全部观察者安全的剩余包。实际分配仍保留删去的物品。PO 与一切可行部分分配比较。

## 可代入的阈值

令 $H_i$ 表示一个效用下限。要求该向量能共同达到，比空包严格好，且只要其余人仍能同时达标，留给 $i$ 的任意 $k+1$ 件就能使 $i$ 达标。对每个人选整数 $p_i\ge0$，使得
$$
\forall X\text{ 可行且全员达标},\qquad |X_i|\ge 1+p_i.
$$
写 $P=\sum_i p_i$。有如下**充分条件**，见 [Paid.solve](../LeanSmallProblems/FairLeafBoundary.lean)
$$
\boxed{\quad m<n+k+P+\mathbf 1_{\{P\le k\}}\quad}.
$$
等号 $m=n+k+P$ 在 $m\le n+2k$ 内彻底纳入。允许所有人同时有正费用，也允许部分人只需单件。个人最小件数可能来自不同分配。仅使用每份达标分配必须遵守的下界，不把最小值拼成同一份分配。

**直接用原始估值的版本**。包 $B$ 对 $i$ 达标表示它不差于某个 $k+1$ 件包，等价于不差于最差的该大小包。有解时不需要事先获得任何达标分配。反设无解，[Binding](../LeanSmallProblems/FairCeilingTest.lean) 给出可共同达到的更高或相同的下限，保留上述每人的保底，用这些更高下限的分配也一定满足件数不等式。若根本没有全员达标分配，反设已矛盾。见 [Billable.threshold、twice_bill、separate_minima](../LeanSmallProblems/FairLeafFinal.lean)。因而在 $m=n+k+d,\ 0\le d\le k$ 时，无解迫使
$$
\sum_i\big(\min_{X\text{ 同时达标}}|X_i|-1\big)<d.
$$
各人的最小值既是下界，又分别有可行分配见证。$d=k$ 时右边也是严格不等号。

若 $m\le an+bk$，取整只作用于总和，充分条件为
$$
(a-1)n+(b-1)k<P+\mathbf1_{\{P\le k\}}.
$$
这是一组由估值与联合约束给出的半平面，不能直接作为对一切估值的系数域。例如 $n=k=5,m=15$，如果每个全员达标的分配中每人至少用两件，便满足新界。此前全员正费用的严格判据只到 14 件。放宽到任意严格递增偏好时，$P$ 可能为零。

### 怎样判定用量下界

[hall_bill_iff](../LeanSmallProblems/FairLeafHall.lean) 和已有的 [Domain.cards](../LeanSmallProblems/FairDomainHall.lean) 将上面的联合条件等价改写成共同需求的 Hall 检查。对任意大小向量 $d_i$，若存在 $d_j\le p_j$，给每个人选一个包含极大的池 $U_i$，其中任取 $d_i$ 件都能让他达标，且池子至少有这么多件。每种选法都必须有一个群体 $T$ 使
$$
\left|\bigcup_{i\in T}U_i\right|<\sum_{i\in T}d_i.
$$
池子在各个群体检验中固定。若没有合适的池，此向量本就做不到。此充要判据适用于给定的费用向量，未把它当作公平 PO 的必要条件，也没有多项式时间结论。

## 为什么临界点也能换包

**真实需求也得付费**。在达标的 $X$ 中，若 $q$ 严格想要目标 $i$ 的剩余包 $A$，$|A|=|X_i|-k$，给 $q$ 该包，给 $i$ 剩下的 $k$ 件和原 $X_q$。其他人原地不动。$i$ 至少有 $k+1$ 件，全员仍达标，故 $|A|\ge 1+p_q$。这允许某些很小的包单独可达标，但没法和其他人的要求共存。[Paid.claim](../LeanSmallProblems/FairLeafPaid.lean)

**先定便宜组** $S=\arg\min_i p_i$。只提高 $S$ 的下限，保留所有人的共同可行性。在此基础上先将 $S$ 做到 PO，再达成全局 PO。组外若失败，最多有 $k+1$ 件。否则缩小到 $k+1$ 件后还可给组内一人多一件。实际需求者无法在组内，否则上面的交换保住组内其余人的效用而严格改善他。也无法在组外，因为那里 $p_q>0$。因此失败主人在 $S$，其包至少 $k+1+p_i$ 件。总量界迫使所有不等式取等，每个非主人恰拿 $1+p_j$ 件，所有实际需求者也在 $S$。这对每次提高下限后的分配都成立。[Paid.inside](../LeanSmallProblems/FairLeafOutside.lean)、[Paid.fit](../LeanSmallProblems/FairLeafMatch.lean)、[Paid.plane](../LeanSmallProblems/FairLeafPlane.lean)

**先允许一人超额**。把 $1+p_j$ 当作各人的件数上限，仅用于中间分配。第一份失败分配说明只放宽一位 $q\in S$ 的上限就能全员达标。取此约束下 $S\setminus\{q\}$ 的极大点 $W$，再按上段取一份提高便宜组下限后的失败分配 $X$，主人记为 $i$。若还不存在全部遵守上限的分配，则从 $i$ 出发，按 $W_j\cap X_l\ne\varnothing$ 的边 $j\to l$ 必然能到 $q$。否则可达组用 $W$，其余人用 $X$，已全部合规。若 $i\ne q$，禁止到 $q$ 后，组内至少有一件旧物品通向被禁止的人。所以除了组内每个非起点必须收到的一件，还要额外计一件。由此，目标包中会撞到该组旧物品的件数至多 $P-p_q\le k$，即使 $p_q=0$ 也够用。[reach、hold](../LeanSmallProblems/FairLeafHold.lean)、[cut](../LeanSmallProblems/FairLeafCost.lean)

从避开旧物品的部分取满剩余件数，必有实际需求者。若 $i=q$ 则直接取剩余包。先将它暂放在 $q$ 处。若恰是 $q$ 想要，所有人已合规。否则给实际需求者，把余物全补给 $q$。其余人至多共用 $n-1+P-p_q$ 件，$q$ 至少可拿 $k+1$ 件。此时有人严格改善而其余受优化者不降，与极大性矛盾。[Best.restore](../LeanSmallProblems/FairLeafOmit.lean)

**全部达标且全部合规后的两种情况**

1. 便宜组只需单件。在便宜组全为单件、其余人可用任意多件的条件下，把该组同时做到极大。再取前述失败行，除主人外组内全是单件，组外至少两件。用原有单件路径的 endpoint、shift、restore 找到一份便宜组均为单件且能空出主人某一件的支付。极大性保证便宜组无人想要这一件。组外人也不会实际想要，因为这种需求可兑现，而他们至少需两件。这就给出共同安全的剩余包。[bench_end](../LeanSmallProblems/FairLeafPriority.lean)、[Paid.ones](../LeanSmallProblems/FairLeafOne.lean)
2. 便宜组每人至少两件。全合规向量中把该组效用做到极大，取上述新失败行。利用下面的联合换包可给至少一人其实际想要的剩余包。其他人的包取旧分配或新分配，主人保留旧包。各人的件数不超上限，组内效用帕累托改善，仍矛盾。更一般的 [avoid_bursts](../LeanSmallProblems/FairLeafTrap.lean) 不要求这些上限来自件数下界，甚至不要求失败分配 PO。固定一份起点后同时排除一整类组内改善。[guard_bursts](../LeanSmallProblems/FairLeafGuard.lean) 保留组外下限。

### 在同一个换手图中取一环

固定旧分配 $W$、失败行 $X$ 和目标 $i$。让 $D(T)$ 表示禁过 $T$ 后的可达组，起点为 $i$。令
$$
J(T)=X_i\cap\bigcup_{l\in D(T)}W_l,\qquad R_q=J(\varnothing)\setminus J(\{q\}).
$$
$R_q$ 不含一开始就能用的物品。任意两个 $R_q$ 嵌套或不交。若禁止一人后另一人不可达，同时禁掉两人不再缩小可达组。若彼此仍可达，两次可达集的并集是整个原可达集。旧分配可行，故两次丢掉的目标物品不交。[nested_or_disjoint](../LeanSmallProblems/FairLeafCuts.lean)

记 $s=|X_i|-k$。只要每个实际需求者的 $R_q$ 至少有 $s$ 件，就在每个 $R_q$ 里选包含极小的需求者释放集。相等的释放集统一选同一个 $s$ 件子包和同一个实际需求者，不等的极小集不交。由此得到有限集合上的有向环。环上选出的包两两不交，集体禁过环上人后仍全部可用。将各包交给环上的需求者，$D(T)$ 用旧包，其他人用新包。[stock_cycle](../LeanSmallProblems/FairLeafLaminar.lean)、[jointly_released](../LeanSmallProblems/FairLeafJoint.lean)

若旧分配人人非空，合计使用至多 $n+k$ 件，且每个实际需求者原有至少 $\max(2,s)$ 件，则总能联合换包。只要一次换包能成即完成。否则由[阻挡等号](fair-balance.md)得到 $|J(\varnothing)|=k+1$，可达组外都是旧单件。每位需求者都可达，禁过他后额外损失至少一条通向他的边，加上他的旧包在组外节省的件数，得 $|R_q|\ge |W_q|$。[release_size](../LeanSmallProblems/FairLeafSize.lean)、[jointly_count](../LeanSmallProblems/FairLeafExchange.lean)。全程没有假设次模性，也没有把分别存在的改善当作联合改善。

## 复盘、文献与核验

* 单次交换仍会遇到全部受阻的树形等号。释放集方法在一般有向图上也能构造一环。另一条路线从件数上限的一人放宽出发，处理了共同最小值无法直接假设的障碍。第三条路线将件数下界放回共同达标的可行域，用 [claim_pool](../LeanSmallProblems/FairLatchPool.lean) 兑现实际需求，把上面两步接回全局 PO。由此封闭原有全员费用等号。对所有估值的纯人数、物品、预算保证仍未因此提高。
* 尚缺 $P<d$。若多人争少数达标单件，个人最低用量会漏掉竞争导致的额外用量。候选是按物品计权的联合下界，例如每个可单独达标的物品再计一份。仅凭总权重取等不能把谁拿单件固定下来。下一步检验这类分配能否在同一组下限下重组，尤其检查未进入可达组的单件需求者。
* 查对 [Frank 与 Suksompong](https://arxiv.org/abs/2609.15358) 的固定件数向量、逐步保留公平性重配置。这里允许中间点为部分分配，不需要逐次保留公平。另查 [Cui 等](https://arxiv.org/abs/2612.20620) 的一般单调 EFX 数量界及 [Chandramouleeswaran 与 Nimbhorkar](https://arxiv.org/abs/2607.18220) 等的次模近似 EF1 和 PO，不直接给出本题带全局 PO 的全员件数等号。单点禁止的嵌套规律与经典有向图支配树一致，可参见 [Lengauer–Tarjan](https://doi.org/10.1145/357062.357071)。这里直接证明集合关系，将其用于需求环和同时可行性。未据检索断言首创。

Lean 提交 959e9c4。278 个公平分配入口定向构建和联合导入通过，56 项新增检查和此前 1577 项回归无非标准公理。Lean MCP 用于诊断与核验，其中包括 avoid_bursts、Paid.solve、affine_bill、separate_minima。未做全仓构建、独立 AI 复核、人工核对或存档。
