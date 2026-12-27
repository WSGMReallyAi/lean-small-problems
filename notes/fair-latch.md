# 可共同命中的小包、单件换手与双系数界

[Teh 原问题](https://arxiv.org/abs/2607.23367v1) · [上一轮指定组的用量差](fair-launch.md) · [先前单件条件](fair-ceiling.md) · [主结论](../LeanSmallProblems/FairLatchFinal.lean) · [公理检查](../scripts/fair/CheckLatch.lean)
**后续进展**　[全组命中集等号与交换闭合类](fair-hot.md) 在 $m≤n+2k$ 内补齐全组等号。


有限非空人群 $I$ 与有限物品集 $G$，记 $n=|I|,m=|G|$。每人的估值随真包含严格增加，可以各不相同，不可比包可以同价。预算 $k\ge1$。求完整分配、全局 PO、每个目标包共用一个至多 $k$ 件的删除集，三者同时满足。下文的组是**事先指定**的，不要求偏好相同。

## 可以直接检验的界

称包 $B$ 对 $i$ 达标，若有某个 $k+1$ 件包 $A$ 满足 $u_i(A)\le u_i(B)$。等价于不低于个人最差的 $k+1$ 件包。若没有该大小的包，沿用存在量词定义。反设无解时，原来的 [Binding](../LeanSmallProblems/FairCeilingTest.lean) 保证有此大小的包，且所有人的标准可同时支付。

**任取真子组 $D\subsetneq I$、正整数 $b$ 和物品集 $U$**。若 $D$ 中每人每个至多 $b$ 件的达标包都与 $U$ 相交，则有以下充分条件
$$
\boxed{m\le n+k+b(|D|-|U|).}
$$
右端含等号。取 $b=1$ 时，$U$ 可取所有能单独让组内某人达标的物品 $N(D)$。即使组内每人均有达标单件，只要这些单件集中在很小的集合内，也可能适用。比如 $k=5,n=8,m=18$，若某六人的达标单件合起来只有一件，便有解。这里没有指定别人对这件物品的估值。

若 $m\le an+ck$，只要
$$
(a-1)n+(c-1)k < b(|D|-|U|)+1
$$
就够，严格号来自整数取整。代 $(a,c)=(1,2)$ 只需 $k\le b(|D|-|U|)$。为区分件数，本文暂用 $c$ 记问题中的第二个系数。界依赖估值。若人人只按件数计价，$b=1$ 时 $N(D)$ 为空。若每人都把同一批 $n$ 件物品各自排在某个 $k+1$ 件包之前，每个非空组都可能有 $|N(D)|\ge n$。这时单件条件给不出正增量。

证明见 [transversal、hall](../LeanSmallProblems/FairLatchHall.lean)、[affine_transversal、twice_transversal](../LeanSmallProblems/FairLatchFinal.lean)。这些都是充分条件，未由此得到未知首次失败件数的显式公式，也没有扩大只依赖 $n,k$ 的无条件范围。

### 带权版

可令 $c_0$ 为一件的基本价格，$w$ 为物品集上的非负整值函数，不交并时超可加。每位 $i\in D$ 选附加价 $p_i$，要求每个达标包都满足
$$
c_0+p_i\le c_0|B|+w(B).
$$
取 $0\le e\le c_0$，对每个组员要求 $e\le p_i$。无解必有
$$
 c_0m+w(G)\ge c_0(n+k)+\sum_{i\in D}p_i+e .
$$
全为整数，故取 $e=1$ 已可处理原式无 $e$ 时的等号。同比放大支持有理数。取 $c_0=1$、$p_i=b$、$w(B)=b|B\cap U|$、$e=1$ 即上一节。允许每个人的附加价不同，$w=0$ 时包括此前 [inclusive](../LeanSmallProblems/FairCeilingReserve.lean) 的个人件数下界。见 [payment_bound](../LeanSmallProblems/FairLatchPrice.lean) 和 [price_test](../LeanSmallProblems/FairLatchBill.lean)。

## 等号为何可取

无解时，[any_reserve](../LeanSmallProblems/FairLatchReserve.lean) 对每个真子组 $D$ 都给出一份部分分配，人人非空，$D$ 全员达标，空余至少 $k$ 件。有两种可能。

* 至少空余 $k+1$ 件。
* 某个 $q\in D$ 只拿单件，并有另一件**空余物品**也能单独让他达标。

第一种情形多出 $c_0$，第二种情形空余物品中多出至少 $p_q$。这就是带权式右端的 $e$。若每名组员都有组内单件匹配缺口证书，即组内能匹配全部认可单件且匹配能避开该人，第二种情形在最多空余 $k$ 时不可能，故必能空余 $k+1$ 件。见 [net_reserve](../LeanSmallProblems/FairLatchReserve.lean)，可用于最差包下限处的整个 [单件匹配缺口组](../LeanSmallProblems/FairSpaceCore.lean)，只要它是真子组。以前的 [reserve](../LeanSmallProblems/FairCeilingReserve.lean) 另要求每个受保护人把所有单件排在所有 $k+1$ 件包以下。这里没有这个要求。

### 换手证明

取 $S=I\setminus D$。对 $S$ 仅要求非空，对 $D$ 要求个人下限。下限不必全局最低，只要求其他人都达标时，任何可留给该人的 $k+1$ 件包都够。假定存在达标分配。以这些条件为约束，先取 $S$ 效用向量极大且全局 PO 的分配。将 $S$ 的下限提高到那里的实际效用，得到 $F$。满足 $F$ 就必然用光物品，且 $S$ 的效用逐人固定。再以 $F$ 为约束，优先改善没有单件匹配缺口的人，并取全局 PO，得到 $Y$。该步只固定效用，见 [freeze](../LeanSmallProblems/FairLatchFix.lean)。

* 若 $j\in D$ 失败，他恰拿 $k+1$ 件。若他有单件缺口，原 [Tight.guard](../LeanSmallProblems/FairCeilingPanel.lean) 说明任留一件都安全。否则从他出发，沿能让前一人达标的单件包换手，直到有一件 $a$ 来自一个多件包 $Y_i$。若该包主人也在 $D$，用 $Y_j\cup(Y_i\setminus\{a\})$ 的 $k+1$ 件就能还他，还能空出物品，违反用光。故 $i\in S$，可让他支配上述整个集合，大小为 $k+|Y_i|\ge k+2$，其余人仍满足 $F$。见 [Fixed.exit](../LeanSmallProblems/FairLatchExit.lean)。
* 若 $i\in S$ 失败，他自己有至少 $k+1$ 件。每名真正想要剩余包 $A$ 的 $q$ 都能改拿 $A$，于是可留给 $i$ 的包有 $k+|Y_q|$ 件，且 $q$ 严格改善。见 [claim_pool](../LeanSmallProblems/FairLatchPool.lean)。
* 两种情形都给 $i$ 留一件就能空出至少 $k$ 件。若最多空余 $k$ 件，组外失败被排除，失败的 $i\in S$ 必恰有 $k+1$ 件，实际嫉妒者每位都是单件持有人。更一般地，[boundary](../LeanSmallProblems/FairLatchEdge.lean) 适用于每个指定的投影前沿点，只须优先组中每人可支配的物品最多 $k+1$ 件。

假设最多空余 $k$ 件，且每份这样的分配都把 $N(D)$ 用尽。令 $U=G\setminus N(D)$。在每份这样的分配中，$S$ 每人只有一件，且必来自 $U$，否则换上一件空余物品即可。先在所有 $S$ 每人取 $U$ 中一件且 $D$ 达标的分配里极大化 $S$ 的单件效用，不再要求空余 $k$ 件。以上述最优单件价值为最低要求选取前述 $Y$，仍可在恢复时放宽一名组员到任意非空包。失败包 $Y_i$ 留任意一件都能恢复 $k$ 件空余。因此 $Y_i\subseteq U$，其余优先组员只拿 $U$ 中一件。

从 $i$ 出发沿优先组中的单件路径换手，这时按最优单件价值判准。先前的单件匹配保证有人能以 $U$ 中一件达标，且此件来自 $Y_i$ 或来自 $D$。否则路径上所有人都能用先前的单件向可达组内除 $i$ 外的人单射。若来自 $Y_i$，还能留一件空余。若来自 $D$，因来自 $U$，原持有人必有至少两件，于是取该包余下物品与 $Y_i$ 共至少 $k+2$ 件，给原持有人补 $k+1$ 件还能把 $Y_i$ 中指定的一件留下。空出的那件对 $D$ 不足以达标，对 $S$ 由最优单件选择也安全，矛盾。见 [Seat.path](../LeanSmallProblems/FairLatchPath.lean)、[return_stock](../LeanSmallProblems/FairLatchReturn.lean)、[Fence.solve](../LeanSmallProblems/FairLatchGuard.lean)、[OpenGroup.escape](../LeanSmallProblems/FairLatchEscape.lean)。

## 任意指定下限与整组用量

取任意非空 $S$，事先指定 $H$。组外支付正下限，每个 $k+1$ 件包都够达标。组内每个 $i$ 可以指定 $b_i$，只要求每个 $k+1$ 件包**包含**一个至多 $b_i$ 件的子包能达到 $H_i$。可以用空包作下限并取 $b_i=0$。若只要求可留给 $i$ 的包满足相应条件，另需起点可达且有足够空余，见 [Terms.layer](../LeanSmallProblems/FairLatchLayer.lean)。

若无解，任取 $|S|\le r$ 且每个 $b_i+r\le k+1$，可以同时取得以下结论。
1. 有一组中间下限 $X\ge H$，组外不变。全体达到 $H$、且 $S$ 严格超过 $X$ 时，最大空余 $s$ 满足 $r-|S|\le s<r$。要求改为全员达到 $X$ 时，最大空余至少 $r$、至多 $s+|S|$。
2. 放宽 $i\in S$ 至只要求达到 $H_i$，可空余至少 $k+1-b_i$ 件，$i$ 自己至多用 $b_i$ 件。即全组用量至少 $m-r+1$，少一项严格要求只需至多 $m-k-1+b_i$ 件。减小 $b_i$ 时要重新检查可支付子包条件。
3. 各行可同时按一组公共权重选择，比较时每行先以空余 $r$ 件为约束，再严格提升全组，取得全局 PO。行标记 $i$ 表示放宽 $i$ 可以恢复物品，未必是失败主人。若满足 $H$ 最多空余 $k+1-b_i$ 件，第 $i$ 行一定就是本人失败，恰拿 $k+1$ 件，实际需求者皆只拿单件。恢复时能保住本行其他组员的实际效用。不同的行允许使用不同的分配。

[common_layer](../LeanSmallProblems/FairLatchFinal.lean)、[Terms.select](../LeanSmallProblems/FairLatchSelect.lean)、[Layer.band、Layer.cost](../LeanSmallProblems/FairLatchGap.lean)、[Layer.actual](../LeanSmallProblems/FairLatchSharp.lean)。此前 [group_jump](../LeanSmallProblems/FairLaunchBand.lean) 是先由无解取出一组可恢复下限，能保持所有其他人的实际效用。本次允许在点选之前指定外部下限，恢复时对组外保到该下限。没有交换两组结论的量词。

## 复盘与下一个缺口

* 新界的证明链为可达下限、两次选择、整包转出、等号时受限制的单件链、带权计数。旧的逐人件数条件对每人有达标单件时不能收费，本次允许重复争用同一物品的任意多人，排除了一类实际估值。没有证明每一组估值都存在合适的真子组和命中集。
* 另一条路线是看 $D=I$ 时的等号。若 $m+|N(I)|=2n+k$，给达标单件权重 2，其余物品权重 1，人人达标至少权重 2。一个失败包若只有 $k+1$ 件则每件都是达标单件，所需权重超过 $k+2$。因此失败包必须恰有 $k+2$ 件，且全在 $N(I)$ 外，其余各人的支付权重恰为 2。可以尝试利用每个目标剩余的任意两件必有人想要，先改变低费用支付，再回到一个共同的 PO 点。难点在于不同的支付人可共用同一件候选物品。
* 还试推了把有限组结论直接用于无条件系数域。对无解实例每个真子组 $D$ 和每层 $b$ 都必须有 $b(|D|-|U|)<m-n-k$。这是同一估值下的一组必要不等式。分别取下界时，各组小包和命中集未必能协调。这一计数单独无法决定 $(1,2)$。下一轮优先检查全组等号和权重守恒能否避免这种协调假设。若不能，改从低费用包与实际需求组成的交换路径入手。
* 定向补查了单件匹配、外部下限及共同删除。对照 [Yamagata 与 Sumita](https://arxiv.org/abs/2608.16109) 的共同删除见证，比较查询中保留见证的做法有用，但见证本身不能保证全局 PO。[Cookson 与 Shah](https://arxiv.org/abs/2608.31121) 的拟阵约束归约假定加性，原题允许互补性，且这里的单件限制只用在取中间点。[Amanatidis 等](https://arxiv.org/abs/2612.02868) 的带惩罚福利目标用于加性估值的 EFkX 近似，不能把那里的近似比换成这里的统一 EFk 与 PO。未据检索断言首创。

Lean 提交 abfed18。277 个公平分配入口构建和联合导入通过。[新增 72 项](../scripts/fair/CheckLatch.lean)与此前 1505 项公理回归未见非标准公理。Lean MCP 抽查 Fixed.outside、Choice.exact、Fence.solve、transversal、hall、affine_transversal、common_layer 等。未做全仓构建、独立 AI 复核、人工核对或存档。
