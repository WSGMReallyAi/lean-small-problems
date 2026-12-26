# 固定总用量的帕累托前沿与跨层提升

[原问题](fair-weave.md) · [指定人群和共同选择](fair-domain.md) · [单空位结果](fair-cold.md) · [主定理](../LeanSmallProblems/FairReservePath.lean)

有限人群 $I\ne\varnothing$、有限物品 $G$，记其大小为 $n,m$。每人对包的效用随真包含严格递增，允许不可比的包同价。$k\ge1$，每个目标包只选一个共同删除集，PO 要与所有可行分配比较。这里只固定总共用掉多少件，个人的件数可以自由变化。无需先找到任何一组保证 $k+1$ 件足以达标的下限。

## 一个不预设最大空余的反例必要条件

称 $W$ 为第 $r$ 层前沿点（Stage），若人人非空，恰余 $r$ 件，在至少余 $r$ 件的分配中是帕累托最优。对每个 $0\le r\le m-n$ 都存在。以它自己的效用为共同下限，能达到的最大空余恰为 $r$，在这层最多同时严格超标零人。见 [exists_stage、Stage.level](../LeanSmallProblems/FairReserveStage.lean)。

**Retain.unique**　$m\le n+2k$。任取 $r>0$、第 $r$ 层前沿点 $W$、任何不降低 $W$ 各人效用的可行分配 $X$。则 $X$ 至多有一个目标包违反统一 EFk。无需假设 $X$ 已完整或 PO。

**Retain.start、event**　设 $m=n+k+d$，$0\le d\le k$。若原问题无解，任取 $d<r\le k+d$ 的上述 $W$，再任取支配它的全局 PO 完整分配 $X$。这样的 $X$ 总存在。有唯一失败目标 $i$、一位 $q\ne i$ 与一个剩余包 $A\subseteq X_i$ 满足
$$
|A|+k=|X_i|,\qquad u_q(A)>u_q(X_q).
$$
先定好 $i,q,A$，再任意指定人群 $T$ 和整数 $t\ge0$ 满足
$$
t+|T|+d\le r .
$$
存在同一个第 $t$ 层前沿点 $Y$，所有人至少达到 $W$ 的效用，$q$ 严格超过 $X_q$ 给他的实际效用，同时 $T$ 中每个人严格超过 $W$ 的效用。特别地 $r=k+d$ 时从每人一件出发，$t=k$ 时无额外名单，$t=0$ 时能附带任意至多 $k$ 人。这里的 $Y$ 可以依赖 $T,t$。未要求其余人均达到 $X$ 的效用。因而没有与 $X$ 的 PO 直接冲突。

**Retain.threshold**　反过来，固定 $W$，考察第 $r-d$ 层中达到 $W$ 下限的前沿点。如果存在一份可行分配在每个坐标上都达到该群点的个人最高值或更高，且不低于 $W$，则取它的任意全局 PO 改善即有解。这个检验只充分。即使人人只按件数计效用，从每人一件的 $W$ 出发，$m=n+2k$、$n\ge3$ 时每人单独的最高值都是 $k+1$，无法同时达到，而平均分配即可公平且 PO。

## 旧包、新包、指定包的精确拼接条件

[Plan、Split](../LeanSmallProblems/FairReservePatch.lean) 与 [obstruction](../LeanSmallProblems/FairReserveClosure.lean)。记 $W(S)=\bigcup_{j\in S}W_j$，对 $X,P$ 同样记。给定替换组 $T$ 和指定包 $P_j$。组外每人可以拿 $W_j$ 或 $X_j$。以下规则判定能否做到物品不重复。

1. 指定包内部先要不交。把组外新包碰到 $P(T)$ 的人都列入退回旧包的组 $D$。
2. 只要 $j\in D$ 且 $W_j$ 与组外人的 $X_l$ 相交，就把 $l$ 纳入 $D$。取满足规则的最小集合。
3. 成功当且仅当 $W(D)$ 与 $P(T)$ 不交。必须取旧包的人在任何拼法中都无法改用新包。反向只需让其余人保留新包。

若保持不低于 $W$ 且有人严格提升，则任一可行拼法都满足 [Stage.bill](../LeanSmallProblems/FairReserveBill.lean)
$$
|X(D\cup T)|+|\mathrm{Free}(X)| < |P(T)|+|W(D)|+r.
$$
这是两份分配其余部分相同带来的净件数限制。未假定一般的最大空余函数是次模的。

## 同一组人一次保护全部目标

[team、common](../LeanSmallProblems/FairReserveTeam.lean) 中 $T$ 改为指定的目标组。让同一组 $D\supseteq T$ 退回 $W$，其余人保留 $X$，得分配 $V$。可以使
$$
|X(T)\setminus\mathrm{Free}(V)|+n+r\le m+|T| .
$$

证明时，暂且去掉 $X(T)$ 的物品。每件其余物品若在两份分配里都有归属，就连接它的两位持有人。取与 $T$ 相交的所有连通分量组成 $D$。组内旧包与组外新包不相交。每个分量至少有顶点数减一条连边，所以 $W(D)$ 至少有 $|D|-|T|$ 件不在 $X(T)$ 中。$D$ 之外的旧包每人至少一件，又有 $r$ 件旧空余，便得上式。单目标版本见 [Block.count](../LeanSmallProblems/FairReserveCommon.lean)。

若 $X(T)$ 用完全部额外件数，即 $|X(T)|+n\ge m+|T|$，上式给出至少 $r$ 件空余，且全在 $X(T)$ 中。由 $W$ 的层内最优性，$V$ 效用与 $W$ 全部相等，确实只空余 $r$ 件，单独一件都不会被任何人严格想要。否则给此人这一件、取回他的非空包，仍余至少 $r$ 件却有严格改善。若共有两个失败目标，每个至少 $k+1$ 件，其他人至少一件。在 $m\le n+2k$ 时只能刚好两包各 $k+1$ 件并用尽额外件数。用刚才的结论，二者之一有一件可以留下，矛盾。见 [shift_all、unique](../LeanSmallProblems/FairReserveUnique.lean)。

## 真实需求与空余的精算

单目标 $|X_i|=k+s$。先取上面的 $V$，令 $B=X_i\cap\mathrm{Free}(V)$。则
$$
|B|\ge s+r-d-1 .
$$
$r\ge d+1$ 时可选任意 $s$ 件。若目标失败，其中每个 $s$ 件包 $A$ 都有实际需求者。对每位这样的 $q$，把 $A$ 给他并收回整份 $V_q$，其余不变，得 $Z$。由共同计数和第 $r$ 层最优性，
$$
|\mathrm{Free}(Z)|=|\mathrm{Free}(V)|+|V_q|-s,\qquad
r-d+|V_q|-1\le|\mathrm{Free}(Z)|<r .
$$
特别地，$1\le |V_q|\le d$。给任意指定的额外名单各加一件，保住 $q$ 的严格改善，再在至少空余 $t$ 件条件下取帕累托改善即可。更一般地，若指定人群 $S$ 从这些空余里分别取得不交的新包 $P_j$，每个人都严格超过实际所得，就有
$$
|\mathrm{Free}(V)|+|V(S)| < r+|P(S)|.
$$
见 [grant、toll、receive](../LeanSmallProblems/FairReserveGrant.lean) 和 [family、advance](../LeanSmallProblems/FairReserveStep.lean)。

这些结论只在支配同一 $W$ 的区域内约束每份分配。各目标统一删除判据仍须在同一份最终分配中满足。

## 核验和复盘

Lean a4f82fd，公平分配 270 个入口构建和联合导入通过。[新增 63 项](../scripts/fair/CheckRetain.lean)及 937 项回归公理检查通过，Lean MCP 核对 start 和 unique 只依赖标准公理。未枚举、未做无关全仓构建，独立 AI 复核、人工核对及存档待进行。

上一轮预期通过固定用量排除多空位时的若干失败方向。实际证明了全部正空余层的唯一性，以及 $r>d$ 的实际需求跨层定理。唯一性排除了同一分配双重失败，仍没有排除不同分配中失败目标轮换。把低一层每人的最大值取在一起行不通，件数偏好的例子已经说明。可以尝试把真正阻止共同提升的物品冲突纳入比较，或者独立地选取保留个人效用上升历史的前沿点族，考察相邻两层的同一份包。若只迭代上述 $d$ 件损失，$d=k$ 时第一步就可能从 $2k$ 到 $k$，届时没有 $r>d$。下一步优先检验跨分配的冲突与这个等号是否同时可行。
