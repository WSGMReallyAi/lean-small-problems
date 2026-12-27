# 指定组的共同权重与组外需求的覆盖下界

[原题背景](https://arxiv.org/abs/2607.23367v1) · [共同权重](fair-tariff.md) · [逐人恢复](../LeanSmallProblems/FairReflow.lean) · [任意指定组](../LeanSmallProblems/FairFaceMain.lean) · [物品池](../LeanSmallProblems/FairFacePools.lean)

## 结论

效用对真包含严格递增，不可比包可以并列。人数 $n\ge1$ 和物品数 $m$ 有限。目标是完整分配、全局 PO 和每个目标包分别有一个供所有人共用的删除集。以下均为**无解时的必要条件**。令 $k,d\ge1$，$m\le n+k+d$，不要求 $d\le k$。给每人预先指定整数 $1\le r_i\le k$。存在一组共同效用下限 $f_i^0>u_i(\varnothing)$，同时满足

* 每份达标的全局 PO 中，对每位失败主人 $i$，能在保留其余人实际效用的同时，让 $i$ 至少达标，并空出 $r_i$ 件。每个人另有一份以他为失败主人的 PO，在该项重组中他最多恰好达标。
* 任意超过 $d$ 件的物品池至少能让两位不同的人分别达标。任意超过 $2d$ 件的池至少能让三位不同的人分别达标。即使预先排除一人或两人，仍可得到一位其余的达标者。这只比较各人对池的估值，不能让几人同时拿同一批物品。
* 对每个非空指定组 $S$，在这组下限上都有下文的加权 PO 族。组内更高下限、权重和分配允许依赖于 $S$。组外下限不变。

见 [pools](../LeanSmallProblems/FairFacePools.lean)。用 $m=n+2k$ 代入，物品池的两个门槛分别为 $k+1,2k+1$。若 $m\le an+bk$，可取 $d=\max(1,\lfloor(a-1)n+(b-1)k\rfloor)$。这些门槛不要求先知道真实首次失败物品数，仍不足以判定 $(1,2)$。

## 任意指定组的选择与联合约束

允许人均预算 $K_i$ 不同。用 [faces](../LeanSmallProblems/FairFaceMain.lean) 先固定逐人恢复下限 $f^0$。在达标分配中只优化 $S$ 的效用，取组内 PO 后延拓到全局 PO。若有组外人失败，单独恢复他可给组内任意一人另加一件，违反组内最优。故任意非空子组都能从该子组选标号。将[全体选点](fair-tariff.md)中的权重限制在 $S$，组外权重取零。得到每人 $i\in S$ 各一行全局 PO 分配 $X^i$，第 $i$ 行的 $B_i=X^i_i$ 删除失败。写 $f_j$ 为组内各行中 $j$ 所得效用的最低值，组外取 $f_j^0$。存在同一组非负权重 $\lambda_j$，组外为零。任意达到 $f$ 的可行部分分配 $Y$ 满足

$$
\sum_{j:u_j(Y_j)=f_j}\lambda_j\ge1,\qquad
|\mathrm{Free}(Y)|+|S\cap T(Y)|<|S|,\qquad T(Y)=\{j:u_j(Y_j)>f_j\}.
$$

各行第一式均取等，取等就必须用完物品。更精细地，空余数至多为 $S$ 内由任一行严格超标变成 $Y$ 恰好达标的人数。两行混合时，若某组 $T$ 严格超标而其他人各取这两行之一的包，空余的两倍不超过两行严格名单在 $S\setminus T$ 中的对称差大小。见 [level](../LeanSmallProblems/FairFaceLevels.lean)、[both、mix](../LeanSmallProblems/FairFaceMix.lean)。这些限制都在同一份 $Y$ 上使用。

以 $e_{ij}$ 表示从 $B_i$ 中至少删多少件能让 $j$ 以 $f_j$ 为准不再嫉妒。若 $f$ 严格高于空包，[direction](../LeanSmallProblems/FairFaceOffer.lean) 给出
$$
n+e_{ij}+|B_j|\le m+2+
\max\{0,\lfloor |S\setminus\{j\}|/2\rfloor+1-|X^i_j|\}.
$$
取两人组，两个方向同时无附加项。固定其他人的下限是这一步相较于全体选点的主要变化。

## 组外覆盖的两人上界与等号

称 $D$ 覆盖组外，若每个人 $l\notin S$ 在 $f^0_l$ 处的所有达标包都碰到 $D$。等价于 $G\setminus D$ 对每位组外人都不到其下限。每行的组外人共用去 $D$ 中至少 $n-|S|$ 件。若第 $i$ 行失败，删去 $B_i\cap D$ 后只需防范组内其他人。因此 $K_i+n-|S|<|D|+e_i(S\setminus\{i\})$，其中组费用要求同一个删除集。单人组直接给出 $n+K_i\le |D|$。见 [Covers.bill](../LeanSmallProblems/FairWitnessCover.lean)。

固定 $S=\{i,j\}$，$i\ne j$，$K_i,K_j>0$。记 $C_{ij}=X^i_j$，$|B_i|=K_i+s, |B_j|=K_j+t$。设
$$
\zeta=|D|-(n-2),\quad P_i=B_i\setminus D,\quad h_i=\zeta-|B_i\cap D|,
\quad g=|P_i\cap P_j|,\quad W=(G\setminus D)\setminus(P_i\cup P_j).
$$
下标反向同理。若 $\zeta\le\min(K_i,K_j)$，则 $0\le|C_{ij}\cap D|\le h_i$，$|P_i|\ge s$。所有 $P_i$ 中的 $s$ 件包都由 $j$ 严格想要，比较的是他在第 $i$ 行的实际所得。逐步有

1. $g<\min(s,t)$。否则较短的一方可在交集中找到另一方严格想要的包，但它是后者自己大包的真子包，至多达到其下限。
2. $|C_{ij}\cap P_j|<t$。否则可在本行同时给两人各一份严格想要的包，违反加权约束。又 $C_{ij}\not\subseteq P_j$，否则把它扩展到 $B_j$ 的 $t$ 件真子包，会严格超过 $f_j$。故 $|W|+h_i\ge1$，交换下标亦然。
3. 计数恒等式为
$$
s+t+|W|+h_i+h_j+n+K_i+K_j=m+2+\zeta+g.
$$
故 $n+K_i+K_j+\max(s,t)\le m+\zeta$。若取等，只可能 $|W|=1,h_i=h_j=0$。此时两个交叉支付 $C_{ij},C_{ji}$ 都必须包含 $W$ 中唯一的那件物品。于是 $C_{ji}\subseteq P_i\cup C_{ij}$。若 $s=1$，$C_{ji}$ 完全避开 $P_i$。在第 $i$ 行中给 $i$ 取 $C_{ji}$，给 $j$ 取 $P_i$ 中任一单件。由于 $K_i\ge1$，大包中还剩至少一件可补给 $i$，两人都严格超过下限。一般地取等要求 $K_i+1<s+\zeta$ 或 $K_i<s$，另一人也有对称条件。见 [overlap、escapes](../LeanSmallProblems/FairFaceRemainder.lean)、[exhaust、same_good](../LeanSmallProblems/FairFaceOutside.lean)、[stock](../LeanSmallProblems/FairFaceStock.lean)。

因此无论 $\zeta$ 多大，都有 [Face.bound](../LeanSmallProblems/FairFaceBound.lean)
$$
|D|\ge\min(n-1+\min(K_i,K_j),\ 2n+K_i+K_j-m).
$$
取统一预算，代入 $m\le n+k+d$，$d\ge1$，得 $|D|\ge n+k-d$。取补集即得三人结论。全过程没有把满足不同人的包独立拼成分配。

## 复盘与查重

上阶段希望在先指定多人效用下限后仍能选到跨行共用的权重，这步通过逐人恢复和子组标号实现了。新增的物品池下界同时排除了整类组外覆盖过小的实例结构，尚未扩大无条件已知的 $(n,k,m)$ 数值范围。

* 把组外覆盖直接推广到更多人，可得到组费用不等式。两人时每份剩余包的实际需求者唯一，三人起该步失效。下一项可检验命题是超过 $td$ 件的池能否让至少 $t+1$ 人分别达标，还要研究包能否同时不交。
* 直接保留 $k$ 件空余并在部分分配上取极大点时，闲置物中与本人包等大的任意子集不可能比他自己的包好。任一向全局 PO 的改进都可牺牲一名失败主人回到有 $k$ 件空余的前沿。这种比较保住其余人的实际效用，可能绕开逐份需求者不唯一的问题。优先研究同一组下限下的这种前沿及其下降量。
* 单靠任意多行总用量仍可能重复占用同一件物品。补查本地形式化库与超图匹配文献。[Huang 定理 1.1](https://arxiv.org/abs/2608.10193v1) 的充要条件要求按森林的边索引，资源支撑为子树，环对应端点的共用资源，其余候选边是两件。一般效用下的最低需求无此限制。[Wdowinski 定理 2.1、2.7](https://arxiv.org/abs/2511.04863) 汇总的拓扑 Hall 充分条件可用匹配复形连通性，等秩情形可借匹配数、分数匹配数除以秩估计。池中有几位候选者不能直接推出所需的不交匹配数。未据此认定原创性。

Lean 0f55617，274 个公平分配入口构建和联合导入通过，[70 项新增检查](../scripts/fair/CheckFace.lean)及 1278 项回归仅用标准公理，Lean MCP 抽查 faces、Face.stock、pools 等。未做整仓构建、独立 AI 复核、人工核对或存档。
