# 共同支撑超平面与逐对删除费用

[上一阶段的全色选择](fair-plateau.md) · [联合可行域](fair-domain.md) · [系数域](fair-affine.md) · [共同权重](../LeanSmallProblems/FairTariffMain.lean) · [费用界](../LeanSmallProblems/FairOfferMain.lean)

## 用同一组 PO 分配同时约束所有有向对

有限人数 $n>0$，物品数 $m\ge n$，个人预算 $K_i>0$。每人的估值对真包含严格递增，允许不可比的包并列。每个目标包只有一个供全体观察者共用的删除集，实际分配不删物品。假定没有完整、全局 PO 且满足上述公平性的分配。以下必要条件对任意 $m\ge n$ 成立。

可同时取 $n$ 行人人非空、完整全局 PO 的分配 $X^i$，使第 $i$ 行的 $B_i=X^i_i$ 用 $K_i$ 件删除仍失败。取
$$
h_j=\min_i u_j(X^i_j),\qquad
c_j(A)=\lambda_j\,\mathbf 1_{\{u_j(A)=h_j\}} .
$$
存在一组 $\lambda_j\in[0,1]$ 对每个可行、各人均达标 $u_j(Y_j)\ge h_j$ 的部分分配同时满足
$$
\sum_j c_j(Y_j)\ge 1,\qquad \sum_j c_j(X^i_j)=1\quad(\forall i).
$$
这就是严格超标者集合的指示向量所在可行域的一个共同支撑超平面。允许 $\lambda_j=0$。等号时不能留空任一物品，因为总有某位正权重者恰好达标，给他一件即可严格降低左边。各行每位持有者的真子包至多达到自己的下限。更一般地，只需有一种规则能从每个人人非空的完整 PO 中标出一位至少有两件的主人，所有行就能共同选取，失败只是标记规则之一。见 Table、Price.full、Table.board。

**任意有限次重组**。允许重复取原行。重组后每行均可行且达标，若每人跨行的 $c_j$ 总和不增加，就必定各行仍然用完全部物品，且各人的总和不变。证明是按行、按列两次求和。各列持有人只需保住在下限处的加权次数，容许超标程度和包的内容改变。见 [Price.family](../LeanSmallProblems/FairTariffFamily.lean)。这没有假定各人能独立选包后同时交付。

## 从有限标号得到共同权重

1. [Scarf.common](../LeanSmallProblems/FairScarfLimit.lean)。在 $[0,1]^n$ 内坐标和至少为 1 的区域上，闭集 $C_i$ 覆盖且每个点能取到一个正坐标的颜色。在整数网格上应用已有的 Scarf.grid，按网格高度归一化，用紧性取共同点。各色点间的距离和坐标和超出 1 的部分均可任意小，故共同点落在单纯形上。
2. [共同最优](../LeanSmallProblems/FairTariffCommon.lean)。各人取严格逆序、保留同价的正实成本 $p_j(A)$。最小化 $\sum w_j p_j(Y_j)$，范围是人人非空的可行分配，包括部分分配。令 $C_i$ 表示存在标记 $i$ 的全局 PO 最优解。有限性给闭集，任一最优解再做 PO 改善给覆盖。若标记处 $w_i=0$，其至少两件，可以给任一正权重者一件，矛盾。故存在一组共同的正权重 $w$。
3. [放大等号与严格的区别](../LeanSmallProblems/FairTariffRates.lean)。取 $p_j(A)=L^{|\{U:u_j(U)>u_j(A)\}|}$，以共同最小值归一化。令 $\lambda_j$ 暂为取值在 $h_j$ 时的归一化成本，因某行实际取到而至多为 1。严格过线后成本至多为 $1/L$。因此每行恰好达标者的成本和至多为 1，而任何可行达标分配上的同一和至少为 $1-n/L$。有限多组下限与原行中固定一组，误差可任意小，再在闭立方体中取极限得到结论。整个过程保留原偏好中的并列，不需要包价值可加。

## 两行交换和物品总数

记 $e_i(S)$ 为让 $S$ 里所有人对 $B_i$ 删后不严格超过各自 $h_j$ 所需的最少删除数，$e_{ij}=e_i(\{j\})$。组间满足单调和并集次可加，未用次模性。$e_i(S)+s\le|B_i|$ 等价于能留一份共同的 $s$ 件安全子集。见 [amount_layer](../LeanSmallProblems/FairOfferCost.lean)。同时对每对 $i,j$：
$$
 n+e_{ij}+e_{ji}\le m+1,\qquad
 n+\min(e_{ij}+|B_j|,e_{ji}+|B_i|)\le m+2.
$$
[Table.compare](../LeanSmallProblems/FairOfferPair.lean) 更直接的版本是，给定正整数 $s,t$ 且 $s+t<|B_i|+|B_j|$，若
$$
 m+\min(s+t,2+\max(s,t))\le n+|B_i|+|B_j|,
$$
则 $e_{ij}+s\le |B_i|$ 或 $e_{ji}+t\le |B_j|$。分别代入第一层全不安全的大小 $s=|B_i|+1-e_{ij}$ 和 $t=|B_j|+1-e_{ji}$ 即得两界。其余边界由 $|B_i|\le m+1-n$ 等直接处理。

* 取 $X=X^i,W=X^j$，移出两只大包。对 $Z=G\setminus (B_i\cup B_j)$ 的每件物品，连接两行中的原持有人。按连通分支把人分两色，交换其中一色每人的两行包。填入 $i$ 的空位的是 $B_j$ 的子集，填入 $j$ 的是 $B_i$ 的子集，随各自颜色一起交换。$B_i$ 中在 $W$ 行的持有人与 $j$ 异色的物品可供 $j$，共同物品在 $i,j$ 同色时可供双方。另一方向对称。见 [fits_iff 和 stable_fit](../LeanSmallProblems/FairTariffColour.lean)。若双方都获严格过线的包，就由 Price.family 强制留空数为零，所以两个大包都必须整包交付。见 [Table.exchange](../LeanSmallProblems/FairTariffCut.lean)。
* 取 $D$ 为 $i,j$ 所在分支之并，内部边数至少 $|D|-2$。在补集一侧，每行都至少占用 $|D^c|$ 件，其中至多 $|Z|-(|D|-2)$ 件来自 $Z$。加回共同物品，双方能得到的物品数均至少为 $n+|B_i|+|B_j|-m-2$。两人同分支时可把 2 改为 1。
* 若 $s=1$ 且大包有交集，共同单件对 $j$ 安全，因为是 $B_j$ 真子包。两包不交、两人不同分支时先只取 $i$ 所在分支，逆向供应足够。若正向一件也取不到，分支在 $W$ 中占用的物品全来自 $Z$，故内部边数至少等于人数。加入 $j$ 所在分支后仍只损失 1。$t=1$ 对称。见 [supply](../LeanSmallProblems/FairOfferSupply.lean)。
* 另一个推论用[原来的可达阻挡集](fair-balance.md)。若 $m\le n+K_i+K_j$ 而两边阻挡集均超预算，则取等，残包大小均为 1，且存在 $i\in D,\ j\notin D$ 满足 $X(D)=W(D)$，在 $X$ 的 $D$ 内除 $i$、$W$ 的补集内除 $j$ 都取单件。见 [divide](../LeanSmallProblems/FairBlockSplit.lean)。这时可把两只大包全部用于对方，故不能同时有相互实际需求。见 Table.no_large_gates。

## 代回联合系数

对 $m\le an+bk$，两式去掉左边的 $n$ 后右边分别为 $(a-1)n+bk+1$ 和 $(a-1)n+bk+2$ 的上界。在 $(1,2)$ 处 $e_{ij},e_{ji}$ 至少一个不超过 $k$。对任意个人预算，在 $m\le n+K_i+K_j$ 处也有 $e_{ij}\le K_i$ 或 $e_{ji}\le K_j$。例如前者给出 $B_i$ 的一个 $|B_i|-K_i$ 件子包，主人和 $j$ 均不严格超过下限，故必有第三人对它有实际嫉妒。见 [simultaneous](../LeanSmallProblems/FairOfferMain.lean)。不同于[原来的逐对选点](fair-switch.md)，此次结论对每一对都用同一组分配、同一下限、同一支撑超平面。

**尚缺的步骤**。$e_i(I)>K_i$ 可由多位观察者共同造成，不能从每一对都存在一个方向费用较低推出某一行的全体费用低。费用界还没有给出新的无条件系数对。

## 复盘、文献和核验

上阶段试图通过两行融合和多人需求削弱对人数的依赖。新方法实现了同一有限族上的总量不变式，排除了双向阻挡同时超过预算的相互需求，逐对费用也不再出现额外的严格名单差。两行直接各取一份只控制成对的观察者。改用任意多行、让第 $i$ 行交一份给下一人时，即使按人、按物品的总次数均未超限，仍需验证可分行为同时可行的分配。另一方法是只构造一行，用权重差决定哪些人能换另一行的包，寻找达标且费用至多 1、有空余的重组。还可从原问题先指定最低效用，令最优选择在其上进行，但需重证零权重者无法成为失败主人的边界条件。优先试推这三者能否绕过观察者分散的问题。

* [原题检索](fair-literature.md)和[上次检索](fair-plateau.md)之外，补查 alphaXiv 的加权福利与 KKM、集合族交易及 GitHub 的 KKM 形式化。原文中 [Cookson、Shah、Verma §3.5](https://arxiv.org/abs/2608.06325) 用加性效用与平衡约束下的对偶价格，将权重标记为最小调整支出者，得到共同权重下每人分别能在某行取标记。该有限闭覆盖选点机制可复用。其平衡约束、可加性、通常 EF1 与本项目的全局 PO、一般严格递增效用和统一删除不同。[Kawase、Mahara](https://arxiv.org/abs/2603.05956) 的平衡匹配结果有额外类型或取值限制。这里没有调用物品的加性对偶价格。交易不等式这一步只用有限和，不需要一般投票博弈的可加表示定理。
* 公开代码中 [lean4-fixed-point 的 KKM](https://github.com/vltanh/lean4-fixed-point/blob/5f650f00b1db63837a452696331a98ca886b94a8/FixedPoint/Brouwer/KKM.lean) 已有标准单纯形闭覆盖定理。我们用上阶段网格和紧性证明稍大定义域的版本，限制到坐标和为 1 后也可应用通常 KKM。未编译外部工程。未定位到直接覆盖原条件下两条费用界的定理，不能据此断言首创。

Lean 0904826。273 个公平分配入口构建与联合导入通过，[127 项公理检查](../scripts/fair/CheckTariff.lean)及 1151 项回归通过。Lean MCP 核对 table、Price.family、Table.bills、simultaneous 等关键定理，仅标准公理，未做整仓构建。独立 AI 与人工复核均待进行，未存档。
