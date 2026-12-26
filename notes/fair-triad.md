# 三人任意删除预算的存在性定理与最小组归约

[问题背景](https://arxiv.org/abs/2607.23367v1) · [原问题定义](../LeanSmallProblems/FairMany.lean) · [主定理](../LeanSmallProblems/FairTriadMain.lean) · [任意人数归约](../LeanSmallProblems/FairTriadCore.lean) · [上轮局部排序](fair-local.md) · [核验脚本](../scripts/fair/CheckTriad.lean)

**后续进展**　[四人反例与前沿切换](fair-switch.md) 证明四人可有完全符合本文限制的失败行族，同时有零嫉妒且 PO 的分配。新方法改用所有指定组的帕累托前沿和跨行拼接。

## 1. 结论

**三人定理**　给定三个参与者、有限的 $m$ 件物品和任意正整数 $k$，若
$$
m\le 3+2k,
$$
则存在完整、全局帕累托最优且统一 EFk 的分配。效用取值于任意线性序，随真包含严格递增。可以有互不相同的偏好，不可比的物品包允许同价。PO 与全部可行分配比较，包括部分分配。对每个目标包，只允许用同一份至多 $k$ 件的删除集来消除所有观察者的嫉妒，删除只用于比较。

Lean 中为 FairMany.Triad.twice。特别地，三人、13 件、预算 5 已解决，见 thirteen。若 $B_k(n)$ 表示首次可能失败的物品数，[first](../LeanSmallProblems/FairTriadMain.lean) 给出 $B_k(3)\ge 2k+4$。三个参与者时 $a=1,c=2$ 可以取到，未断言这是最大系数。已知两人的精确范围见 [universal_two](../LeanSmallProblems/FairThreshold.lean)，任意人数 $k\le4$ 见 [twice_four](../LeanSmallProblems/FairSurplus.lean)。仍未得到四人及以上、任意预算的无条件 $n+2k$。按预算再按人数，下一处未覆盖的端点为 $k=5,n=4,m=14$。

## 2. 三行共用同一组效用下界

先用 [schedule_exists](../LeanSmallProblems/FairBetween.lean)。若无解，就存在每人一个下界 $f_i=u_i(F_i)$ 和每人一行的完整 PO 分配 $Y^i$。各行均满足 $u_j(Y^i_j)\ge f_j$。记
$$
B_i=Y^i_i,\qquad |B_i|=k+s_i,\qquad C_{ij}=Y^i_j.
$$
有 $s_i\ge1$。对每个 $A\subseteq B_i$ 且 $|A|=s_i$，至少有一位 $j\ne i$ 满足 $u_j(A)>u_j(C_{ij})$。称 $j$ 在该行对 $A$ 提出要求。这是实际嫉妒，严格强于只比较下界。

每行还有一个重组限制。若任意可行分配保住另外两人的本行效用，且有至少一件闲置，则 $i$ 的新效用至多为 $f_i$。有两件闲置时严格小于 $f_i$，因为还可以给 $i$ 加一件。特别地，$B_i$ 的真子包至多达到 $f_i$。以下只需 $k\ge3$，小预算可直接用已有定理。

定义
$$
b=\min\{|X|:\exists i,\ u_i(X)\ge f_i\}.
$$
严格递增和大包真子集的限制保证 $b\ge1$。每行的另两包和每份剩余包都至少有 $b$ 件。故对不同的 $i,j,l$，
$$
 b\le s_i,\qquad s_i+2b\le k+3,\qquad |C_{ij}|+s_i+b\le k+3.
$$
这里 $b$ 是本证明的局部记号，与[共同包络](fair-envelope.md)中的改善件数无关。

### 可复用的三个步骤

* [block](../LeanSmallProblems/FairTriad.lean)　若 $X$ 能达到 $i$ 的下界，另外两人分别想要 $A,C$，且 $X,A,C$ 两两不交，直接把三份分给三人即得 $m\le |X|+|A|+|C|+1$。
* [connected、one_colour](../LeanSmallProblems/FairTriadCut.lean)　设 $P\subseteq B_i$ 避开 $X$，$|P|\ge 2s_i+1$。若 $|X|+2s_i+1<m$，就有同一个人对 $P$ 中所有 $s_i$ 件包提出要求。证明在所有 $s_i$ 件包上以不相交为邻接。只差一件的两包能找到与双方都不交的第三包，故整张图连通。沿任何一条边，两端不能由不同的人提出要求，否则违反上一步。这里恰好用到了两位观察者。
* [count_cut](../LeanSmallProblems/FairTriadCut.lean)　若 $j$ 对 $P$ 中全部 $s_i$ 件包提出要求，$s_i<|B_j|$，且 $|C_{ij}|+1<|B_j|$，则
  $$
  |P|+|B_j|+2\le m+s_i.
  $$
  因为 $|P\cap B_j|<s_i$，否则取其中 $s_i$ 件，作为 $B_j$ 的真子包至多达到 $f_j$，与本行实际要求冲突。又因 $C_{ij}$ 达到 $f_j$ 且比 $B_j$ 少至少两件，必有一件在 $B_j$ 外。这件也在 $P$ 外，故并集计数还多出一件。

## 3. 当最少要两件才能达标

设 $b\ge2$。取 $|X|=b$ 达到 $i$ 的下界，令 $t=|B_i\cap X|$，$P=B_i\setminus X$。由重组限制，$X$ 至少有一件在 $B_i$ 外。上述件数界保证两位观察者都满足 count_cut 的大小前提。所以只要其中一人 $j$ 对 $P$ 的整层提出要求，就有
$$
b\le s_j\le t+1.
$$

若 $X$ 至少有两件在外，$t\le b-2$。这时 $s_i\le k+3-2b$，可得 $|P|\ge2s_i+1$，且 $m\ge k+s_i+2b>b+2s_i+1$。one_colour 给出这样的 $j$，与上式矛盾。

若恰好一件在外，记持有人为 $l$。他不能要求 $P$ 中任何 $s_i$ 件包，否则给 $i$ 以 $X$、给 $l$ 以所要求的包、保留第三人的包，仅 $B_i$ 就还剩 $k-b+1\ge2$ 件。于是第三人 $j$ 对整层提出要求，且 $s_j=b$。这证明了 [border](../LeanSmallProblems/FairTriadLayer.lean) 的两项结论。

现在看任意 $s_j=b$ 的一行。按是否属于另外两个大包，把 $B_j$ 分为四类。因为 $3b\le k+3$，
$$
|B_j|=k+b\ge4b-3>4(b-1).
$$
一类中至少有 $b$ 件。选出的这 $b$ 件必有某位观察者要求，从而达到他的下界。它们对他的目标大包要么全在里面，要么全在外面。两种情况都违反恰好一件在外。见 [four_cells](../LeanSmallProblems/FairTriadLayer.lean)。

## 4. 当单件就能达标

令 $H_i=\{x:u_i(\{x\})\ge f_i\}$。$H_i$ 与 $B_i$ 不交。若 $C_{ij}$ 含有 $H_i$ 中任何一件，$j$ 不能要求本行任何剩余包，否则可以把该件给 $i$，把剩余包给 $j$，同时留下至少两件。因此 $H_i$ 非空时必集中在一位观察者手中，另一位对整层提出要求。

**第一步**　若 $s_i=1$ 且 $j$ 对 $B_i$ 的每个单件都提出要求，记 $i\to j$。此时 $B_i\subseteq H_j$。这 $k+1$ 件在第 $j$ 行只能集中在同一位观察者手里，迫使 $s_j=1$，且 $j$ 也有一条出边。双向两条边会使第三人在两行分别持有对方整个大包，另两人交叉持有的包相同。这个包在一行达到持有人的下界，换到另一行却必须严格低于同一个下界，矛盾。三人的有向环则要求三个大包两两不交，共需 $3(k+1)>2k+3$ 件。因此出边不可能存在，且 $H_i\ne\varnothing$ 必有 $s_i\ge2$。见 [route、backtrack、no_arrow、deep](../LeanSmallProblems/FairTriadArrow.lean)。

**第二步**　对 $H_i\ne\varnothing$ 的人，设对整层提出要求的是 $j$。若 $s_j\ge2$，则 $s_i\le k+1$ 且 $|C_{ij}|\le k$，可对 $P=B_i$ 用 count_cut 得 $s_j\le1$，矛盾。故必存在某行剩一件。

**第三步**　设 $s_i=1$。因出边不可能，两位观察者 $j,l$ 都至少要求其中一件，故 $s_j,s_l\ge2$。根据第二步，在第 $j$ 行对整层提出要求的只能是 $i$，所以 $H_j\subseteq C_{jl}$。

若存在 $y\in B_i\cap B_j$，第 $i$ 行中要求 $y$ 的只能是 $l$。另取 $j$ 要求的单件 $x$。$x$ 在 $C_{jl}$ 中，$y$ 在 $B_j$ 中，故两者都避开 $C_{ji}$。第 $i$ 行可让 $i$ 得到 $C_{ji}$，另两人分别得 $x,y$。按第 $j$ 行计数，仍有至少两件空闲，违反 block。于是 $B_i\cap B_j=\varnothing$。

两包大小至少为 $k+1,k+2$，合计已经用尽全部物品。因此 $C_{ji}\subseteq B_i$，又因它达到 $i$ 的下界，至少有 $k$ 件。留给 $H_j\subseteq C_{jl}$ 的位置至多一件。同理 $|H_l|\le1$，两者无法覆盖 $B_i$ 的全部 $k+1$ 件。见 [shallow、apart、few、no_hot](../LeanSmallProblems/FairTriadSingle.lean)。由此排除 $b=1$，完成三人证明。

## 5. 加上实际嫉妒后，逐个抽出仍可能失败

[actual_iff、Witness.separation](../LeanSmallProblems/FairTriadPeel.lean) 对应上轮的 at_contested 条件。给定一个非空小包族，想先抽出一份 $X$，让每个符合筛选的 PO 目标都通过局部击中或不相交检验。对所有子族都能抽出首项，等价于存在通过检查的自然数排序。本轮证明这一要求可能过强。

对每个 $k\ge1$ 取两个各有 $k+1$ 件的块以及一件额外物品。两位原参与者沿用上轮的 [priority](../LeanSmallProblems/FairLocalBarrier.lean)，完整持有自己的块有很高的奖励，另一块的每件物品都严格胜过自己块的任何真子包。忽略额外物品算出 priority 后，乘以 $m+1$ 再加总件数。第三人每件块内物品值 2，额外物品值 1。三人的估值都严格递增。

两人各拿自己的整块，第三人拿额外物品，这是一个完整 PO 点。第三人严格想要两块中的每个单件。以全部块内单件为候选族，不论先抽出哪一个，另一块的主人都严格偏好它胜过自己块的任意真子包。保住另外两人的效用并留一件空闲物品，仍不能让他达到该单件的效用。对面整层 $k+1$ 个单件均留在候选族内，击中和不相交检验都失败。然而三人定理已经保证同一市场有解。这里否定了这个局部判据的必要性。

## 6. 任意人数的最小组

给定同一组下界和全部失败行。若非空组 $S$ 在由组员担任目标的每一行中，合计占有同一批物品 $P$，且每份剩余包在本行都有组内实际要求者，就可只看组内的人和物品。由 [project](../LeanSmallProblems/FairTriadProject.lean)，用每位组员在这些行中的最低自身效用重新选取下界，就得到组内的完整失败行族。任何组内重组都可保留本行的组外分配，故重组限制仍然成立。每行组外人人非空，所以 $|P|\le |S|+2k$。组内外都允许人员之间交换物品。

[core](../LeanSmallProblems/FairTriadCore.lean) 在所有这种组中按包含取极小组。若 $m\le n+2k$ 而无解，则 $k\ge5$ 且存在一个至少四人的极小组。它的每个非空真子组 $T$ 满足下列至少一项。

* 在 $T$ 内两位不同目标人的行之间，有某件物品从 $T$ 内转到 $S\setminus T$。
* 有一行中某份剩余包无人从 $T$ 内提出要求，却有人从 $S\setminus T$ 提出要求。

对同一个 $S,P$ 和同一组投影下界，任取 $d\ge3$ 且 $|P|\le |S|+k+d$，局部逐个抽出均失败。同时，任意 $d+2$ 件中都有 $d$ 件需求，所有平静的 $d+1$ 件集合若存在就包含共同的 $d$ 件核，对任意 $p\ge2$ 和任意 $pd+1$ 件都有 $p$ 份两两不交的 $d$ 件需求。这里的需求只需超过投影下界，允许重复需求者。详见[上一轮的定义与证明](fair-local.md)。这些结论从失败行族推出，没有推断投影后的市场一定无解。

三人证明中依赖人数的关键位置是 one_colour 和 four_cells。多于两位观察者时，不同的人要求两份不交的包，仍可能有人占有 $X$ 的一部分而没有得到补偿。下一步可研究哪些持有人必须一起得到补偿，并用极小组中每个真子组的两种限制排除只有局部要求者的情形。任意人数的完整结论仍开放。

## 7. 核验范围

[代码 6c37758](https://github.com/WSGMReallyAi/lean-small-problems/commit/6c37758932432928a0d475b88e8f09206d04a74c)。Lean MCP 使用 lean_diagnostic_messages、lean_verify 抽查 impossible、twice、core，客户端退出时报事件循环清理异常。另用 Lake 构建仓库入口列出的 252 个 Fair 模块并用 Lean 联合导入。CheckTriad 72 项中 3 项不依赖公理，余下只用标准公理。CheckLocal 35 项、CheckEnvelope 38 项、CheckWeave 53 项回归均只用标准公理。未进行全仓构建、枚举、独立 AI 复核、人工核对或新一轮查重。文献链接表示问题来源，未主张文献优先权。
