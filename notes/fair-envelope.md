# 共同包络下的统一删除、最优预算与相交族

[原论文 Theorem 4.4](https://arxiv.org/abs/2607.17811v1) · [sEF1 和 uHEF 的定义](https://arxiv.org/abs/1907.02583) · [查重记录](fair-literature.md) · [严格递增主线](fair-weave.md) · [公理检查](../scripts/fair/CheckEnvelope.lean)

## 1. 哪些内容来自文献

Mackenzie 与 Suzuki 在 *When One Good Is Not Enough: EF1 and Pareto Optimality Are Not Compatible for Submodular Valuations* 的 Theorem 4.4 中假定有一个公共单调函数 $g$，每人有自己的向下封闭集合族 $\mathcal C_i$，且
$$
u_i(B)=\max\{g(A): A\subseteq B,\ A\in\mathcal C_i\}.
$$
若各 $u_i$ 次模，文中给出普通 EF1 与 PO 的存在性，而且可选 leximin 最优解。Corollary 4.5 应用于公共权重的拟阵秩估值。这里借用其证书、转移以及沿嫉妒图补全分配的方法。我们没有形式化论文的全部 leximin 结论或拟阵推论。

**加强的一步**是每个目标只选一个自身效用最低的嫉妒者，用他能获益的物品同时消除所有人的嫉妒。经过这一步，原文的实值假设就足以给出统一 EF1 和全局 PO。另可确定一个全局隐藏集，至多 $n-1$ 件且每包至多一件，所有人仍知道自己的完整包。后一结论使用 Hosseini 等的 uHEF 定义，其 Proposition 1 已有加性情形。统一 EF1 在单调下等价于该文 Definition 1 的 sEF1。上述术语、解的选择方法都有明确先例。这个加强与原证明很接近，不应仅凭量词变化主张高原创性。

Lean 的 [common_real、hidden_real](../LeanSmallProblems/FairEnvelopeApplications.lean) 从上述假设自行推导加强版，未导入外部证明或声明额外公理。证明的正向部分适用于任意有限正人数与任意有限物品数。每人效用随包含单调不减，允许非空包与空包同价。PO 排除任何可行分配令所有人不变差、至少一人变好，竞争者可以不分完物品。删除只用于比较。

## 2. 共同包络的等价条件及限制

[Common.cores、recover](../LeanSmallProblems/FairEnvelopeCommon.lean) 证明，对有限非空人群和单调估值，上式等价于以下性质。对任一人 $j$ 和包 $B$，可保留一个子包 $P\subseteq B$，满足
$$
u_j(P)=u_j(B),\qquad
\forall A\subseteq P,\ \forall i,\quad u_i(A)\le u_j(A).
$$
正向保留达到最大值的证书。反向取 $g(A)=\max_i u_i(A)$，并令 $\mathcal C_j$ 收录所有在每个子包上都由 $j$ 达到公共最大值的包。

若人人严格递增，则只能取 $P=B$。交换人名即得所有人的效用函数逐点相等，反向也成立，见 [strict_iff](../LeanSmallProblems/FairEnvelopeApplications.lean)。这个等价针对给定的公共数值尺度。若先做个人保序变换，不改变统一 EFk 和 PO，但也无法把有不同严格排序的偏好都变成相同函数。故本结果没有解决严格递增且偏好任意的 $n+2k$ 问题。

## 3. 不依赖人数的交换规律

[price、optimum_po、optimum_stable](../LeanSmallProblems/FairEnvelopePrice.lean) 在所有可行分配上最小化下式
$$
\sum_i 3^{|\{(a,B):u_a(B)>u_i(X_i)\}|}.
$$
效用严格上升时，对应的代价最多是原来的三分之一。极小点是 PO。若 $i$ 从 $j$ 拿来 $D\subseteq X_j$ 能严格改善，则
$$
u_j(X_j\setminus D)\le u_i(X_i).
$$
否则受益者与给出物品者的新效用均高于受益者原效用，两项新代价合计小于受益者一项原代价。这一证明只用有限性与共同线性序，并未声称这个底数对任意人数都精确实现 leximin 顺序。

每包缩至第 2 节的证书后，个人效用不变，PO 与上述转移不等式仍成立。由此得到两条通路。

* **小集合转移**。若 $X_j$ 被嫉妒，在所有嫉妒者中取自身效用最低的 $i$。只要有一份允许删除的 $D\subseteq X_j$ 可以加到 $X_i$ 上使之严格改善，转移不等式与证书性质就保证对每位原嫉妒者 $a$，
  $$u_a(X_j\setminus D)\le u_j(X_j\setminus D)\le u_i(X_i)\le u_a(X_a).$$
  其余人由单调性自动满足。允许每个目标有自己的删除族，只需含空集、全部单件并满足对应的获益条件。见 [general、budgets](../LeanSmallProblems/FairEnvelope.lean)。次模时，若加入每个单件都不能改善，依次加入仍不能改善，矛盾。实际上只需零边际向大集合延续，见 [strong](../LeanSmallProblems/FairEnvelopeCommon.lean)。
* **相交限制**。同一包中，任何两份被人严格偏好胜过自己包的子包都相交，哪怕两位观察者不同。若两侧都被人想要，分别用这两侧做转移，上述不等式会迫使两个观察者的自身效用相互严格小于。见 [either_side、split、half](../LeanSmallProblems/FairEnvelopeSplit.lean)。于是只要目标能分成两份均可删除的子包，就一定有一侧可留下。

这些性质先用于部分分配。随后，[source、complete](../LeanSmallProblems/FairEnvelopeFinish.lean) 利用 PO 排除嫉妒环，给没有被嫉妒的人补一件，比较时只需删掉这件。反复补完，每个人自身效用不变。没有假定补完后每个子包仍满足证书性质。最后再选一位不被嫉妒者，他的包无须隐藏，由 [hide](../LeanSmallProblems/FairEnvelopeApplications.lean) 得到一个全局至多 $(n-1)k$ 件的隐藏集。

## 4. 同时指定人数、物品数、改善所需件数和删除预算

设 $n\ge2$、$m\ge0$ 均有限，$k\ge1$。用 $b\ge0$ 表示下面的改善条件，避免和共同改善的检查次数 $r$ 混用。对任意不相交的 $A,B$，若 $u_i(A)<u_i(B)$，则存在
$$
D\subseteq B,\quad |D|\le b,\quad u_i(A)<u_i(A\cup D).
$$

在满足共同包络和该条件的单调估值类上，普遍保证存在完整的统一 EFk 与 PO 分配的**充要条件**为
$$
\boxed{b\le k\quad\text{或}\quad m\le2k.}
$$
[sharp、sharp_witness](../LeanSmallProblems/FairEnvelopeSharp.lean) 还给出同一分界适用于更强的条件 $u_i(A)<u_i(D)$。Lean 的两个等价命题以自然数值效用为量化对象，充分性对任意线性序值域成立，必要性只用三个等级，可直接视为实数值。单人始终可行。若 $b=0$，条件排除了对不相交包的严格偏好。预算只讨论正整数。

充分性分别来自第 3 节的两条通路。若 $b>k$ 且 $m>2k$，指定 $2k+1$ 个活跃物品，其余物品不计门槛。所有人的效用相同。含不足 $k+1$ 个活跃物品得 0，含至少 $k+1$ 个得 1，拿到全部 $m$ 件得 2。两份不相交的包无法同时为正。对不相交包的严格偏好总能由 $k+1$ 个活跃物品见证。PO 迫使一人拿到全部，删掉任何至多 $k$ 件后其他人仍嫉妒。该例在 $m=2k+1$ 时与[上一轮的非严格单调反例](fair-weave.md)一致。

一个推论是，固定 $b,m$ 时所需的最小正预算为 $\max(1,\min(b,\lceil m/2\rceil))$。若不限制 $b$，则对整个共同包络类首次失败恰是 $2k+1$，对每个 $n\ge2$ 成立。去掉共同包络后，原来只有两人的反向保证，不能向更多人直接移植。

## 5. 任意形状的见证与删除

设 $\mathcal E$ 指定见证形状，要求任意不相交的 $A,B$ 若 $u_i(A)<u_i(B)$，可找 $W\subseteq B$ 属于 $\mathcal E$ 且 $u_i(A)<u_i(W)$。这是第 4 节的较强版本。所有目标共用一个向下封闭的允许删除族 $\mathcal F$，其中含空集和全部单件。

[exact_test](../LeanSmallProblems/FairEnvelopeHit.lean) 给出固定任意 $n\ge2$ 的精确判据。对任意非空的两两相交子族 $\mathcal S\subseteq\mathcal E$，必须且只需有 $D\in\mathcal F$ 与 $\mathcal S$ 每个成员都相交。两两相交包括集合与其自身，所以不含空集。

正向构造对每个目标收集所有被嫉妒的合格子包。它们两两相交。用允许集击中全部见证，再限制到该目标包即可。若删除后的包仍被嫉妒，就存在漏掉的合格见证。反向若某个相交族没有这样的击中集，让所有人只要含有该族成员就得 1，否则得 0，全部物品得 2。与上一节相同，PO 迫使一人拿走全部，统一删除必然失败。

[cover_iff](../LeanSmallProblems/FairEnvelopeSharp.lean) 不限制见证时，条件进一步简化为整个市场可以分成两份允许删除的包。若无法分成两份，所有允许删除集的补集构成无允许击中集的相交族。此处允许两份中有空包。

这些判据刻画的是普遍保证。某个具体市场仍可能在界外有解。求最优分配和求击中集的计算复杂度不在结论内。

## 6. 核验与下一步

代码 [79fea5c](https://github.com/WSGMReallyAi/lean-small-problems/commit/79fea5cf20df4ccd72ec9ec69ad5631a013f3f3d)，八个 FairEnvelope 模块，命名空间 FairMany.Envelope。Lean MCP 使用 lean_diagnostic_messages 与 lean_verify 抽查，客户端退出时出现事件循环清理错误。独立 Lake 构建和 Lean 联合导入仓库入口列出的全部 250 个 Fair 模块均通过。CheckEnvelope 38 项、CheckWeave 53 项仅用标准公理。全仓构建因还在重编与本题无关的其他专题而主动停止，没有宣称全仓通过。没有运行枚举、独立 AI 复核或人工核对。

下一步可尝试把第 3 节的证书支配性只施加在某个极小点上实际发生的转移及其剩余包上。要把这个条件用于严格递增的不同偏好，仍须给出该极小点存在的独立证明。当前对任意形状的精确击中判据使用的是较强的子包见证条件，任意形状的一般获益条件仍缺必要性。
