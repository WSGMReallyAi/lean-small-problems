# 跨空余层的共同权重与换手可达集的总量界

[原问题](https://arxiv.org/abs/2607.23367v1) · [指定组](fair-face.md) · [共同权重](../LeanSmallProblems/FairStockLaw.lean) · [任意有限名单](../LeanSmallProblems/FairStockFamily.lean) · [阈值](../LeanSmallProblems/FairStockFinal.lean)

## 与原题的关系

有限非空人群 $I$，物品集 $G$ 有限，$n=|I|,m=|G|$。每人的效用只要求对真包含严格递增。不可比包允许同价。目标为同一份完整分配满足全局 PO 和统一 EFk，每个目标包分别选供全体观察者共用的至多 $k$ 件删除集。以下保留这个目标。写 $m\le an+bk$ 时总和只取整一次，$a,b\ge0$，$k\ge1$。小于 $n$ 件的情形已有解，下文设 $m\ge n$。

**反例的必要条件**。若无解，可以先固定每人一份全员非空的全局 PO 分配 $X^i$，其本人所得包统一删除失败。对每个 $0\le r\le m-n$，存在一份空出 $r$ 件、全员非空且在至少空出 $r$ 件的约束下 PO 的分配 $W$。从 $i$ 出发，若 $W_j$ 碰到 $X^i_l$ 就可以从 $j$ 到 $l$。记可达集为 $D_i$，包含起点。令
$$
c_r=\left(k-\left\lfloor\frac{r+\max(r,n-1)}2\right\rfloor\right)_+,\quad
e_j=|W_j|-1,\quad d_j=|\{i:j\in D_i\}|.
$$
则同时有
$$
\boxed{\quad c_r\le\sum_{j\in D_i}e_j,\qquad
nc_r\le\sum_j d_j e_j\le h(m-n-r),\quad}
$$
其中 $h$ 只需控制所有 $e_j>0$ 的 $d_j$。当 $r<k$ 且 $n+r\le2k$，每个 $D_i$ 必有多件持有人。[reach、hold](../LeanSmallProblems/FairStockReach.lean) 对标记行之外的任一受支持完整分配中的失败主人也成立。

因此，若对每组这样的失败行都能选一个 $r$，使**每个**该层前沿点都有一个上界 $h$ 满足
$$
h\lfloor(a-1)n+bk-r\rfloor<nc_r,
$$
则存在所求公平 PO，见 [stock_threshold](../LeanSmallProblems/FairStockFinal.lean) 中直接用 $m$ 的版本。只找到一个稀疏前沿点并不够。更精细的判据可以利用效用差别，且只需对下文的受支持点检查。若 $n=4,k=5,m=14$，取 $r=0$，则 $16\le10h$，即 $h\ge2$。未排除这种重叠，未证明 $(1,2)$，亦未将条件性直线当作系数域的真实边界。

## 共同选点与保留物品

对每人每个包给正数费用 $p_i(A)$，同价同费，效用严格提升使费用至多为原来的 $1/L$，$L>n^2+1$。空余数记为 $f(Y)$。在全员非空且 $f(X)\ge t$ 的可行分配中最小化总费用，记全部最优点为 $\mathcal X_t$。严格递增保证它们恰好余 $t$ 件，并在这层 PO。$t=0$ 时为全局 PO。费用允许因人、因包而异。

[coherent_spine](../LeanSmallProblems/FairStockOrbit.lean) 从[原来的 KKM 选点](fair-tariff.md)出发，无解时所有 $X^i\in\mathcal X_0$，且保留原来的同一张费用表。全体受支持点的集合只有有限种可能。先固定各层整族，再让 $L$ 任意大，总可以找到另一套费用使所有固定的点仍然最优。这里仅需包含关系。这个选点也允许各人预算 $K_i>0$ 不同。与[指定组](fair-face.md)中先固定可逐人恢复下限的选点不同，目前未要求两次选点重合。

写 $F_j(s)=\min_{t\le s,X\in\mathcal X_t}u_j(X_j)$。它随 $s$ 弱递减，达到这些下限的代表包不一定能同时分配。[restore](../LeanSmallProblems/FairStockLine.lean) 表明，给定 $t<s$ 和 $X\in\mathcal X_t$，保住其他人的实际效用后，余至少 $s$ 件时，$i$ 至多得到 $F_i(s)$，余更多则严格低于它。[truncate、claim](../LeanSmallProblems/FairStockPay.lean) 给出两个直接界。

* 从 $X_i$ 至少去掉 $s-t$ 件，剩余包对 $i$ 至多值 $F_i(s)$。
* $X\in\mathcal X_0$，$A\subseteq X_i$，$|A|+k=|X_i|$，$u_q(A)>u_q(X_q)$。则 $(X_i\cup X_q)\setminus A$ 中任意至多 $k+|X_q|-s$ 件对 $i$ 至多值 $F_i(s)$，这里 $s>0$。

上述两个件数约束有严格余量时，效用不等式也严格。[exact](../LeanSmallProblems/FairStockSpan.lean) 还说明若 $W\in\mathcal X_r$ 且 $n+t\le r+1$，按人取 $u_j(W_j)$ 与 $F_j(t)$ 的较小者作下限，最大空余恰为 $r$。[Level.family](../LeanSmallProblems/FairStockDemand.lean) 允许一组人各自拿来自任意 $t\le r$ 的实际需求包。若彼此不交且避开 $W$ 组外所有物品，合计件数至少等于 $W$ 给组内的件数。

## 一份试验分配对整族参照点的共同约束

固定任意全员非空的可行分配 $Y$，令 $f=f(Y)$。存在一组非负权重 $\mu_j(Y)$，总和为 1，可以同时用来检验所有 $t\le f$ 及所有 $X\in\mathcal X_t$。记 $A=\{j:\mu_j>0\}$，$D_X(Y)=\{j:u_j(Y_j)<u_j(X_j)\}$。对任意 $S\subseteq I$，
$$
j\in A\Longrightarrow u_j(Y_j)\le F_j(f),\qquad
|S|+t\le f\Longrightarrow\mu(S)\le\mu(D_X(Y)).
$$
第一式排除所有对任一参照点严格改善的人。第二式适用于任意指定的组，同一个 $Y$ 可接受任意次检验。换 $Y$ 可以换权重。

[证明](../LeanSmallProblems/FairStockRatio.lean) 先将 $Y$ 中的个人费用除以总费用。若某人比 $X$ 严格好，他的占比至多 $1/L$。分别给 $S$ 内每人多一件，所得总费用仍至少是第 $t$ 层最小值。相对 $Y$，这是至少 $(1-1/L)\mu(S)$ 比例的节省，而 $X$ 相对 $Y$ 只能在 $D_X(Y)$ 中节省。故第二式至多差 $1/L$。[取共同极限](../LeanSmallProblems/FairStockLaw.lean) 即得结论。这里没有从两个不同分配取最大值相加。

[计数版](../LeanSmallProblems/FairStockCount.lean) 很实用。若 $A$ 未全落入 $D_X(Y)$，用 $S$ 取正权下降者再加一位其余正权者。于是
$$
|A\cap D_X(Y)|\ge \min\{|A|,f-t\}.
$$
对任意有限名单 $X^z\in\mathcal X_{t_z}$，可重复抽取，可从无限索引族中取任意有限子族。两次数同一批人和行的配对，
$$
\sum_z\min(|A|,(f-t_z)_+)\le\sum_{j\in A}|\{z:j\in D_{X^z}(Y)\}|.
$$
若有 $p$ 行，层号至多 $r$，每位正权者至多在 $d<p$ 行下降，则 $p(f-r)_+\le |A|d$。见 [Law.family、Law.samples](../LeanSmallProblems/FairStockFamily.lean)。两行 $X,W$ 在层 $t,r$，且 $f>\max(t,r)$，若 $Y$ 在正权者中至少达到每人原来两份所得较低者，则两份下降名单在 $A$ 内不交，各自在 $A$ 内至少有 $f-t,f-r$ 人。因此 $2f\le t+r+|A\cap(D_X\cup D_W)|$。这也可用于不满足前述逐人比较、但某些领取者严格超过 $F_j(f)$ 的拼接，因为这些人没有正权重。[Law.plan](../LeanSmallProblems/FairStockPair.lean) 给出各边的对应界。

## 用同一组费用比较各行失败

设 $X\in\mathcal X_0,W\in\mathcal X_r$，$X_i$ 失败。沿前述图求可达集 $D$。令 $E(W,D)=\sum_{j\in D}e_j$。若对每份实际需求 $A$ 和需求者 $q$，不进入 $q$ 的路径上都有 $W$ 物品碰到 $A$，则[阻挡计数](fair-balance.md)直接给出 $E(W,D)\ge k$。

否则取一份不受阻的实际需求 $A$，令 $D'$ 是不进入 $q$ 的可达集。让 $q$ 拿 $A$，$D'$ 内取 $W$，其余取 $X$，得到可行 $Y$。数用量得到
$$
f(Y)+E(W,D')=k+E(X,(D'\cup\{q\})\setminus\{i\}).
$$
若 $f(Y)>r$，可同时应用 $s\in[r,f(Y)]$ 的各个下限。令 $T_X,T_W$ 为两行中严格超过 $F_j(s)$ 的人，则
$$
f(Y)\le |D'\cap(T_X\setminus T_W)|,\quad
f(Y)\le r+|(T_W\setminus T_X)\setminus(D'\cup\{q\})|,\quad
2f(Y)\le r+|(T_X\triangle T_W)\setminus\{q\}|.
$$
直接用第 $r$ 层下限分别比较两行只能在最后一式右侧得到 $2r-1$ 的层号项（$r>0$）。现在的 $r$ 对 $r=0$ 也有意义。取 $s=r$，合并各支便得开头的公式。精确的 [share](../LeanSmallProblems/FairStockGather.lean) 会保留 $|D\cap(T_X\setminus T_W)|$ 和 $|T_X\triangle T_W|$。对任意指定名单（含重复），它们各自应付的件数总和受同一份 $W$ 按出现次数加权的额外物品总数限制。[stock_incidence](../LeanSmallProblems/FairStockIncidence.lean) 是恒等式，未假设路径互不相交。

## 对齐检查与后续

上次准备利用留出 $k$ 件时的前沿和共同支付。现在已能固定所有空余层、同时检验全部失败行和任意指定的支付名单。原题无解会先给出上述同一费用下的失败行，再给出各层的最优参照点，再推出实际重组的两个计数下界和总量界。前两步无需额外偏好条件，最后要得到矛盾还要证明重叠不够，或找到实际值下降太少的重组。本阶段排除了给定范围内单件路径和低重叠的候选结构，未缩小无条件的数值缺口。

* 若只保留图和总量，将每个 $D_i$ 都换成全体，$h=n$。$m=n+2k$ 时 $c_r\le (k-r)_+\le 2k-r$，总量式自动成立。即使试不同的 $r$，仍需利用触发需求的物品位置或实际效用，不能把重合次数换成常数。
* 直接从原题取有 $k$ 件空余的前沿点，延拓到 PO 后每份真实需求都要花 $k$ 件的换手成本。若需求者的旧包也可退回，净项目中要减去被释放的实际件数。用前沿最优的总件数比较，能排除不费额外物品的改善；但在全受阻时这种改善未必存在，见[已有两人模型](fair-balance.md)。后续应允许替换整组旧包，并在每个包内先减到恰能达标。
* 从原始偏好取使每个可用 $k+1$ 件包均够用的最高下限，或先固定每个失败人能退回且留 $k$ 件的下限。前者允许用所有可用的包，但不保证退回时空出 $k$ 件。后者的保证针对所有达标 PO 且保留其余人的实际效用，但个人获准的替代包受限制。可考虑直接比较不同人的最少剩余用量，寻找能沿交换链保留的性质。若只能重复前述总量界就暂停这条线。

### 查重、可复用工具与核验

在[原有对照](fair-literature.md)之外，按受支持最优分配、部分分配、平衡分配、共同价格、组改进与 PO 检索。核对了以下原文。

* [Cookson、de Raaij、Dupré la Tour、Shah](https://arxiv.org/abs/2612.29275) 及[补充稿](https://www.cs.toronto.edu/~nisarg/papers/balanced-ef1-addendum.pdf) Theorem 4 给出不同估值、素数幂人数的平衡三段 EF[1,1]。其中 Pareto Frontier 讨论的是分段数、平衡与公平之间的权衡。检查了[作者公开 Lean 入口](https://github.com/nisarg89/Lean/tree/main/manuscripts/BalancedFairDivision)说明，未另行编译。该结果不保证相对全部可行分配的效率。从平衡点取 PO 改善也未必保留件数。
* [Dupré la Tour](https://arxiv.org/abs/2608.09437) 讨论三人和层状约束，[Alipour、Jafari](https://arxiv.org/abs/2611.04486) 是分给两个预定组。后者用广义 Kneser 图，需求包不相交的思路可与[三人的连通性证明](fair-triad.md)对照，两个组的分配不能直接当成给每人分配。
* [Aziz](https://arxiv.org/abs/2608.08966) 的抽签和 [Mahabadi、Ramakrishnan、Tarnawski](https://arxiv.org/abs/2610.29201) 的 EFX 不相容结果均用可加估值，且前者抽签对象为分配，这里的权重分配给观察者。后者要求删去任意一件，不能用来否定统一 EFk。
* [Yang](https://arxiv.org/abs/2607.11658) 用移去一包的福利损失构造进入者。这里采用移去一批物品的最优值差，保留按人计费和离散层数，未套用其匿名物品价格和总福利可加性的等价定理。检索不能确立优先权。

代码 e4e34f6。275 个公平分配入口构建及联合导入通过，[90 项新检查](../scripts/fair/CheckStock.lean)和 1348 项回归仅使用标准公理。Lean MCP 核验 Coherent.law、Coherent.cut、stock_obstruction 等。没有数值枚举，未额外做全仓构建、独立 AI 复核、人工核对或存档。
