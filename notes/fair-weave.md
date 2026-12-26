# 从两人选择到整族 PO 点的共同限制

**后续进展**　[三人定理](fair-triad.md) 已解决三人、任意正预算 k、m≤3+2k 的情形，包括三人 13 件预算 5。下文记录该轮证明时的范围。

[Teh 多人问题](https://arxiv.org/abs/2607.23367v1) · [上一轮系数域](fair-affine.md) · [原问题的定义](../LeanSmallProblems/FairMany.lean) · [公理检查](../scripts/fair/CheckWeave.lean)

有限人数 $n\ge1$，有限物品数 $m\ge0$，正整数预算 $k$。除最后一节的对照模型外，所有人的效用随真包含严格增加，不可比的包允许同价。原问题要求分完全部物品，满足全局帕累托最优（PO）与统一 EFk。与所有可行分配比较 PO，包括部分分配。对每一目标包可删至多 $k$ 件作比较，所有观察者共用同一删除集。共同改善另有一族失败检查作为输入。

## 1. 原问题的新下界

[range](../LeanSmallProblems/FairWeaveRange.lean) 与 [first_bound](../LeanSmallProblems/FairWeaveLimit.lean) 给出任意 $n\ge3$ 的无条件保证。以 $B_k(n)$ 表示首次可能失败的物品数，有
$$
\boxed{m\le n+k+\left\lfloor\frac{2k+n-4}{2n-3}\right\rfloor<B_k(n).}
$$
左边是充分条件。证明中取 $m=n+k+d$，新条件为 $(2n-3)d+4\le2k+n$。对每个 $n\ge3$ 都包含旧的 $(2n-3)d+2\le2k$，仍可与[乘积判据](fair-descent.md)取较好者。例子为 $n=3,k=17$，两套旧判据至多保到 30 件，新判据保到 31 件。没有证明第 32 件失败。$n=3,k=5,m=13$ 仍未解决。

### 为什么能把一件物品留给另一人

给定人数、预算与物品数，记 $t=k-(n-2)d$。先讨论 $2\le t$ 且 $2t\le d+1$ 的区间，新条件正是 $d+4\le2t+n$。其余部分用已有的保证或下述奇数边界处理。

1. 任选一人 $a$。由[指定人归约](../LeanSmallProblems/FairAffinePivot.lean)，得到一个全员非空的 PO 点 $X$。若仍有失败目标 $j$，记 $s=|X_j|-k$。存在 $A\subseteq X_j$，$|A|=s>t$，只有 $a$ 严格想要这份剩余包。$X_a$ 至少不差于任何至多 $t$ 件的包。由全员非空与不相交性，$a\ne j$，$|X_a|+s\le d+2$。
2. 令 $g$ 为 $j$ 最喜欢的单件，$L=d+2-t$。给 $a$ 选一份避开 $g$ 的最优 $L$ 件包 $H$。它严格胜过所有至多 $t$ 件的包。若 $g\notin A$，可用 $A$ 比较。若 $g\in A$，则 $g\notin X_a$ 且 $|X_a|<L$，可扩充 $X_a$。两种情形都允许不可比的包同价。
3. 让 $j$ 在 $H$ 外先选最好的 $d$ 件，其余人依次选 $d$ 件，最后一人拿全部余物 $V$。取一份帕累托不劣的 PO 分配 $Y$。必有 $|Y_a|\ge t+1$，且 $|Y_j|\ge2$，后者是因为 $j$ 当时可以扩充最爱的单件。每位 $i\ne a$ 都能接受 $V$ 中任意至多 $d$ 件的包。
4. 对新目标 $o$，须留下 $s'=|Y_o|-k$ 件，非正时直接删空。若 $o=a$ 则由 $j$ 的件数下界有 $s'\le d$。若 $o\ne a$ 则 $s'\le d+1-t=L-1$。只在 $o\ne a$ 且 $s'>t$ 时要求剩余包额外避开 $g$。由 $H$ 的最优性，所取的剩余包对 $a$ 也安全。
5. 还需保证能从目标包中取足这些物品。普通情形用 $U=V$，需要避开 $g$ 时用 $U=V\setminus\{g\}$。普通情形至多一个非目标人整包在 $U$ 内，因那样的人至少持有 $d$ 件，$a$ 至少持有 $t+1$ 件，两人同时满足就会挤掉大目标。第二种情形连一个都不可能，特别是 $a$ 若整包在 $U$ 内就须至少 $L$ 件。于是分别能在目标外数出 $n-2$ 或 $n-1$ 件不属于 $U$ 的物品。两种情形只需 $L+(n-2)d\le k+n-2$，即新条件。

对应 [stock_count](../LeanSmallProblems/FairShieldCount.lean)、[two_first、relay_avoiding](../LeanSmallProblems/FairWeaveRelay.lean)、[avoid](../LeanSmallProblems/FairWeaveRange.lean)。一般引理可让第二人预留一份最优 $p$ 件包，另指定剩余包必须避开的集合 $E$。证明分开核算预留件数、每次选包上限和避开 $E$ 的额外费用。

### 不同 PO 点能否重组

* [weave](../LeanSmallProblems/FairWeaveStock.lean) 允许从不相关的分配中借出任意多份不相交的包。若有 $h$ 人各自严格偏好借来的包胜过一切至多 $b$ 件的包，合计用 $w$ 件，且 $1\le L\le b$，$w+(n-h-1)_+L\le k$，$d+1\le(h-1)_+b+L$，就能给出一份完整的统一 EFk 与 PO 分配，同时保住这 $h$ 人的效用下界。
* [restart](../LeanSmallProblems/FairWeaveCross.lean) 允许两人同时重新选包。只需两份不相交、各至多 $L$ 件、各自胜过所有至多 $b$ 件包的候选，$n\ge3$，$b+L\ge d+1$，$(n-1)L\le k$。先在两人件数上限内选择不劣的极大点，余下的任何至多 $L$ 件都不可能改善其中任何一人。[hit、links](../LeanSmallProblems/FairWeaveLinks.lean) 反推相交限制。
* $d=2t-1$、$t\ge2$、$k\ge(n-2)d+t$ 时，[family](../LeanSmallProblems/FairWeaveFamily.lean) 的中间分支对每个指定人产生一行。他自己拿全局最优的 $t$ 件，目标人拿 $k+t+1$ 件，其余人均拿单件。各行分配互异，若两行效用向量可比，则两位指定人互为另一行的目标人。这里指构造尚未修复时的结构。[repair、odd](../LeanSmallProblems/FairWeaveOdd.lean) 从任意一行便能得到原问题的解，故该参数区间不再需要假设这些约束能排除反例。

## 2. 三套判据的精确覆盖与双系数

令 $m\le an+ck$，系数为实数，对总和取整一次。固定 $n=s+2\ge3$，令
$$
x=(a-1)n,\quad y=c-1,\quad D=2s^2+s+7,\quad K=(s+1)(2s^2+7)-3.
$$
对所有正预算，新旧三套判据合起来恰好覆盖
$$
\boxed{x+y<2,\qquad x+Ky<D,\qquad (2s+1)y\le2.}
$$
于是固定 $a$ 时取 $c<3-x$、$c<1+(D-x)/K$、$c\le1+2/(2s+1)$ 的交集。固定 $c$ 时先验第三式，再取 $a<1+\min(2-y,D-Ky)/n$。若要求非负系数再与非负半轴相交。这是对判据的充要条件，对原问题是充分条件。

[Hull.envelope_iff](../LeanSmallProblems/FairAffineHull.lean) 统一处理截距 $0\le z\le s$ 的线性判据 $(2s+1)d+2\le2k+z$ 与旧乘积判据的并集。只需接点满足 $2K+z=(2s+1)D+1$、$K+3+s(s+1)=(s+1)D$、$2(s+1)\le D$。前轮用 $z=0$，新界用 $z=s$。判据漏掉的整数点中，$(d,k)=(2,1)$ 和从 $(D,K)$ 出发、步长 $(2,2s+1)$ 的射线强制给出三式。其余漏点由前两点的连线及射线控制。

[endpoint、unit_supply](../LeanSmallProblems/FairWeaveHull.lean) 在 $a=1$ 时给出

| 固定人数 | 三套判据允许的 $c$ |
|---|---|
| 3 | $c<5/3$，前轮为 $c<28/17$ |
| $n\ge4$ | $c\le1+2/(2n-3)$，含端点 |

三人时 $D=10,K=15$，端点会碰到未覆盖点，不能据此断言原问题端点不可取。$n\ge4$ 时上述端点确实适用于原问题，尚不知是不是最大值。

**所有人数与预算同时变化**。沿用 $C(a)=\inf_{n\ge2,k>0} R_k(a,n)$，$R_k(a,n)=(B_k(n)-an)/k$。当 $(a,0)$ 合格时，[descent、rational_endpoint、unit_endpoint](../LeanSmallProblems/FairWeaveLimit.lean) 给出等价判定。任意实 $a$ 时，端点可取等价于每一对 $(n,k)$ 都能找到严格更低的比值。非负有理 $a$（包括 $1$）时还可以要求新预算超过任意预先指定的有限上限。理由是每个固定预算都有有限人数取到最小值，可以逐个排除有限预算前缀。这个判定没有算出 $C(1)$ 或判定其可达性。

## 3. 共同改善的两个截面

每项输入是全员非空的可行起点 $X$、目标 $j$ 与观察组 $O$。无论删掉 $X_j$ 中哪至多 $k$ 件，总有某位组员严格想要剩余包，才算一次失败检查。要求同一份完整、全员非空的 PO 解，在每一组里至少严格改善一人。不同组的比较起点可以不同。一般有限清单的结论本身不要求解同时满足统一 EFk，不能用其上界直接否定原问题。

[上一轮](fair-affine.md) 的普遍系数域已经覆盖全部有限 $r\ge4$，无需逐个核验。以下固定一个参数，另一个仍取遍所有正整数。

### 固定人数

写 $x=(a-1)n$，$y=c-1$。单人或仅一次检查总可行。$n\ge2$ 时，恰好两次检查的精确条件为 $c\le4$ 且 $x+c<6$。

若 $3\le r\le n$，令 $s=r-2$。[fixed_people](../LeanSmallProblems/FairWeavePeople.lean) 给出精确条件

$$
sy\le1,\qquad
\begin{cases}
x+y<1 & s=1,\\
x+y<0,\quad x+(s-1)y<0 & s\ge2 .
\end{cases}
$$

因为 $m=n+k+d$ 的失败点恰好满足 $k<s(d+1)$，需要 $x+yk<d$。当 $y\le0$ 时看最小预算，当 $y>0$ 时看每段的最大预算，另用长程斜率。这里没有额外要求 $a\le1$。若 $n\ge4$，至少四次检查（含无限族），$c\le1$ 时也有精确答案 $x+c<1$，见 [low_slope](../LeanSmallProblems/FairWeaveSlices.lean)。必要性用 $k=1$ 时四次检查的反例，充分性来自 $m<n+k$，此时无失败检查。

### 固定预算

两次检查的精确条件为 $a\le1$ 且 $2a+ck<4k+4$。一般有限 $r\ge3$ 取 $L=\min(r,k+3)$，无限索引集取 $L=k+3$。由 [fixed_budget、fixed_infinite](../LeanSmallProblems/FairWeaveBudget.lean)，精确条件为 $a\le1$，并且对以下有限窗口内**共同改善的普遍保证不成立**的点，逐一满足严格不等式
$$
2\le n\le L,\quad 0\le d\le3k+2,\qquad an+ck<n+k+d.
$$
给定 $a\le1$，$c$ 严格小于这些失败点对应的 $(n+k+d-an)/k$ 的最小值。窗口必含两人失败点。给定 $c$，取 $a\le1$ 和所有 $a<(n+k+d-ck)/n$ 的交集。

这是有限归约。每个窗口内的整数点仍要用共同改善定理判定。两次检查已足以截断 $d$，而 $n\ge L$ 后，精确判据要么只依赖 $r$，要么已超出临界人数。窗口内部仍可能遇到下一节的未决情形。未运行枚举。

## 4. 同一族 PO 点对所有检查的约束

取 $n\ge3$，$m=n+k+d$，$t\ge1$，$(n-2)(d+1)+t\le k+1$。先构造按人 $a$ 索引的 $n$ 行完整、全员非空 PO 解 $Y^a$，再给出任意失败检查 $(X,j,O)$。记 $M$ 为没有改善该检查的行号集，按行号计数，允许结果重复。由 [rows](../LeanSmallProblems/FairWeaveRows.lean)，

$$
\boxed{|M|(t-1)+|X_j|\le k+d+1.}
$$

对 $a\in M$，$a\ne j$ 且 $|X_a|\ge t$，全市场任何至多 $t$ 件的包对他都不优于 $X_a$。每个这样的行号各有一个大小 $s=|X_j|-k$ 的剩余包，$t<s\le d+2-t$，恰好该行号对应的人在组内严格想要它。因此这些剩余包两两不同。计数式来自在同一份 $X$ 中同时支付每个未改善行号所需的额外件数，不假设不同检查共用起点。

例如 $3t>d+2$ 时，每项检查最多漏掉一行。更一般地，$t\ge2$ 时给每项检查记费用，$|X_j|\le k+t$ 时记零，否则记 $k+d+1-|X_j|$。若有限清单的总费用小于 $n(t-1)$，则至少有一行同时改善整张清单，见 [charged](../LeanSmallProblems/FairWeaveRows.lean)。这可以包含任意多项零费用检查。行的约束本身适用于任意无限族，求和判据只对有限清单陈述。

令 $N=2+\lfloor k/(d+1)\rfloor$。$n=N$ 时可取 $t=1+k\bmod(d+1)$，不限制余数。$n<N$ 时可直接取 $t=d+1$，所有未改善行号都被排除。$n=N$ 且余数小于 $\lceil d/2\rceil$ 时，无限族或有限 $r>n$ 的无条件联合分界仍有缺口。尤其 $t=1$ 时计数式不再对漏掉的行数给出有效上界。

## 5. 放宽为非严格递增

[plane_mix、plane_down](../LeanSmallProblems/FairWeavePeople.lean) 对任意固定的市场性质证明了实系数可行域向下封闭且凸。模型不需要效用严格增加，也不需要预先证明对物品数的单调性。因为一个物品数若小于等于两条供给线的凸组合，至少有一条线也能覆盖它。

[weak_extend、weak_failure、weak_outer、weak_base、weak_two](../LeanSmallProblems/FairWeaveWeak.lean) 针对包含下单调不减的自然数值效用，仍按原偏好比较全局 PO。固定有限物品集时等级可用自然数表达。对于任何 $n\ge2$，取 $m=2k+1$，所有人按件数使用同一个效用函数
$$
u(A)=
\begin{cases}
0 & |A|\le k,\\
1 & k<|A|\le2k,\\
2 & |A|=2k+1.
\end{cases}
$$
至多一人能得正效用。若此人未拿全部物品，把所有物品给他就是帕累托改善。若无人得到正效用，把所有物品给任一人即可改善。故 PO 必把物品集中给一个人。删去至多 $k$ 件后仍有其他人严格嫉妒。

两人时首次失败精确为 $2k+1$。若 $m\le2k$，给第一人最喜欢的至多 $k$ 件包 $H$，另一人收下补集。帕累托向上扩展后，从每个目标与 $H$ 的补集的交里留下所需件数，至多为 $k$，双方都接受。

对全部正人数与预算，若 $a,c\ge0$，可行必有 $a=0$ 且 $c\le2$，$a=0,c\le1$ 一定可行。$1<c\le2$ 对任意人数尚未确定。没有把非严格模型的反例用于严格模型。

## 验证与后续

代码 563e6a7，14 个 FairWeave 模块。该提交全仓 lake build 通过，原有 Erdos677.lean 第 64 行有 sorry 警告。本专题没有 sorry。[CheckWeave](../scripts/fair/CheckWeave.lean) 53 项、CheckAffine 58 项、CheckShield 27 项、CheckJoint 56 项均只依赖标准公理。合入 766020d 的 CHSH 目录更新后，复跑 FairWeaveSlices 及 CheckWeave 通过。Lean LSP MCP 使用 lean_diagnostic_messages、lean_verify 抽查，退出时报事件循环清理错误。没有运行枚举、重新做文献查重、独立 AI 复核或人工核对。

下一步值得考察两点。第一，relay_avoiding 已允许第二人保留多件，若恰好一份最优小包同时和指定人的原包、剩余包相交，单件的二选一证明不再直接适用。可以研究多行联合避开同一集合的条件。第二，临界余数为零时，rows 的计数权重消失，仍保有不同未改善行号对应不同单独见证的限制。需结合原检查的所有删除方式进一步约束这些见证。两项都尚未解决。
