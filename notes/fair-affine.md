# 人数系数与预算系数的双向范围

[Teh 多人问题](https://arxiv.org/abs/2607.23367v1) · [原问题](../LeanSmallProblems/FairMany.lean) · [首次失败](fair-join.md) · [旧乘积判据](fair-descent.md) · [整族检查](fair-shield.md) · [Lean 公理检查](../scripts/fair/CheckAffine.lean)

**后续进展**　[两人选包与 PO 族](fair-weave.md) 给出第三套无条件判据，更新固定人数的系数端点，补充共同改善的两个截面与非严格单调模型。下文保留两套旧判据的独立结论。

人数 $n\ge1$、物品数 $m\ge0$ 有限，删除预算 $k\ge1$。效用随真包含严格增加，不可比的包允许同价。系数 $a,c$ 取非负实数，供给要求为
$$m\le an+ck,\qquad\text{即}\quad m\le\lfloor an+ck\rfloor.$$
对总和取整一次。若先分别取整，非整数 $a$ 可能给出不同答案。

**原问题**要求完整分配、全局帕累托最优（PO）和统一 EFk。PO 与所有可行分配比较。每个目标包可仅在比较时删去至多 $k$ 件，所有观察者共用这一删除集。**共同改善**另有失败检查作为输入，定义见第 3 节。两个问题的反例不能混用。

## 1. 原问题的精确双向表达式

令 $B_k(n)$ 为 $n\ge2$ 时首次存在反例的物品数。一个系数对对任意有限人数、任意正预算都有保证，当且仅当

$$\forall n\ge2,\ k\ge1,\qquad an+ck<B_k(n).$$

由此得到向下封闭的凸域。对固定 $a$ 和固定 $c$ 分别用

$$C(a)=\inf_{n,k}\frac{B_k(n)-an}{k},\qquad
A(c)=\inf_{n,k}\frac{B_k(n)-ck}{n}.$$

两个下确界都取上式的指标范围。给定 $a$，先检查 $(a,0)$。若不合格，则没有非负 $c$。合格时，允许 $0\le c<C(a)$，并且**当且仅当没有有限的 $(n,k)$ 取到该下确界时**也允许 $c=C(a)$。给定 $c$ 则先检查 $(0,c)$，将 $C(a)$ 换为 $A(c)$，完全同理。见 [fair_iff、mix、dual、budget_section、people_section](../LeanSmallProblems/FairAffineDual.lean)。这个表达式仍依赖未知的 $B_k(n)$，未算出原问题的完整数值边界。

令 $\rho_k=\inf_{n\ge2}B_k(n)/n$。由 [axis、outer](../LeanSmallProblems/FairAffineDual.lean) 与 [base、interpolate](../LeanSmallProblems/FairAffineSlope.lean) 得

* $(a,0)$ 合格恰当 $a\le\rho_1$ 且没有有限人数满足 $an=B_1(n)$。
* 必须 $a\le\rho_1\le2$、$c\le4$，且 $(2,4)$ 不允许。两人首次失败是 $4k+4$。
* $a\le1,\ c\le1$ 整个闭方块合格。$0\le c\le1$ 时，$a<(1-c)\rho_1+c$ 也合格。插值使用 $B_k(n)\ge\rho_1 n$ 及 $B_k(n)>n+k+1$。
* 特别地 $1\le C(1)\le4$。未判定 $(1,2)$ 对所有人数和正预算是否合格。

### 固定预算能消掉多少人数

固定 $k$，令 $R_k(a,n)=(B_k(n)-an)/k$。[window、density_window、explicit_window、rational_window、original_window](../LeanSmallProblems/FairAffineWindow.lean) 证明

1. 若 $a<\rho_k$，存在有限 $n_*$ 使全部人数上的允许范围为 $c<R_k(a,n_*)$。可取 $(\rho_k-a)n_*\le4k+4-2a$。若 $a>\rho_k$，没有非负可行 $c$。
2. 若 $a<1$，不需要知道 $\rho_k$，只需考虑
   $$2\le n\le\left\lfloor\frac{3k+2-2a}{1-a}\right\rfloor.$$
   这是由 $B_k(n)\ge n+k+2$ 和 $B_k(2)=4k+4$ 比较得到的有限截断。
3. 若 $a=p/q$，$q>0$，且 $c=0$ 在该预算下可行，则即便 $a=\rho_k$，也必有有限人数取到最小值。因为 $qB_k(n)-pn$ 是正整数。特别地，$a=1$、固定 $k$ 时实数 $c$ **只有上确界，没有最大值**。若只允许整数系数，则最大值为 $\lceil R_k(1,n_*)\rceil-1$。所有预算同时变化时，有限人数取到每个单独预算的最小值仍不能保证存在一个预算取到全体下确界。

## 2. 无需未知阈值的三条线性保证

固定任意 $n\ge3$，对**所有**正整数预算同时保证。设

$$s=n-2,\quad D=2s(s+1)+7,\quad K=\frac{(2s+1)D+1}{2}.$$

只要下面三式同时成立，原问题就有解。

$$\boxed{\begin{aligned}
(a-1)n+(c-1)&<2,\\
(a-1)n+(c-1)K&<D,\\
(c-1)(2n-3)&\le2 .
\end{aligned}}$$

固定 $a$，依次对 $c$ 取上界 $1+2-(a-1)n$、$1+(D-(a-1)n)/K$、$1+2/(2n-3)$，前两条严格。固定 $c$，先验第三条，再对 $a$ 取严格上界 $1+\min(3-c,D-(c-1)K)/n$。因此只要给定任意一边就能直接求另一边的保证范围。$n=2$ 单用 $B_k(2)=4k+4$，得到 $c\le4$ 和 $2a+c<8$。单人无上限。

在 $a=1$ 时，三式等价于 $c<1+D/K$。还有逐实例的写法
$$m<n+(1+D/K)k\quad\Longrightarrow\quad\text{统一 EFk 与 PO 同时可得}.$$
例如三人时 $D=11,K=17$，对任意预算只要 $17m<51+28k$ 即可。四人时 $D=19,K=48$。见 [unit_weight、strict_supply、three_all](../LeanSmallProblems/FairAffineSlope.lean)。

### 为什么只需两点和一条斜率

[certified、small_hull、ray_fails、envelope_iff、envelope_fair](../LeanSmallProblems/FairAffineHull.lean) 证明这三式对**两套已证判据的并集**恰好必要且充分。对原问题只主张充分。写 $d=m-n-k\ge0$，$p=\min(n-1,\lfloor(d+1)/2\rfloor)$。使用的两套判据为

$$
[d\le k,\quad p(d+1-p)\le k+2]
\quad\text{或}\quad (2s+1)d+2\le2k.
$$

若两套都不接受，则 $d\ge2$。在 $2\le d\le D$ 上，必有
$$(D-2)(k-1)\le(d-2)(K-1).$$
当 $d>k$，用 $k\le d-1$ 即可。否则 $k\le p(d+1-p)-3$。固定该点对应的 $p$，这个关于 $d$ 的一次函数在 $2,D$ 两端分别不超过 $1,K$，故不超过两点连线。对 $d\ge D$ 则用 $2k\le(2s+1)d+1$。投影到 $d\le(a-1)n+(c-1)k$ 即得三式。反向的判据失败点为 $(d,k)=(2,1)$，以及所有 $(D+2v,K+(2s+1)v)$，$v\ge0$。后一族同时给出第二个接触点和极限斜率。判据失败点不代表找到了市场反例。

## 3. 共同改善的完整系数域

一次失败检查给出一份全员非空的可行起点 $X$、一名目标人 $j$、一组观察者 $O$。无论从 $X_j$ 删去至多 $k$ 件，仍有人严格偏好剩余包胜过自己的 $X_i$。要求同一份完整、全员非空的 PO 分配 $Y$，每次检查至少有一位组员满足 $u_i(Y_i)>u_i(X_i)$。各次检查可以重复，见证人可以因删除方式而不同。这里只要求改善，有限次不另要求 $Y$ 自身公平。

对**所有人数和正预算**，给定次数时以下均为充要条件。自然数值效用用于陈述普遍保证，有限包集上的任意线性序值可按每人的有限效用排序编码。若 $m<n$，没有全员非空的检查起点。

| 失败检查次数 | 允许的非负 $(a,c)$ |
|---|---|
| 一次 | 全部 |
| 两次 | $a\le1,\ c\le4$ |
| 三次 | $a\le1,\ c\le2,\ c-2<3(1-a)$ |
| $4\le r<\infty$ | $a\le1,\ (r-2)(c-1)\le1,\ (r-3)(c-1)<r(1-a)$ |
| 同时覆盖所有有限次数，或固定任意无限索引集 | $a\le1,\ c\le1$，去掉 $(1,1)$ |

[一次与两次](../LeanSmallProblems/FairAffinePlane.lean) · [三次及以上](../LeanSmallProblems/FairAffineFinite.lean) · [无限索引族](../LeanSmallProblems/FairAffineInfinite.lean)

例子取 $r\ge4$。给定 $a\le1$，要求 $c\le1+1/(r-2)$ 且 $c<1+r(1-a)/(r-3)$。反过来给定 $c\le1+1/(r-2)$，要求 $a\le1$ 且 $a<1-(r-3)(c-1)/r$。某一条严格上界与非严格上界相等时仍用严格上界。

**必要性**来自重复两次检查，及 $n=r$ 的同偏好反例。令 $k=(r-2)t$，$d=t$，取遍正 $t$ 得斜率。$r\ge4$ 时另取 $k=r-3,d=0$，三次时取 $k=d=1$，得到严格边界。**充分性**的关键在于 $m=n+k+d$ 且 $n\ge3$ 时，系数条件推出
$$ k>(r-2)d+\min(n,r)-3.$$
当 $n\ge r$，这正好达到旧精确界。当 $n<r$，多出来的 $(r-n)d$ 足以支付上轮的 $\lceil d/2\rceil$。这解释了为何固定整数点尚有空白，任意实系数的普遍保证仍能完全判定。

无限行的整体系数保证仅涉及 $m<n+k$，没有非空失败检查。它也适用于另要求统一 EFk 的整族问题。该行排除 $(1,1)$，而原公平问题允许 $(1,1)$。不能因此缩小原问题的系数域。

## 4. 固定整数点、无限族与临界人数

固定 $m=n+k+d,\ d\ge0$。当 $n\ge2$ 时，一次检查不限制 $d$，两次恰当 $d\le3k+1$。当 $n=2$ 时，任意至少两项的有限族和任意无限族都用这个界。见 [one_test、two_tests](../LeanSmallProblems/FairAffineArity.lean)、[pair_population](../LeanSmallProblems/FairAffineFamily.lean) 和 [small_population](../LeanSmallProblems/FairJointSmall.lean)。

**无限族消去**。对任意固定有限市场，$m\ge n\ge1$ 时，以下三个普遍保证等价。

1. 对某一固定的无限索引集，每个这样的失败检查族都可共同改善。
2. 只要求一类有限清单能共同改善，索引可以取所有候选分配函数 $I\to\mathcal P(G)$。
3. 存在同一份完整、全员非空、统一 EFk、全局 PO 的分配，同时改善所有可能的失败检查。

见 [candidates、infinite_iff](../LeanSmallProblems/FairAffineFamily.lean)。有限清单可通过重复嵌入无限族。若第三条失败，对每个候选 PO 解取一个它改善不了的失败检查，其他位置用某个合格候选的检查填充。这样可行是因为任何能改善全部检查的候选已经统一 EFk，否则它得改善自身。对有限清单的共同改善解将被自己位置的检查排除。归约不依赖索引集是可数还是不可数，所用的是有限市场。

**临界人数**。设 $n\ge3$，令 $N=2+\lfloor k/(d+1)\rfloor$。对无限族，除 $n=N$ 且 $k\bmod(d+1)<\lceil d/2\rceil$ 以外，精确判据为 $n\le N$。对 $r\ge3$ 次有限族，判据为 $\min(n,r)\le N$，未决区域还须有 $r>n$。见 [infinite_phase](../LeanSmallProblems/FairAffineArity.lean) 和 [finite_phase](../LeanSmallProblems/FairShieldPhase.lean)。$d=0$ 时没有例外。

### 不限余数的指定观察者归约

[reserve_first](../LeanSmallProblems/FairShieldSerial.lean) · [width_pivot、critical、omit_pivot、fair_pivot、frontier_interval](../LeanSmallProblems/FairAffinePivot.lean)

当 $n=N$ 时，令 $t=1+k\bmod(d+1)$。**事先任选**一人 $p$。有同一份完整全员非空 PO 分配 $Y$，使每次没能改善的失败检查都满足以下全部条件。

* $p\in O\setminus\{j\}$。原包 $X_p$ 至少 $t$ 件，且对 $p$ 不劣于全市场任何至多 $t$ 件的包。
* 有 $A\subseteq X_j$，记 $s=|A|=|X_j|-k$。必有
  $$t<s\le d+2-t.$$
* 在这同一份 $A$ 上，恰好只有 $p$ 这一位组员严格偏好它胜过自己的起点包。未声称他在每种删除下都是唯一见证人。

因此，一旦能指定一人排除这种情形，整个检查族都可共同改善。例如每种精确剩余包都有至少两人严格想要，或某一人从未单独见证上述大小的剩余包。若只求原公平问题，只需在全员观察、起点本身为完整全员非空 PO 时排除这种见证。若 $d=1$ 且余数为零，剩余可能性要求该人恰好拿一件全局最爱的单件，并独自严格偏好某份双件包。

更一般地，对至少有 $h$ 名非目标观察者的检查，$0\le h<n$，可任选正整数 $t$ 满足下列任一条件，得到相同归约。

$$
\begin{aligned}
 (n-2)(d+1)+t&\le k+1,\\
 \text{或}\quad (n-2)(d+1)+t+1&\le k+h,\qquad t\ge2,\ d\ge1 .
\end{aligned}
$$

先给 $p$ 全局最好的 $t$ 件包，其余人在剩余物品中依次取最好的 $d+1$ 件，最后一人收下余物。扩展到 PO 后，如能从目标包在余物中取足 $s$ 件，其他人都接受。否则第一条件下目标包必须包含余物外的全部物品，改用倒数第二份包，最后一人如果是非目标观察者就已改善。第二条件下用未改善者中至多一人原包完全在余物里的计数排除此分支。故能找到只有 $p$ 仍嫉妒的 $A$。他已受最好的 $t$ 件包保护，强制得到上述区间。

原公平问题可取 $h=n-1$ 和 $t=k-(n-2)d\ge2$，此时第二条件成立。若 $2t\ge d+2$，区间为空，恢复上轮的无条件数值界。否则得到每个指定人对应的 PO 点和全部失败目标的限制。不同指定人所用的 PO 点可不同。这没有消掉所有临界余数，也没有证明原问题任意 $n,k$ 的 $n+2k$。

## 验证和后续

Lean 代码 e6c8207，十个 FairAffine 模块及 FairShieldSerial 中抽出的 reserve_first。全仓 lake build 通过。既有 Erdos677.lean 第 64 行仍有 sorry 警告。[CheckAffine](../scripts/fair/CheckAffine.lean) 58 项、[CheckShield](../scripts/fair/CheckShield.lean) 27 项、[CheckJoint](../scripts/fair/CheckJoint.lean) 56 项只用标准公理。Lean LSP MCP 使用 lean_diagnostic_messages、lean_verify 抽查，退出时客户端报异步事件循环清理警告。未枚举、重新查重、独立 AI 复核或人工核对。

下一步可比较不同指定人对应的 PO 点，研究单独见证能否在同一组效用下界上同时成立，特别是 $n=N$ 且余数较小时。原问题的系数上确界还需要更强的 $B_k(n)$ 估计。两套判据对大人数的斜率趋于一，单靠它们无法证明统一大于一的预算系数。
