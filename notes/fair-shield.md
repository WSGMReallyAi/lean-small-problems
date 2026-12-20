# 同时改变人数、预算、观察组大小与检查次数

[Teh 多人问题](https://arxiv.org/abs/2607.23367v1) · [原定义](../LeanSmallProblems/FairMany.lean) · [旧乘积界](fair-descent.md) · [前序共同改善和反例](fair-joint-region.md) · [公理清单](../scripts/fair/CheckShield.lean)

**后续进展**　[人数系数与预算系数的双向范围](fair-affine.md) 把所有正预算上的两套保证化为三条线性条件，给出有限与无限次共同改善的精确系数域，并将临界人数归约到一名指定观察者的单独见证。

## 先看原公平问题

$n$ 人、$m$ 件物品均有限，删除预算 $k$ 是正整数。效用在真包含下严格增加，允许不可比的包同价，不需要可加性。要求完整分配，帕累托最优性（PO）与所有可行分配比较，允许竞争者不分完。统一 EFk 要求对每个目标包删去至多 $k$ 件后无人嫉妒该包。每个目标的所有观察者共用同一删除集，删除仅用于比较。

对任意 $n\ge3$ 和任意 $k\ge1$，以下是**无额外偏好条件的充分保证**。

$$
\boxed{m\le n+k+\left\lfloor\frac{2k-2}{2n-3}\right\rfloor.}
$$

见 [ratio、surplus](../LeanSmallProblems/FairShieldRange.lean)，命名空间 FairMany.Atlas.Joint。可与 [peak_surplus](../LeanSmallProblems/FairSurplus.lean) 取较好者。单人总可行，两人已有[精确界](efk-threshold.md) $4k+3$。新界也适用于两人，但此时比专门结果弱。

| $n$ | $k$ | 旧乘积判据保证至 | 新公式保证至 |
|---:|---:|---:|---:|
| 3 | 19 | 33 | 34 |
| 3 | 100 | 155 | 169 |
| 4 | 100 | 140 | 143 |
| 3 | 5 | 12 | 10 |

这些是代入公式的结果。对每个固定 $n\ge3$，新公式在大预算下的系数为 $1+2/(2n-3)$，旧乘积判据为 $1+1/(n-1)$。精确地，任给想增加的件数 $b\ge1$，取

$$s\ge(n-1)(n-2+b-1)+4,\quad k=(2n-3)s+1.$$

新公式允许 $d=m-n-k=2s$。旧判据对所有 $a\ge 2s+1-b$ 都有
$\operatorname{peak}(n,a)(a+1-\operatorname{peak}(n,a))>k+2$，其中 $\operatorname{peak}(n,a)=\min(n-1,\lfloor(a+1)/2\rfloor)$。所以新界至少多覆盖 $b$ 件。见 [gain](../LeanSmallProblems/FairShieldPhase.lean)。这一比较不声称解的真实阈值已确定。人数大或预算小时仍需保留旧界。尤其尚未解决所有 $n,k$ 的 $n+2k$，三人十三件、$k=5$ 也未由此解决。

## 同一份解同时改善多少组

一次检查选全员非空的可行起点 $X$、目标人 $j$、观察组 $O$。若任意删去至多 $k$ 件，总有某位组员严格偏好剩余包胜过其起点包，就称检查失败。这位组员可以随删除方式改变。要求同一份完整、全员非空、统一 EFk 且全局 PO 的分配 $Y$，对每次失败检查都满足

$$\exists i\in O,\qquad u_i(Y_i)>u_i(X_i).$$

只要求每组一人严格改善。以下 $r$ 表示检查次数。新变量 $h$ 表示每次检查至少有多少位**目标人以外**的观察者。写 $m=n+k+d$，$d\ge0$。下列整族结论直接对所有合格的 $X,j,O$ 量化，可同时用于任意有限或无限索引族。所有检查共用市场和偏好。

* **观察组较大时**，若 $d\ge1$，$1\le h\le n-1$ 且
  $$(2n-3)d+2(n-h)\le2k,$$
  则一份解同时改善所有 $|O\setminus\{j\}|\ge h$ 的失败检查。见 [simultaneous](../LeanSmallProblems/FairShieldRange.lean)，其 Lean 形参 r 在这里指 $h$。取 $h=n-1$ 得到上面的新公平保证，因为若 $Y$ 自身有失败目标，它就得严格改善自己。
* **任意观察组**，$n\ge3$ 时包括 $d=0$，下式即充分。
  $$(n-2)(d+1)+\lceil d/2\rceil\le k.$$
  见 [rescue、any_groups](../LeanSmallProblems/FairShieldEdge.lean) 和 [enough](../LeanSmallProblems/FairShieldPhase.lean)。由前序同偏好的单人观察组障碍，必要条件为 $(n-2)(d+1)\le k$，见 necessary。反例甚至允许把所有起点取为 PO。

令 $N=2+\lfloor k/(d+1)\rfloor$。对固定 $k,d$，每个人数取相应的 $m=n+k+d$。对上述任意观察组的整族要求，$3\le n<N$ 总有保证，$n>N$ 总有反例。$n=N\ge3$ 且 $k\bmod(d+1)\ge\lceil d/2\rceil$ 也有保证。于是只剩至多一个人数未判定，见 gap、phase。Lean 中普遍取值命题用自然数效用，正向直接对任意线性序，反例用自然数即可。

特别地，**当 $m=n+k$ 时，整族要求精确等价于 $n\le k+2$**，见 edge_iff。只要求原问题时同一件数任意 $n$ 都有解。这里固定人数，和[前序对全部人数一起保证时的障碍](fair-joint-region.md)相容。

### 只指定 $r$ 次共同改善

在这个问题里，仍要完整、全员非空和全局 PO，不另加统一 EFk。设 $r,n\ge3$。除下列条件同时成立的情形外，[finite_phase](../LeanSmallProblems/FairShieldPhase.lean) 得到精确判据

$$\min(n,r)\le 2+\lfloor k/(d+1)\rfloor.$$

可能的例外必须满足 $r>n=N$ 且 $k\bmod(d+1)<\lceil d/2\rceil$。当 $r\le n$，直接用[上轮的 sharp](../LeanSmallProblems/FairJointSharp.lean)。当 $r>n$，必要性由重复检查把 $n$ 次反例延长，充分性来自本轮较强的整族结果。$d=0$ 时无例外，见 arity。一次、两次和两人的单独界见[前序笔记](fair-joint-region.md)。若用物品系数 $m=n+\lfloor ck\rfloor$，在 $\lfloor ck\rfloor\ge k$ 时直接代 $d=\lfloor ck\rfloor-k$。若 $m<n+k$，全员非空时没有失败检查。

## 证明要点

### 观察者自己的包也占空间

记 $L=d+1$。若检查失败，目标包大小为 $k+s$，则 $1\le s\le L$。任意非目标人的包 $B$ 满足 $s+|B|\le L+1$，因为还要给另外 $n-2$ 人各留一件。任意两名非目标人的包合计至多 $L+2-s$。

取 $t=\lceil(L+1)/2\rceil$。第一人从全部物品中拿最喜欢的 $t$ 件包，其后 $n-2$ 人依次从余物中选最喜欢的 $L$ 件包，最后一人拿所有剩余物品 $V$。记所得分配为 $Z$，用 [extend_face](../LeanSmallProblems/FairAtlasFaces.lean) 取不降低任何人效用的全局 PO 分配 $Y$。数值条件确保 $|V|\ge L+1$。

假设某次失败检查无人改善。从目标中找到 $s$ 件都属于 $V$ 即矛盾。后选的每位观察者都不偏好它胜过自己的参考包。第一位在 $s\le t$ 时也一样。若 $s>t$，第一位若为非目标观察者，其原包少于 $t$ 件，已经严格改善。目标人本来就不会更喜欢自身包的子集。见 [guards.hit](../LeanSmallProblems/FairShieldPool.lean) 和 [serial](../LeanSmallProblems/FairShieldSerial.lean)。

### 观察人数如何抵扣删除数

记 $P=t+(n-2)L$ 为 $V$ 外物品总数。当 $d\ge1$，未改善的非目标观察者中，原包完全落在 $V$ 的至多一人。否则两人的原包分别至少有 $t$ 和 $L$ 件，超过合计上限 $L+2-s$。因此至少 $h-1$ 件互异的 $V$ 外物品已在目标包之外。只需 $P\le k+h-1$ 就能在目标包里留下 $s$ 件属于 $V$ 的物品。代入 $L,t$ 恰为 simultaneous 的条件。见 [triple_size、stock_room、guards.wide](../LeanSmallProblems/FairShieldCount.lean)。

### 任意组还可以再省一件

现在只知至少一名非目标观察者。允许 $P\le k+1$。若目标中不足 $s$ 件来自 $V$，它必须包含整个 $V$ 的补集。最后一人若为非目标观察者，其原包包含于 $V$，又至多 $L$ 件，故严格改善。其他观察者可以共同检验倒数第二人所选包的任意 $s$ 件，因为整个包都在目标里。所有中间人选择时这份包仍可用。第一人的论证和之前相同。由此得到 rescue，也处理了 $L=1$。

## 验证和后续

代码 2862283。六个 FairShield 模块共 27 项定理和引理，全仓 lake build、[CheckShield](../scripts/fair/CheckShield.lean) 和前序 [CheckJoint](../scripts/fair/CheckJoint.lean) 均通过，只有标准公理。全仓既有 Erdos677.lean 第 64 行有 sorry 警告。使用 Lean LSP MCP 的 lean_diagnostic_messages 和 lean_verify 抽查。没有枚举、重新查重、独立 AI 复核或人工核对。

下一步研究 $n=N$ 且余数小的情况。若目标包避开两件以上先选物品，倒数第二包未必完整落入目标。需要让多位后选者共同接受替换包，或从不同选择次序得到相容的改善。对于原问题还可利用全员观察的额外信息。任意观察组的坏例不能排除原问题有解。
