# 任意次共同改善的精确分界与公平分配的整族判据

[Teh 多人问题](https://arxiv.org/abs/2607.23367v1) · [上一轮的帕累托前沿](fair-atlas.md) · [原问题已有的数值保证](fair-descent.md) · [两人精确阈值](efk-threshold.md) · [Lean 公理清单](../scripts/fair/CheckJoint.lean)

**后续进展**　[同时改变人数、预算与观察组](fair-shield.md) 给出任意 n≥3 的统一 EFk 与全局 PO 新下界 n+k+⌊(2k−2)/(2n−3)⌋，可与乘积界取较好者。任意观察组的整族保证对每组 k、d 至多剩一个人数未判定。

## 同时放开预算、检查次数和件数

有 $n\ge1$ 人，$m\ge0$ 件不可分物品，效用随真包含严格增加，不可比物品包可同价，删除预算 $k\ge1$。删除只用于比较。每份可行分配中各人的包互不相交，允许尚有物品未分。PO 对所有可行竞争分配检验。全员非空指每个人至少有一件。

一次失败检查给出全员非空的可行起点 $X^t$、目标 $j_t$ 和观察组 $O_t$。任意从 $A_t=X^t_{j_t}$ 删至多 $k$ 件的方式，都有人 $i\in O_t$ 严格偏好剩余包胜过 $X^t_i$。见证人可依赖删除方式。各次检查使用同一套偏好，起点和观察组允许重复、交叠。

**共同改善**要求有同一份完整、全员非空的全局 PO 分配 $Y$，满足

$$\forall t,\quad \exists i\in O_t,\qquad u_i(Y_i)>u_i(X^t_i).$$

每组只要求一人严格改善。其他人可能受损。$Y$ 本身的统一 EFk 另行检查。

写 $m\le n+Q$。给定 $k$ 和正检查次数 $r$，要对所有有限正人数、所有这样的物品数、偏好和 $r$ 次失败检查保证共同改善，**充要条件**如下。Lean 命名空间为 FairMany.Atlas.Joint。

| 次数 | 可保证的最大 $Q$ | Lean |
|---|---|---|
| $r=1$ | 不设上限 | [single](../LeanSmallProblems/FairJointSmall.lean) |
| $r=2$ | $4k+1$ | [two_iff](../LeanSmallProblems/FairJointLimit.lean) |
| $r\ge3$ | $k-1+\lfloor k/(r-2)\rfloor$ | [across_many、at_two](../LeanSmallProblems/FairJointRegion.lean) |

这里对人数取普遍量词。若固定 $n$，两次的分界对每个 $n\ge2$ 都精确。三次以上的分界对每个 $n\ge r$ 都精确。$3\le n<r$ 时正向仍成立，未声称固定人数下必要。两人任意非空有限族可压成两项。起点要求全员非空，故 $m<n$ 时没有这样的非空测试族。Lean 中普遍保证用自然数值效用表述。正向实际适用于线性序值域，反例用自然数值。也可逐人对有限包集的效用排序编码。

若 $m\le n+\lfloor ck\rfloor$，对上表直接代 $Q=\lfloor ck\rfloor$。两次允许 $c<4+2/k$，三次以上允许 $c<1+\lfloor k/(r-2)\rfloor/k$。例如 $k=5$ 时，两次最多多 21 件，三次 9 件，四次 6 件，五次到七次 5 件，八次以后 4 件。这里的代入和实数端点是公式推论。正整数 $k$ 任意变化时，两次允许的最大固定系数为 4，三次需 $c<2$，四次及以上在 $k=1$ 已需 $c<1$。

### 把三项要求合成同一命题

[together、together_iff、coefficient](../LeanSmallProblems/FairJointScale.lean) 要求对固定正 $k$、任意人数和 $m\le n+Q$，同一份完整 PO 分配必须满足统一 EFk，又要共同改善给定的所有失败检查。有足够物品时还要求全员非空。检查族可以为空，也可无限索引。

$$
\boxed{\operatorname{together}(k,Q)\ \Longleftrightarrow\ Q<k.}
$$

写 $c=p/b\ge0$，$b>0$，令 $Q=\lfloor pk/b\rfloor$，条件等价于 $p<b$。即使只考虑所有有限非空测试族，分界也相同。当 $Q<k$，全员非空时任何包至多 $k$ 件，根本没有失败检查。$m<n$ 时调用已有的小件数保证。反向取 $Q=k$ 允许的 $n=r=k+3$ 和 $m=n+k$，下面的同偏好市场已经阻止共同改善。它还排除了放弃公平性要求、只求共同改善的做法。

**这里有严格的逻辑区别。** 在 $m=n+k$，[extra_goods](../LeanSmallProblems/FairTwoExtra.lean) 仍保证每个市场存在统一 EFk 与 PO 解。上述反例否定了把任意观察组的整族改善当成必要条件的方案。原问题只要求存在一份公平且 PO 的分配。对原问题单独取系数，任意大的固定 $c$ 也行不通，因为 $n=2$ 时首次失败是 $4k+4$。一般 $m\le n+2k$ 仍仅对 $1\le k\le4$ 得到任意人数的无条件保证。

## 三次及以上为什么出现这个分界

对固定 $m=n+q$，令 $L=\max(q+1-k,0)$。全员非空时每个目标至多 $q+1$ 件。令 $d_t=|A_t|-k$。为每项选一个观察组内的非目标成员，称其起点包为 $B_t$，大小记为 $b_t$。不要求此人见证每种删除。由全员非空有

$$1\le d_t\le L,\qquad b_t+d_t\le L+1.$$

因此有两种可供选择的改善包。可以从 $A_t$ 取任意 $d_t$ 件，然后选择一位仍嫉妒的观察者。也可以给预选成员 $B_t$ 再加任一新物品。

### 只替换一次就能解决全部检查

假定 $(r-2)L\le k$ 且 $r\ge3$。取 $d_t$ 最大的一项 $t$，先预留 $B_t$，其他项从各自的目标中选 $d_s$ 件，要求两两不交。此时

$$
 (r-2)d_t+b_t\le k+1,\qquad (r-1)d_t+b_t\le q+2 .
$$

若 Hall 条件失败，取一个缺口子族，去掉 $t$ 后记为 $V$，原子族涉及的物品并集为 $U$。对每个 $i\in V$ 有

$$
 k+d_i\le |U| < \sum_{j\in V} d_j + b_t
 \le d_i+(r-2)d_t+b_t\le d_i+k+1.
$$

整数性迫使 $|U|=k+d_i$，且 $V$ 含全体其他项，它们的目标完全相同，件数均达到最大，$B_t$ 也包含在这个共同目标中。若原缺口不含 $t$，去掉式中的 $b_t$ 即矛盾。因为至少有两个相同的其他目标，任选一个改作预留项。再度失败将迫使它的非空原包包含在另一个与自己目标相同的目标中，和原分配可行性矛盾。见 [blocked、pivot](../LeanSmallProblems/FairJointPivot.lean)。

预留原包和所有其余剩余包总计至多 $q+2$ 件。$n\ge3$ 时可再给预留者添一件。对同一人见证的多项只保留其效用门槛最高的一项，所需的额外件数不增加。用[参与集投影](fair-atlas.md)补齐全员并扩展到全局 PO。见 [pack](../LeanSmallProblems/FairJointRaise.lean) 和 [many](../LeanSmallProblems/FairJointMany.lean)。

### 越界时的同偏好反例

设 $n\ge r\ge3$ 且 $(r-2)L>k$。取 $q+1=k+L$ 件组成公共包 $A$，在外面取单件 $g$。所有人使用相同的严格递增效用，按以下优先级从高到低分档，每档内按总件数递增。

1. 含整个 $A$。
2. 含至少 $L$ 件 $A$ 内物品。
3. 含 $g$。
4. 其余。

选 $r$ 位不同观察者，每次仅一位。为每位安排一份全员非空 PO 起点，他拿 $g$，另一人拿 $A$，其他人各得一件。这样的起点可由前沿投影构造，因为要保住大包持有人和单件持有人的效用，就必须保住这两个包。删去至多 $k$ 件，剩余包仍严格胜过 $g$。

任何共同改善中最多一人拿 $g$，其余至少 $r-1$ 人各要 $L$ 件公共物品。但 $(r-1)L>k+L=|A|$。这甚至排除了只要求所有指定者弱保住门槛的可行分配。[start、without](../LeanSmallProblems/FairJointToken.lean) · [obstruction、sharp](../LeanSmallProblems/FairJointSharp.lean)

例如 $q=2k$，只需三人、三次起点，$A$ 有 $2k+1$ 件，另有 $g$ 和一件普通物品。除了拿到 $g$ 的至多一人，另外两人合计要 $2k+2$ 件公共物品。$k=5$ 时即十一件无法同时供给两份六件。

## 两次检查的非对称精确界

两次预算分别为 $a,b>0$ 时，精确条件是 $q\le2a+2b+1$，对任何 $n\ge2$ 成立。用 $A,C$ 表示目标，$B,D$ 表示所选两位非目标观察者的原包，令 $d=|A|-a$、$e=|C|-b$。交换两次检查的顺序，可假定 $d\ge e$。

* 若 $|B\cap C|\le b$，可以保留 $B$，从 $C$ 选 $e$ 件，再给 $B$ 加一件。总件数上界来自 $|A|+|B|\le q+2$。
* 否则 $|B|\ge b+1$，$|A\cap C|<e$。若 $e\le a+b+1$，两份剩余包可以同时取到，因为交集至多 $a+b$，总需求也至多 $q+2$。
* 余下情形 $e\ge a+b+2$，件数界迫使 $q=2a+2b+1$，$|B|=b+1$，$B\subseteq C$。于是 $B,D$ 不交，且有空间各添一件。

反向例子在 $q+2$ 件的物品集 $K$ 上取 $|B\cap D|=1$、$|B\setminus D|=b+1$、$|D\setminus B|=a+1$，其余多于 $a+b$ 件。取 $A=K\setminus B,C=K\setminus D$。第一人的效用按三档排序，最高档从 $A$ 至多缺 $a$ 件，其次含 $B$，其他最低，档内按件数排序。第二人用 $C,D,b$ 同法。两份起点分别让第一人拿 $B$、第二人拿 $A$，以及第二人拿 $D$、第一人拿 $C$。其余人分配 $K$ 外的单件。两个改善包不论取哪一档，都因对应区域件数不足而无法不交。反向只需可行的全员非空起点，未要求这两份起点都是 PO。

[不交选择](../LeanSmallProblems/FairJointTwo.lean) · [双检查正向](../LeanSmallProblems/FairJointDouble.lean) · [四块冲突](../LeanSmallProblems/FairJointCells.lean) · [double_iff](../LeanSmallProblems/FairJointLimit.lean)。$n=2$ 时分界与[原两人公平阈值](efk-threshold.md)吻合。两人时组内的目标本人始终不会严格嫉妒自己的剩余包，故任意非空有限族只需保留每位非目标观察者门槛最高的一次，见 [small_population](../LeanSmallProblems/FairJointSmall.lean)。

## 整族检查的三个版本

**任意观察组。** 对给定参与集 $S$，先取该参与集上所有全局 PO 效用向量。每次检查排除的向量是 $O_t$ 上逐坐标不超过该次起点的那些向量。共同改善恰当且仅当这些集合没有覆盖整个前沿。这个等价关系允许无限指标集。

**全员观察。** 若观察组是所有人，一个可行起点只能排除与自己完全等效用的 PO 向量，否则它严格支配了 PO 点。因此共同改善等价于至少漏掉一个 PO 向量。全员非空且 $m>n$ 时，上一轮的峰值机制给出至少 $n$ 个不同向量，故任意 $r<n$ 份可行起点一定能共同改善，$c$ 可以任意大。甚至无需失败假设。见 [cover_iff、all_iff、peaks、few](../LeanSmallProblems/FairJointCover.lean)。这说明把所有观察组强行换成全员会改变问题。

**单人观察。** 任意多次个人失败可按观察者压成至多 $n$ 次，每人只保留本人效用最高的起点。有限市场只有有限多份不同起点，因此无限重复也适用。对固定 $n\ge3$，要对所有偏好同时严格超过每个人在全部个人失败起点的本人效用，充要条件是

$$(n-2)\max(q+1-k,0)\le k.$$

这是 [worst_iff](../LeanSmallProblems/FairJointIndividual.lean)。正向取到的同一份完整全员非空 PO 分配必满足普通 EFk，否则它也得严格改善自己。特别地，三人时 $3\le m\le2k+2$ 保证普通 EFk 与 PO。更少物品由原有保证覆盖。普通 EFk 允许各个观察者使用不同删除集。上述必要性针对同时超过所有个人失败门槛，未主张普通 EFk 本身的精确界。

## 原公平问题怎样准确转成整族问题

直接把所有失败分配放入全员观察族可能过强，因为[同一个效用向量的不同分配可以有不同预算](fair-scene.md)。给定任意检验性质 $P$，保留那些完整分配 $X$，使得每个与 $X$ 逐人效用相同的完整重组都不满足 $P$。记所得集合为 $H$。不要求 $X$ 是 PO，也不要求全员非空。

[family、uniform](../LeanSmallProblems/FairJointFamily.lean) 证明

$$
\begin{aligned}
 &\exists Y\text{ 完整且 PO},\quad P(Y)\\
\iff{}&\exists W\text{ 可行},\quad \forall X\in H,\ \exists i,\ u_i(W_i)>u_i(X_i).
\end{aligned}
$$

必要性由 PO 给出。反向把 $W$ 向上扩展到完整 PO，如果其效用向量没有合格重组，扩展点自己也属于 $H$，与严格改善矛盾。等效用重组仍然 PO。右边完全不用预先计算 PO。取 $P$ 为统一 EFk 并量化小于 $2^m$ 的自然数效用排序，就得到原普遍保证的充要条件。

还有一个计数推论。若无解，从 $H$ 中选出足以阻止共同改善的最小子族，所需项数恰为所有不同 PO 效用向量的总数。下界来自全员观察每项至多排除一个向量，上界来自每个向量选一份代表。见 family_size、exact_size。由[前沿计数](fair-atlas.md)，$m>n$ 时至少需要 $n2^{n-1}$ 项。这里包括有空包的向量，和固定全员非空时的 $n$ 个向量下界有不同的范围。

下一步应直接研究哪些 PO 向量的全部重组都失败。任意观察组的三项障碍已经存在，不能把排除这种障碍当作原问题的必要步骤。

## 验证

代码 fc94426，15 个新增 Lean 模块。全仓 lake build 通过，既有 Erdos677.lean 第 64 行有 sorry 警告。新增模块无占位证明。[CheckJoint](../scripts/fair/CheckJoint.lean) 56 项、[CheckAtlas](../scripts/fair/CheckAtlas.lean) 54 项只有标准公理或无公理。用 Lean LSP MCP 的 lean_diagnostic_messages、lean_verify 抽查，未枚举、独立复核或重新查重。
