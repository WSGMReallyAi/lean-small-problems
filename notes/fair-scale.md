# 按偏好打分、整层并列与任意删满预算的公平性

[多人问题](https://arxiv.org/abs/2607.23367v1) · [势函数的来源与旧用法](fair-envelope.md) · [上轮多层件数](fair-ladder.md) · [主判据](../LeanSmallProblems/FairScaleTest.lean) · [例子](../LeanSmallProblems/FairScaleBonus.lean) · [公理检查](../scripts/fair/CheckScale.lean)

## 1. 范围

有限非空人群，有限物品，各人可有不同偏好，效用随真包含严格递增，在不可比集合间允许并列，值域为任意线性序。$k$ 是正整数。考虑完整、相对于所有可行分配全局 PO 的分配。对目标包 $X_j$，原问题要求存在一份至多 $k$ 件的公共删除集。本文的 Strong 要求删去任意 $\min(k,|X_j|)$ 件后所有人都不嫉妒。删除只用于比较，本人仍按完整所得评价。删得更多时也成立，见 [Every.any、Every.uniform](../LeanSmallProblems/FairScaleCut.lean)。$k=1$ 时这个加强是 EFX。

**弱比较条件**　对所有人 $i$ 和所有包 $C,A$，只要 $|A|=|C|+k$ 就有 $u_i(C)\le u_i(A)$，允许包交叠。记为 Gap。以下正面结果有这个前提。

对正整数 $r$，称 $i$ 有整层并列，若有一个 $k+r+1$ 件包 $B$，从它任意删去一件，所得包的效用都等于某一份 $r$ 件包的效用。由于 Gap，这些值都等于最好的 $r$ 件包和最差的 $k+r$ 件包的效用。

* **one_layer**　对满足 $nr+k+1\le m$ 的每个正整数 $r$，至多一人有整层并列，则有 Strong。例外人可以随 $r$ 改变。
* **one_quota**　可改成每个这样的 $r$ 上，除至多一人外，所有人都通过 $Q_i(k+r,r)$。即给定 $r$ 件包和 $k+r+1$ 件包，可以在后者删一件后仍严格胜过前者。与[上轮](fair-ladder.md)的 $Q_i(k+r,r+1)$ 不同。
* **strict**　相差 $k$ 件时若总是严格偏好多的包，则对任意有限人数和物品数有 Strong。
* **less_than_twice**　若 $m\le2n+k$，只需排查 $r=1$。特别地 $m\le n+2k$ 且 $n\ge k$ 满足这个件数限制。仍有 Gap 前提。

**例子。** 给每个人一个可不同的 $C_i$，$|C_i|\le k+1$，令
$$
u_i(A)=|A|+k\,\mathbf1_{A\not\subseteq C_i}.
$$
对所有正整数 $k$，任意有限正人数、任意有限物品数都存在 Strong。一个 $k+r+1$ 件包必含集合外物品，删去其他一件，效用为 $2k+r$，高于任意 $r$ 件包。故整层并列不存在。这个结论把[上轮例子](fair-ladder.md)的统一删除加强为任意删满预算，也补上了 $k=1$。

没有证明单独 Gap 足够，也没有证明去掉 Gap 的 $n+2k$。下文只把反例压缩到具体的同层组内比较。没有据此主张文献首创性。

## 2. 线性序怎样放进指定区间

[interpolate_iff](../LeanSmallProblems/FairScaleOrder.lean) 只用物品集有限。给个人偏好 $u$ 和各包的上下界 $a(A),b(A)\in\mathbb N$。令 $L=2^m+1$。存在完全保序且保留并列的整数打分 $v$，满足 $La(A)\le v(A)\le Lb(A)$，当且仅当
$$
u(A)\le u(B)\Longrightarrow a(A)\le b(B),\qquad
u(A)<u(B)\Longrightarrow a(A)<b(B).
$$
充分性取
$$
v(B)=\max_{u(A)\le u(B)}
\left(L a(A)+\#\{C:u(A)<u(C)\le u(B)\}\right).
$$
若 $B$ 严格升值，原来的最大项至少多计一个包。并列时可选项和计数不变。每项上界来自严格比较留出的一个单位或两者同价。

取 $a(A)=|A|, b(A)=|A|+k$，Gap 配合严格递增即给出所需比较。为了分清等号，[exact_band](../LeanSmallProblems/FairScaleExact.lean) 把两个端点先乘三，凡没有真实跨 $k$ 件并列的端点都向内移动一个单位。两包大小差小于 $k$ 时严格比较仍留有空间，大小差正好 $k$ 且应该保持相等时，两端都没有移动。用 $M=3L$，得到
$$
M|A|\le v_i(A)\le M(|A|+k).
$$
左端取等要求 $i$ 把 $A$ 与少 $k$ 件的某包并列，右端取等要求与多 $k$ 件的某包并列。

## 3. 一次优化检查所有两人重分

每一分数 $t$ 都可单独给人排序 $f_t$，把 $v_i(A)$ 换为字典序对 $w_i(A)=(v_i(A),f_{v_i(A)}(i))$。这不改变任何个人比较。沿用[有限序势函数](../LeanSmallProblems/FairEnvelopePrice.lean)，每人计代价 $3^N$，其中 $N$ 是所有人和物品包的组合中严格高于此分数对的个数。最小化总代价，获得完整 PO 点 $X$。凡两人 $i,j$ 把合并物品重分，若 $i$ 严格改善，$j$ 的新分数对至多等于 $i$ 的原分数对。否则两人新的代价之和小于 $i$ 一人的旧代价。特别地，$X_j$ 的每个真子包在 $j$ 处的分数对都至多等于任一他人自己的分数对，只需给那个人加一件。见 [Choice.off、choice](../LeanSmallProblems/FairScalePair.lean)。

## 4. 等号与同一组人的全部失败见证

写 $B=X_j,C=X_i$。若 $i$ 严格想要 $A\subseteq B$，其中 $|A|+k=|B|$，就把 $A$ 给 $i$，其余给 $j$。$j$ 得到 $k+|C|$ 件。由第 3 节和区间界，
$$
 M(k+|C|)\le v_j((B\cup C)\setminus A)\le v_i(C)\le M(k+|C|).
$$
三个比较全取等。于是 $f_t(j)\le f_t(i)$，$t=M(k+|C|)$。又因 $v_i(A)>v_i(C)$，有 $|A|>|C|$。只给 $i$ 加一件可知 $M(|B|-1)\le v_i(C)$，即 $|A|\le |C|+1$。记 $r=|C|$。现在 $|A|=r+1$ 且 $|B|=k+r+1$。$C$ 在上端点，严格递增排除了 $r=0$。$B$ 删去任一件后都在下端点，得到整层并列。所有人自己的打分都至少是 $t$，故每人至少拿了 $r$ 件，且都不嫉妒任意不超过 $r$ 件的包。合计 $nr+k+1\le m$。见 [Claim.replace、size、layer](../LeanSmallProblems/FairScaleCut.lean) 和 [Claim.bottom、room](../LeanSmallProblems/FairScaleLayer.lean)。

[core](../LeanSmallProblems/FairScaleCore.lean) 允许对所有失败主人和完整 PO 点附加一个性质 $P(j,X)$。只要每个完整 PO 点都有带这个性质的主人，且至少一个剩余包有人想要，就能在同一个 $r$ 上找到非空组 $S$。每个 $j\in S$ 都有一份带 $P$ 的分配满足上述条件，所有实际想要其剩余包的人都在 $S$ 里。不同主人可以有不同的见证分配。因为无人严格想要自己包的子包，$S$ 至少两人。

若没有这样的组，可在每一层的任意非空剩余人群中，找一人无法由组内这些人给出上述见证。按这个次序依次移出，给先移出者较小的排序数。对所有层一起做第 3 节优化。出现上述失败时，所有严格想要者的排序数都至少等于主人，故主人移出时就有组内见证，矛盾。形式化借用了 [peel_iff](../LeanSmallProblems/FairLocalPeel.lean)。

取 $P$ 恒真得到 every_core。若原统一删除无解，可以要求 $P$ 为该主人统一删除失败，得到 uniform_core。在后一种情形，同一行里每个 $r+1$ 件剩余包都有组内的严格需求者，具体人可以不同。不能直接反过来把组内行族当成原问题的反例。

## 5. 验证

代码 712b49c。定向构建并联合导入 262 个公平分配入口。CheckScale 49 项，另复跑 Ladder 58、Ceiling 77、Swap 45、Frontier 96、Triad 72、Local 35、Envelope 38、Weave 53 项，未发现非标准公理。使用 Lean MCP 的 lean_diagnostic_messages 和 lean_verify，并由 Lake、Lean 独立核对。没有逐例枚举，未全仓构建，独立 AI 复核和人工核对待进行，未存档。
