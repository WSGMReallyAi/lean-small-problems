# Erdős 677　共同起点能把多少项检验压到一起

2026-12-29，接[首次高层与位移权重](erdos677-demand.md)。用户提出先检查能否闭合、再比较不同方法保留的信息。用户提供的交流稿给出了短带的两项检验、按比例比较同一行的因子、合并同位因子、双系数消去、大因子的唯一倍数以及根式的迹论证。这里由 Codex 复核所用步骤，重新推导，推广到任意跨度的共同检验数、跨比例的任意位置表和多项冲突，补上所列 Lean 证明。[固定最高指数时的精确取值与全高度排除](erdos677-band-level.md)、[实现定理及下界](erdos677-band-model.md)另列。

**结论。** 固定一批可能的晚起点，能用很少的早段素数幂原样保留所有通过者。换成要同时排除所有比例时，同一批指定素数在不同比例下的命中情况可以任意变化，甚至每个比例恰好缺少一枚不同的素数。区分这两个量词，对设计下一步有直接作用。**尚未证明所有合法输入都必有缺项，原题未解。**

## 1　不预设起点带很短

写 $W_y=(y,y+k]\cap\mathbb N$，$M_y=\operatorname{lcm}(W_y)$。设 $k\ge1$，有限集 $S\subset[a,a+H]\cap\mathbb N$ 可以有缺口，允许预先按任何条件筛选。对有限集 $Q$ 中每个正整数 $q$，检验 $W_y$ 是否含 $q$ 的倍数。对素数幂这等价于 $q\mid M_y$。一般合数只作倍数检验。

**定理（Lean）。** 存在 $D\subseteq Q$，在每个 $y\in S$ 上，全部 $D$ 通过等价于全部 $Q$ 通过。记 $n=|D|$。可以做到
$$
 n\le2\qquad\text{或}\qquad (n-2)(n+1)+4\le4H.                    \tag{1}
$$
更精确地，除至多两项外，其余组成 $T$，每项都满足 $k<q<k+H$，且 $T\ne\varnothing$ 时
$$
 \sum_{q\in T}(q-k+1)\le 2H-2.                                    \tag{2}
$$

取保留同一通过集的极小子族 $D$。每个 $q\in D$ 必有一个起点通过 $D$ 中其余各项，唯独缺少 $q$，否则可以删除 $q$。这些起点互不相同，按 $y_1<\cdots<y_n$ 排列，把各自缺的项记为 $q_j$。所有 $q_j>k$。对 $1<j<n$，左右相邻窗口命中的 $q_j$ 倍数分居 $W_{y_j}$ 两旁，必为不同倍数。故
$$
 q_j\le(y_{j+1}+k)-(y_{j-1}+1),\qquad
 q_j-k+1\le y_{j+1}-y_{j-1}.
$$
相加得到 $(y_n-y_1)+(y_{n-1}-y_2)\le2H-2$。另一方面 $n-2$ 个不同的正整数差 $q_j-k$ 之和至少为 $(n-2)(n-1)/2$。这就给出两式。证明适用于任何按包含关系极小的子族。实际可从全族依次尝试删除，某项一旦有独占的失败起点，后续删别项不会破坏该见证。这里限制的是保留项数，不保证找出子族时只读取这些项。

取 $Q$ 为所有整除 $M_x$ 的素数幂，便得到对真实整除 $M_x\mid M_y$ 的精确压缩。若整个 $S$ 已满足 $M_y<2M_x$，就同时保留了所有 $M_y=M_x$ 的点。严格下界 $M_x<M_y$ 会删掉题目要查的等号，不能预加。

### 两项何时够用

若每个 $q$ 都已经在 $S$ 上全部通过，或满足 $q\ge k+H$，则 $T$ 为空。也可以直接找出两项。未预先通过的每项在 $(a,a+H+k]$ 中至多有一个倍数。没有倍数时一项排空。否则把各倍数记为 $z_q$，取最大和最小者，结果就是
$$
 S\cap[\max_q z_q-k,\ \min_q z_q-1].
$$
没有待验项时保留 $S$。临界点 $q=k+H$ 也适用。[三项构造](erdos677-band-model.md#三项)说明允许 $q=k+H-1$ 就可能必须联查三项。

令 $b_p=\lfloor\log_p k\rfloor$。如果每个 $y\in S$ 已经覆盖早段所有 $e\le b_p+r$ 的 $p^e$，未查的层至少是 $2^r(k+1)$。故
$$
 k+H\le 2^r(k+1)
$$
时余下检验至多两项。特别地，同一批点都过了首次高层后允许 $H=k+2$。没有预先把每个高幂的命中地点视为独立选择。

### 素数幂的数量级（纸笔）

对任意 $B>0$，由 (2) 得到
$$
 n\le 2+2H/B+\#\{q\in Q:k<q\le k+B\}.
$$
当 $Q$ 全为素数幂且 $H\le Ck$，取 $B=\lceil\sqrt{k\log(2+k)}\rceil$。用 Brun–Titchmarsh 不等式在模数 1 的情形，短区间中的素数有 $O(B/\log B)$ 个。平方数有 $O(1+B/\sqrt k)$ 个。指数从 3 到 $\log_2(k+B)$，每个指数 $e$ 至多贡献 $1+B/k^{2/3}$ 个，由 $t^{1/e}$ 的导数即得。故
$$
 n=O_C\!\left(1+\sqrt{k/\log(2+k)}\right).
$$
[反向构造](erdos677-band-model.md#多项)对无穷多个长度达到这个量级，适用于早段选定的素数子族。有额外早段素数幂参加筛选时，它们可能更早排空所有起点。

## 2　同一比例下，一条边到底检验什么

必要条件沿用 [Period](../LeanSmallProblems/Erdos677/Period.lean)。记 $P(z)=\prod_{j=1}^k(z+j)$，$g_z=P(z)^{1/k}$，$f_z=P(z)/M_z$，$L_k=\operatorname{lcm}(1,\ldots,k)$。若 $y\ge x+k$ 且 $M_y=M_x$，则
$$
 \rho=P(y)/P(x)=f_y/f_x=u/v>1,\quad (u,v)=1,\quad uv\mid L_k .
$$
因为对每个 $p^e\le k$，两段所含倍数的数量差至多一，$p^e>k$ 在每段内至多出现一次，对 $f$ 无贡献。约分后每个素数在分子或分母的指数至多 $b_p$。全体这样的候选有理数记为 $\mathcal R_k$。

设 $\lambda=\rho^{1/k}$，$K=k-1$，$E=5K$。由 $L_k\le4^k$ 得 $\lambda\le4$，由 $g_y=\lambda g_x$ 得
$$
 |y+j-\lambda A|\le E\quad (A=x+i,\ 1\le i,j\le k).
$$
同一行 $A$ 的互素因子 $U,V$ 若分别整除 $y+j_U,y+j_V$，取 $C=\lambda A$，$d=j_V-j_U$，$cV\equiv1\bmod U$。一条有向检验是
$$
 \left\|C/(UV)-dc/U\right\|\le E/(UV)
 \ \Longleftrightarrow\
 \exists w\in\mathbb Z,\quad V\mid w,\quad U\mid w-d,\quad |w-C|\le E.       \tag{3}
$$
这里 $\|\cdot\|$ 取到最近整数的距离。所有满足同余的数恰为 $V(dc+Um)$。参照点是 $V$ 的倍数，换方向要重新设置差的符号和误差参照。

**合并与停止。** 在 (3) 中分别用倍数扩大 $U,V$，允许差集只能缩小。每个块代表强制落在同一位置的一组互素因子。允许差集为空时已经矛盾，只许零差时合并，两块均以乘积替代其内部各因子。对固定比例，此过程至多合并初始块数减一次。为比较顺序，可让空集也触发合并并另记矛盾。对任一终止划分，另一顺序的每一步强制合并都在它的一个块内，否则单调性要求终止划分仍可合并。反向也成立。空集在终点或者仍为空，或者其所在整块连一个近倍数都不存在，因为这样的倍数会给原两块提供零差。故可提前报告矛盾。**终止仍可留下互相容的块。**

**何时不用查环。** 对所有 $|d|\le K$，两端都落在 $[C-6K,C+6K]$ 中。若每块大于 $12K$，同一块出现在不同边上必指向同一整数。若每一对至少有一条边通过，所有整数的跨度至多 $K$，可放入同一窗口，各环上的位置差和自动为零。若每块至少做过一次参照，$11K$ 即够。只验树时仍须检查总跨度。上述结论只处理共同位置。

跨行也有更紧的共同区间。设 $\mu=(k+1)/2$，$Y_0\le y$，$\varepsilon=(k^2-1)/(12(Y_0+1))$。算术平均 $c_y=y+\mu$ 和几何平均之差满足
$$
 0\le c_y-g_y\le\frac{k^2-1}{12(y+1)}.
$$
事实上对 $t=y+j$ 取平均，将 $1/t$ 在 $c_y$ 处展开到一次并保留精确余项 $(t-c_y)^2/(c_y^2t)$，得算术平均减调和平均为 $\overline{(t-c_y)^2/t}/(c_y\overline{1/t})$，分母至少一。几何平均不小于调和平均。故真正命中必须落在
$$
 J_\rho=[\lambda g_x-K/2,\lambda g_x+K/2+\varepsilon].
$$
若 $\varepsilon<1$，每个 $q>k$ 在其中至多一个倍数。此时连所有行的高幂也无独立的环自由度。再要求 $c_y\in[\lambda g_x,\lambda g_x+\varepsilon]$ 会使整数起点至多剩一个，仍不保证它失败。

## 3　只有一枚大因子时，精确检验余下所有因子

若 $V>2E$，则参照倍数 $w$ 至多一个。找到它以后，(3) 等价于 $U\mid w-d$。其他因子即使小得多，仍可统一检验。令 $t=w-y\in[1,k]\cap\mathbb Z$，先把一切另有的起点限制转成允许集 $S_t$。对每个要命中倍数的 $q>k$，写 $a_q=w\bmod q$。恰好禁止
$$
 [\,a_q-(q-k)+1,\ a_q\,]\cap[1,k]\cap\mathbb Z.                   \tag{4}
$$
因为 $t>a_q$ 时可取 $w-a_q$，且 $t\le a_q-(q-k)$ 时可取 $w+q-a_q$。其余情况两个相邻倍数都落空。$q\le k$ 无限制。于是联立这些命中的充要条件是禁区之并没有盖住 $S_t$。这一步允许其他行的因子。另有行约束时应先纳入 $S_t$ 或单独核对，单凭 (4) 不保证真实比例和乘积等式。

若已覆盖，可找出项数最少的覆盖。每次取最左尚未覆盖的目标点，从含它的区间里取右端最远的。任一最优解中覆盖该点的一项都可以换成选中项，不会损失其余待覆盖点。如此归纳，步数至多为区间数，也能报告无法覆盖的第一个目标点。这解释了大因子与小因子混用时可能出现的额外矛盾。

## 4　两种选择如何消掉一个因子

设正整数 $a,b$ 互素。若 $|a\alpha-n|\le e$，$|b\alpha-m|\le f$，且 $be+af<1$，则整数 $bn-am$ 绝对值小于一。故 $n=az,m=bz$，同时有 $a|\alpha-z|\le e,b|\alpha-z|\le f$。在 $T<a,b\le2T$、$e=f$ 时，$4Te<1$ 即给 $T|\alpha-z|\le e$。此处只需要两种互素选择。对随机无放回的乘积模型可以逐次应用。对给定困难输入，不能把已经通过若干检验的余项当成重新独立取样。

## 5　核验与下一步

| 文件 | Lean 涵盖的结论 |
| --- | --- |
| [BandDigit](../LeanSmallProblems/Erdos677/BandDigit.lean)、[BandLevel](../LeanSmallProblems/Erdos677/BandLevel.lean)、[BandCap](../LeanSmallProblems/Erdos677/BandCap.lean)、[BandJoint](../LeanSmallProblems/Erdos677/BandJoint.lean) | [固定最高指数后的完整取值](erdos677-band-level.md)、任意有限素数族同时实现、达到条件上限的任意高度排除 |
| [BandCore](../LeanSmallProblems/Erdos677/BandCore.lean)、[BandCost](../LeanSmallProblems/Erdos677/BandCost.lean) | 极小子族、独占失败起点、相邻间距及 (2) |
| [BandSize](../LeanSmallProblems/Erdos677/BandSize.lean)、[BandRaise](../LeanSmallProblems/Erdos677/BandRaise.lean) | (1)、真实整除、先过任意层后两项检验、窄比值下保留全部等号 |
| [BandEdge](../LeanSmallProblems/Erdos677/BandEdge.lean)、[BandPeel](../LeanSmallProblems/Erdos677/BandPeel.lean) | (3) 乘回分母的形式、扩大块的单调性、唯一倍数、零差合并、两系数消去 |
| [BandTriple](../LeanSmallProblems/Erdos677/BandTriple.lean) | 三项冲突、三对见证及给出所有比例的夹逼时排除任意晚段 |
| [BandMarks](../LeanSmallProblems/Erdos677/BandMarks.lean) | 已有倍数时差的唯一性、缺项、共用近倍数及每项检验最多涉及 $b$ 枚时的计数下界 |

未列入表中形式化范围的推导均为纸笔，包括合并顺序、禁区最少覆盖、素数估计、极限、根式联合分布及整套构造的存在性。未枚举候选。

**验证记录。** 12 个新增模块的 51 条定理和引理逐项检查公理，只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。Lean MCP 的 `lean_diagnostic_messages` 对新模块及 `All.lean` 均完整返回，未超时、诊断为空。11 批最终检查均在返回后出现客户端退出清理异常 `RuntimeError: Event loop is closed`。另行运行 `lake build LeanSmallProblems.Erdos677.All` 成功，保留原题文件第 64 行的 `sorry` 警告。

**闭合缺口。** 在窄带里，若某项没有倍数，或两个极端倍数给出的交集与 $S$ 不交，该带就被排除。没有证明两种失败之一总会发生。对不同的比例，若只看事先选定的一批因子，[实现定理](erdos677-band-model.md)显示几乎任意命中表都能伪装出来。值得优先检验的是**强制使用整行全部因子**造成的限制。若标记因子积为 $D\mid A$，自由选择 $A/D$ 是实现任意表的关键。把余因子的全部高幂也放回，令每个早段行的因子积恰为 $x+i$，还要同时共享一个 $y$。至今既无实现任意表的构造，也无统一的缺项证明。这个区别决定了下一步要检验的假设。
