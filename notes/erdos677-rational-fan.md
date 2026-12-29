# Erdős 677 · 在任意窄的区间里用四个有理方向恢复共同整数

2026-12-29。接[整数方向的精确恢复](erdos677-slope-meet.md)和[有理倍带的分母问题](erdos677-rational-height.md)。这一页研究方向能读出什么信息。用户提出任意有理倍的目标。以下消去思路受另一项方法论研究提出的有界误判机制启发，这里给出有理方向、任意窄区间和无预知最小公倍数的证明。

## 1　定理和量词

给定任意整数 $k\ge1$ 及实数 $0\le l<h$。记 $X=(x,x+k]\cap\mathbb Z$，$Y=(y,y+k]\cap\mathbb Z$，$M_x=\operatorname{lcm}X,\ M_y=\operatorname{lcm}Y,\ G=\gcd(M_x,M_y)$。令
$$
 D_{u,v}=\operatorname{lcm}_{i\in X,j\in Y}|ui-vj|,\qquad
 D(F)=\gcd_{(u,v)\in F}D_{u,v},\qquad L_n=\operatorname{lcm}(1,\ldots,n).
$$
零差把一个方向的最小公倍数变为零。所有方向都是既约正分数 $u/v\in(l,h)$。**先选方向集，再允许任意非负起点**。不要求两段有先后次序，不要求全表大小。

| 事先可用的数据 | 方向数上界 | 对所有 $x,y$ 同时成立 | 固定区间，每个系数的二进制位数上界 |
|---|---|---|---|
| 只用各方向的整数差 | $4$ | $D(F)=G$ | $O(k^3)$ |
| 只用各方向的整数差 | $5$ | $D(F)=G$ | $O(k^2)$ |
| 只用各方向的整数差 | $16k^2$ | $D(F)=G$ | $O(\log(k+1))$ |
| 另给 $M_y$ | $3$ | $\gcd(M_y,D(F))=G$ | $O(k^2)$ |

前三行中的 $D(F)$ 不含 $M_x,M_y$。最后一行可以把 $M_y$ 与所有方向同时取最大公因数。每行都是上界，没有断言四个或三个是最少数目。位数估计为下述显式构造的纸笔推论。对不同 $k$，可重复使用同一对初始相邻方向，但一般要重选其余方向。

**与原题相接。** 对任一指定的 $x,y,k$，可将开区间挑在
$$
 \frac{y}{x+k}<\frac uv<\frac{y+1}{x+k}.
$$
这完全落在[相交带](erdos677-rational-height.md)内。每一格都满足 $ui\le u(x+k)<v(y+1)\le vj$，因而每个 $D_{u,v}>0$。选定这条窄缝后，恢复公式对其他起点也成立，但严格同号只保证原先那对起点。对任意 $N$，有 $N\nmid G$ 当且仅当某个选定方向满足 $N\nmid D_{u,v}$。特别地，若两组起点的 $G$ 不同，按同一个预先给定的开区间选出的四方向中，至少有一个实际读数发生变化。

## 2　三个共用步骤

**素数幂。** 对任意 $q=p^e,\ e\ge1$，
$$
 q\mid D_{u,v}\ \Longleftrightarrow\ \exists i\in X,\ j\in Y,\quad ui\equiv vj\pmod q. \tag{1}
$$
若 $q\mid G$，可取同一对 $q\mid i,j$ 同时命中所有方向。故 $G\mid D_{u,v}$。反向要允许各方向各自换格。以下证明逐个素数幂进行，绝不把 (1) 当成一般合数的等价式。

**相邻有理数。** 在 $(l,h)$ 内取 $a/b<c/d$，$bc-ad=1$。取 $2<(h-l)T$，用 [Ray.exists_neighbors](../LeanSmallProblems/Erdos677/RayNeighbors.lean) 夹住中点，可使 $b,d<2T$ 且 $b+d\ge2T$。于是 $bd\ge T$，间距 $1/(bd)$ 小于区间半宽。所有
$$
 (an+c,bn+d),\qquad (cn+a,dn+b),\qquad n\ge1 \tag{2}
$$
均在区间内且本原。这来自行列式为一。

**小素数幂的两个方向。** 设所需的小层上限为 $B$，取
$$
 w=abcd L_B,\qquad (aw+1,bw),\qquad(cw',dw'+1),
 \quad w'=w\ \text{或}\ Nw,\quad N\ge1. \tag{3}
$$
第一对系数互素，因为 $aw+1$ 与 $w$ 互素而 $b\mid w$，另一对同理。两方向在 $[a/b,c/d]$ 内，因为 $w\ge d,\ w'\ge a$。若 $q\le B$，则 $q\mid w,w'$，在这两个方向分别命中即给出 $q\mid i$ 和 $q\mid j$，因此 $q\mid G$。若已给 $q\mid M_y$，则前一个方向已经足够。

## 3　从五个方向到四个方向

### 五个方向，线性消去

若 $a/b,c/d$ 均命中，对于**任意**格 $(i,j)$，将两次命中平移到该格，得到
$$
 ai-bj\equiv A,\qquad ci-dj\equiv C\pmod q,\qquad
 |A|\le H_1=(a+b)(k-1),\quad |C|\le H_2=(c+d)(k-1). \tag{4}
$$
例如第一处命中在 $(i_1,j_1)$ 时，取 $A=a(i-i_1)-b(j-j_1)$。

取 $n=H_2+1$，第三个方向用 $(an+c,bn+d)$。在它的命中格应用 (4)，有 $q\mid nA+C$。若 $q>B=nH_1+H_2$，只能有 $nA+C=0$，再由 $|C|<n$ 得 $A=C=0$。用 $bc-ad=1$ 消去得 $q\mid i,j$。小层用 (3)，共五个方向。对固定开区间，$B=O(k^2)$，$L_B\le4^B$。

### 四个方向，消去两个大系数共有的因子

保留 $a/b,c/d$，只另加 (3) 中的两个方向。核心是使它们的尺度成整数倍，即 $w'=Nw$，再利用它们在不同格上的联合约束。

由 (4)，每个格子的两个坐标都有有界代表
$$
 I=bC-dA,\qquad J=aC-cA,\qquad i\equiv I,\quad j\equiv J\pmod q.
$$
反解时 $aI-bJ=A,\ cI-dJ=C$ 是整数等式。令
$$
 M=(a+b+c+d+1)(H_1+H_2).
$$
则任一格的 $|I|,|J|,|A|,|C|$ 均至多 $M$。按 Bertrand 定理取素数 $M+1<N\le2(M+1)$，设
$$
 B=(N+1)M^2+M,\qquad w=abcd L_B .
$$

现在分别取 (3) 的两个命中格。第一个的代表为 $(I,J)$，记 $A=aI-bJ$。第二个的代表为 $(R,S)$，记 $C=cR-dS$。于是
$$
 q\mid wA+I,\qquad q\mid NwC-S,\qquad
 \boxed{q\mid N I C+ S A}. \tag{5}
$$
最后一式用 $NC$ 乘第一式、$A$ 乘第二式再相减。消去的是共同的 $w$，没有将两个格子视为同一个。

若 $q>B$，则 $N I C+S A=0$。从 $N\mid SA$ 和 $N$ 为素数且大于两个因子的绝对值，得 $SA=0$，继而 $IC=0$。

* 若 $C=0$，第二条同余给出 $q\mid S$，故 $S=0$。由 $cR-dS=0$ 得 $R=0$，第二格已提供两侧的倍数。
* 若 $I=0$ 且 $S=0$，两格各提供一侧即可。
* 若 $I=0$ 且 $A=0$，由 $aI-bJ=0$ 得 $J=0$，第一格提供两侧的倍数。

小层由 (3) 处理。故四个方向足够。$M=O(k)$，所以 $B=O(k^3)$。此处用大于 $M$ 的素数，是为了避免要求 $N>M^2$。

### 已知一侧时只需三个

若 $q\mid M_y$，取 $j_0\in Y,\ q\mid j_0$。选 $a/b$，再选 $(u,v)=(ak+c,bk+d)$，最后选 (3) 的第一个方向。设前两个方向分别命中，在第二个方向的命中格 $(i,j)$ 用 (4) 的第一式。令 $T=j-j_0$。因为 $bu-av=1$，
$$
 u A+T\equiv u(ai-bj)+j=a(ui-vj)\equiv0\pmod q.
$$
若 $q>B=uH_1+k-1$，则 $uA+T=0$。因 $|T|\le k-1<u$，得 $A=T=0$，两条同余在同一格成立，行列式消去即得结论。其余 $q$ 由 (3) 的第一个方向处理。$B=O(k^2)$。

## 4　要求多项式大小的系数时

取两族 (2) 的 $1\le n\le 8k^2$。分母至多 $2T(8k^2+1)$。与 §3 相比，无需把 $L_B$ 放入系数。以下把第一族写为 $u_n,v_n$。

**小层。** 若 $q\le8k^2$，因 $\gcd(b,d)=1$，至少一个与 $q$ 互素。故两族分母中有一个在 $1\le n\le q$ 内为零模 $q$，以本原性强迫某个 $i$ 被 $q$ 整除。对分子做同样的事即得 $q\mid G$。

**大层。** 若 $q\ge8k^2$，只用第一族。若同格 $(i,j)$ 在参数 $m,n$ 均命中，行列式给出
$$
 (m-n)i\equiv(m-n)j\equiv0\pmod q. \tag{6}
$$
仅此性质就足够。记 $g_i=\gcd(q,i),g_j=\gcd(q,j)$，二者按整除可比。若 $g_j\mid g_i,\ g_j<k$，给该参数记录
$$
 \left(j,\ i+\left\lfloor\frac{n-1}{q/g_j}\right\rfloor\right).
$$
商在 $[0,g_j)$，且 $g_j\mid i$。模 $g_j$ 先恢复商和 $i$，再由 (6) 确定 $n$ 的模 $q/g_j$ 剩余，配合商就唯一确定 $n$。第一项有 $k$ 种可能，第二项在 $(x,x+2k-1]$。另一朝向同理，所以有以上两类命中的参数一共至多 $2k(2k-1)$ 个。

其余命中要有 $g_i,g_j\ge k$。每侧至多一个这样的位置，因为两个足够大的同素数幂中的较小者会整除两个位置的差。若相邻两参数都只有这类命中，必在同格，由 (6) 得 $q\mid i,j$。若 $q\nmid G$ 却全部命中，则将参数两两相邻配对，每对至少有一个小公因数命中，需 $4k^2$ 个，矛盾。这个计数允许相同的参数有许多不同命中格。

**位数限制。** [整数方向稿 §4](erdos677-slope-meet.md) 给出真实整数区间模型。对 $4b_0+1\le k,\ k+1<p\le b_0(2b_0+1)$ 的素数 $p$，可使 $p\mid M_y,\ p\nmid M_x$，且 $p\mid D_{u,v}$ 恰在 $p\mid u$ 或 $p\nmid v$ 时。故对所有起点均能精确恢复的固定方向族，分母乘积必须含有此范围内的所有素数。取 $b_0=\lfloor(k-1)/4\rfloor$，由素数定理，分母总位数至少为 $\Omega(k^2)$。这项纸笔下界只针对同一方向族的精确恢复。五方向和已知一侧时的三方向达到了总位数的阶，四方向是否也能做到仍未确定。也不能据此声称一般算法的时间下界。

## 5　只保留有限模数时，方向能压缩到什么程度

固定 $M\ge1$。对既约方向 $u/v,a/b$，有
$
 M\mid ub-av \quad\Longleftrightarrow\quad
 \forall q\mid M,\ \forall i,j,\quad
 \big(ui\equiv vj\bmod q\ \Longleftrightarrow\ ai\equiv bj\bmod q\big).
 \tag{7}
$
充分性用 $u,v$ 的 Bézout 等式。由一个命中式和行列式同余得 $q$ 同时整除 $u(ai-bj)$ 与 $v(ai-bj)$，故整除 $ai-bj$。反向交换两对系数即可。必要性取 $q=M,\ i=v,\ j=u$。因而同一方向的全部有限层可以压缩成模 $M$ 的本原向量在可逆倍数作用下的等价类。两方向属于同一类当且仅当对所有起点及长度均有
$
 \gcd(M,D_{u,v})=\gcd(M,D_{a,b}).
$
充分性逐层用 (1)。必要性仍取单格 $\{v\},\{u\}$。若只允许有序不交区间，把第二格坐标改成 $u+nM>v$，论证不变。

**可实现性。** 任意一个这样的类都能搬到指定的 $(l,h)$ 中。选区间内 $c/d$，令 $A=u+Mnc,\ B=v+Mnd$。充分大的 $n$ 使 $A/B$ 位于区间内，且 $\gcd(A,B)$ 与 $M$ 互素，约分保留 (7)。不同素数的有限层可先用中国剩余定理合并，各层需在同一素数下相容。合并出的两坐标只要与 $M$ 没有三者共同的素因子，就能先取正代表并约分，再搬入区间。

**两个方向，所有长度。** 将 $(1,M)$ 与 $(M,1)$ 搬入同一个区间。对每个 $q=p^e\mid M$，第一条方向命中等价于 $X$ 有 $q$ 的倍数，第二条等价于 $Y$ 有 $q$ 的倍数。因此同一对方向 $F_M$ 同时适用于全部 $x,y,k$，
$
 \gcd(M,D(F_M))=\gcd(M,G). \tag{8}
$
$M>1$ 时，一个方向不可能对所有长度做到这一点。给定既约 $u/v$，取单格 $i=v,\ j=u+nM>v$，则差被 $M$ 整除，而 $\gcd(M,i,j)=1$。这个下界仅针对 (8) 的读取公式。已知 $M_y$ 且允许方向依赖其值时，可以直接以 $M=M_y$ 取第一条方向。

**为什么不能去掉模数。** 对任意 $k\ge21$ 和任意起点下限，存在更高的 $x+k<y,\ y+k<2x$ 及素数 $p>k^2/25$，使 $p\mid M_y,\ p\nmid G$，却有
$
 \forall u\ge1,\quad \forall v\ge1,\quad 25v\le k^2\ \Longrightarrow\ p\mid D_{u,v}.
$
应用[已有整方向构造](erdos677-slope-meet.md) §4，若 $p\nmid u$，转成模 $p$ 的整方向 $u^{-1}v$，若 $p\mid u$ 则用 $Y$ 中的 $p$ 倍数。故一旦不再固定 $M$，任何有限的固定方向族都不能同时覆盖所有 $k$。这个例子没有假设全表大小，也没有声称整个 $M_y$ 对全部这些方向都通过。

### 一侧已知时，整数方向能否模拟有理方向（纸笔）

给定 $Y$ 与既约 $u/v$，要求选择同一正整数 $r$，使 $\gcd(M_y,D_{u,v})=\gcd(M_y,D_{1,r})$ 对所有早段 $X$ 同时成立。设对每个 $p\mid M_y$，$w=p^{\nu_p(M_y)}$ 是其最高层。

* 若 $p\nmid u$，取 $r\equiv u^{-1}v\bmod w$。
* 若 $p\mid u$，令 $g=\gcd(u,w)$。只要
  $
   w\le k^2,\qquad w/g<k+\max\{1,\lfloor k/g\rfloor\},
  $
  就可取 $r\equiv k\bmod w$。事实上 $w/g\le k$ 时，取 $Y$ 中 $w$ 的倍数即可。其余情形下，$Y$ 中所有 $g$ 的倍数除以 $g$ 给出至少 $\max\{1,\lfloor k/g\rfloor\}$ 个连续整数，和 $X$ 各经可逆元相乘后，二者在模 $w/g$ 的剩余类必相交。若其中一段已遍历全部剩余类，结论直接成立。故有理方向对所有 $X$ 均命中最高层。整数方向 $k$ 同样如此，因为所有可能的 $x$ 位于 $\bigcup_{j\in Y}[kj-k,kj-1]$ 的模 $w$ 投影中，这一并集为连续 $k^2$ 个整数。

各最高层用中国剩余定理合并即可。特别地 $k\ge4,\ y\le k+2$ 时，$w\le2k+2\le k^2$。第二种情形若 $w/g>k$ 则只能 $g=2,\ w/g=k+1$，所需条件成立。另一方面，若有 $w>k^2$，则方向 $(w,1)$ 对所有 $X$ 都命中 $w$，任意固定整数方向的可行起点最多占 $k^2$ 个模 $w$ 剩余类，无法模拟它。这两个范围解释了整数方向的观察力如何随可用的素数幂层改变。这里的不能模拟指全部非负起点。若加上早晚次序，还需检查用来区分的起点能否安放在早段。

## 6　能否闭合 677

这里得到三类不同结论。

1. 方向可以有无限多种，但要读出 $G$ 只需有限个。同一个 $G$ 决定所有方向共同拥有的素数幂层。单条方向的额外层仍然会依赖格子的相位。
2. 若 $M_x=M_y$，每个素数幂层都可在同一格同时命中所有方向。此时无论再加多少方向，都不会自动失败。反过来，四方向可将原题精确改写为 $\operatorname{lcm}(M_x,M_y)\nmid D(F)$。这仍然需要一个独立的严格不等式或缺失层证明。
3. [高度稿](erdos677-rational-height.md)的两项损耗给出独立排除，但只在受限高度下保证终止。剩余情形允许分母和相对高度同时增大。一个更强的充分目标是对真实 $x+k\le y$ 证明 $D(F)<k\binom{y+k}k$。该目标排除整个全表大小条件，可能比原题更强，尚未证明。值得先问是否存在满足全表大小条件的真实不等输入，若存在就要保留两侧缺额分别处理。

从 (5) 可以抽出一条更具体的下一步。对不重复的每个素数幂层，两条基方向给出的有界代表必须来自同一个实际行列位置。要检查的是相同位置上不同层的模数乘积，能否在所有行、列**同时**供给足够的真实公共因子。若只把同余中两个代表为零再换算成 $q\mid G$，依旧没有引入新的上界。分母模型已表明只看一个大格与全部跨度也不足。

## 7　查重及验证范围

对齐和删项与 [Kapre 的预印本](https://hexagonmath.org/2612.05245) 所研究的有理方向相关。其摘要报告的是相等情形下 $s+t\le18$ 的分离及有限检验。这里的方向恢复允许任意两起点，结论涉及实际整数差的最小公倍数和共同因子。关于损耗层和对齐的已有结论见[文献核对](erdos677-literature.md)。本轮还用 alphaXiv 查找相关预印本，对照了本地 Formal Conjectures 与 Open Math Agents 的 677 文件，以及[题目跟踪页](https://erdosproblemaday.com/problem/677)。未据此主张首创或一般解。

* [RationalRead](../LeanSmallProblems/Erdos677/RationalRead.lean)、[RationalCapacity](../LeanSmallProblems/Erdos677/RationalCapacity.lean)、[RationalFan](../LeanSmallProblems/Erdos677/RationalFan.lean)、[RationalCone](../LeanSmallProblems/Erdos677/RationalCone.lean)、[RationalStrip](../LeanSmallProblems/Erdos677/RationalStrip.lean) 核验 (1)、(2)、(6)、两族恢复、任意窄区间和实际相交带中的严格同号见证。
* [RationalTriple](../LeanSmallProblems/Erdos677/RationalTriple.lean)、[RationalFive](../LeanSmallProblems/Erdos677/RationalFive.lean)、[RationalCross](../LeanSmallProblems/Erdos677/RationalCross.lean)、[RationalFour](../LeanSmallProblems/Erdos677/RationalFour.lean)、[RationalAnchor](../LeanSmallProblems/Erdos677/RationalAnchor.lean) 核验 §3 的三种消去法、构造与先选方向再取任意起点的恢复等式。把四方向放入具体窄缝是纸笔代入，带有显式多项式分母上界的同号版本在 RationalStrip 中直接核验。
* [RationalProfile](../LeanSmallProblems/Erdos677/RationalProfile.lean) 核验 (7)、从行列式到截断读数、任意开区间中的搬移、(8) 与无限制分子下漏掉同一层的反例。读数反推行列式、一个方向不够、不同素数模数的合并及整数方向模拟为纸笔推论。

本轮与[高度稿](erdos677-rational-height.md)合计 18 个新模块，89 条定理和引理。专题入口 LeanSmallProblems.Erdos677.All 的 Lake 构建通过。Lean MCP 的 lean_diagnostic_messages 对各模块和入口均返回完整空诊断。命令行包装器在返回后清理会话时报告异步事件循环已关闭。另在最终入口统一执行 #print axioms，89 条均只列出 propext、Classical.choice 和 Quot.sound。没有新增长度、候选或数值例族的枚举。原题 [Erdos677.lean](../LeanSmallProblems/Erdos677.lean) 的占位证明仍在，以上结果均不依赖它。
