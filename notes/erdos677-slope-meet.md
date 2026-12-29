# Erdős 677 · 用整数方向的实际差恢复共同整数

2026-12-29。接[任意整数倍与跨度反例](erdos677-integer-bands.md)。这里不需要起点接近任何预设方向。前两节的有限恢复对任意高度成立。涉及两侧时始终使用同一对真实区间。

给定自然数 $x,y$ 及 $k\ge1$，写 $X=(x,x+k]\cap\mathbb Z$、$Y=(y,y+k]\cap\mathbb Z$，$M_x=\operatorname{lcm}X$、$M_y=\operatorname{lcm}Y$、$G=\gcd(M_x,M_y)$，$U=M_y/G$，$L_n=\operatorname{lcm}(1,\ldots,n)$。定义
$$
 D_r(x,y)=\operatorname{lcm}_{i\in X,\,j\in Y}|i-rj|,\quad
 T_N(x,y)=\gcd_{1\le r\le N}D_r(x,y),\quad
 H_r=\gcd(M_y,D_r(x,y)).
$$
遇到零差时该方向的最小公倍数为零，所有正整数都整除它。这和删去精确命中项后另作校正的[旧上界](erdos677-double-band.md)是不同的读法。对于任一素数幂 $q=p^e,\ e\ge1$，
$$
 q\mid D_r(x,y)\ \Longleftrightarrow\
 \exists i\in X,\ j\in Y,\quad i\equiv rj\pmod q .\tag{1}
$$
若 $q\mid G$，同一对 $i,j$ 对所有 $r$ 都成立。难点是反向时各斜率可以更换格子。

## 1　有限恢复

**定理一。** 无需两段分离，无需全表大小，
$$
 \boxed{\gcd(T_{4k^2}(x,y),T_{4k^2}(y,x))=G,\qquad
 \gcd(M_y,T_{2k^2}(x,y))=G.}\tag{2}
$$
特别地，$M_y\mid M_x$ 当且仅当 $M_y\mid D_r(x,y)$ 对 $1\le r\le2k^2$ 全部成立。对调即可检查反向整除。以下证明解释为什么必须保留实际的差。

### 斜率的记录数

先限 $1\le r\le q$。固定 $j$，记 $g=\gcd(q,j)$。若 $g<k$ 且 $i\equiv rj\bmod q$，给 $r$ 记录
$$
 \left(j,\ i+\left\lfloor\frac{r-1}{q/g}\right\rfloor\right).\tag{3}
$$
记录的第二坐标在 $(x,x+2k-1]$ 中。由 $g\mid i$，先取模 $g$ 恢复后面的商，再恢复 $i$。对固定的 $i,j$，斜率在模 $q/g$ 下唯一，结合商恢复 $r$。于是每个斜率任取一次这类命中，不同斜率共至多 $k(2k-1)$ 个。这用到了连续区间的长度，同时避免把非单位 $j$ 当作模 $q$ 的可逆元。

若 $g\ge k$，能出现的 $j$ 至多一个。因为两个 $g$ 都是同一素数的幂，较小者至少为 $k$ 且整除两个 $j$ 的差。同一 $j$ 还强迫 $i$ 唯一。若相邻两斜率都在这样的大公因数处命中，相减即得 $q\mid j$，继而 $q\mid i$，故 $q\mid G$。

### 两种方向数

* 若 $q>4k^2$ 且 $q\nmid G$，把前 $4k^2$ 个斜率依次两两配对。若没有失败，每对都能选出一个 $g<k$ 的命中，记录数至少 $2k^2$，矛盾。若 $q\le4k^2$，取 $r=q$，两个朝向分别强迫两段各有一个 $q$ 的倍数。这就证明 (2) 第一式。
* 已知 $q\mid M_y$ 时，若 $q\le2k^2$ 仍取 $r=q$。否则 $Y$ 中有一个 $q$ 的倍数，它占用了唯一可能有 $g\ge k$ 的位置。若 $q\nmid M_x$，该位置不会命中，故前 $2k^2$ 个斜率不可能全部命中。这就证明第二式。

这给出了**识别的终止性**。在已经相等的输入上，(1) 会使用同一个真实共同格；(2) 本身没有迫使任何方向失败。对已知数字，直接计算两个区间最小公倍数通常更便宜。

## 2　全表大小下任意两个不同幂次都够

设
$$
 \mathcal S:\quad P(y)=\prod_{j\in Y}j\le(k-1)!\,G .
$$
由 [Cross.scale](../LeanSmallProblems/Erdos677/Gcd.lean)，$M_y=k\binom{y+k}k t$，$t\mid L_k$。故 $\mathcal S$ 推出 $U\le L_k\le4^k$，不需要说 $U\mid L_k$。

**定理二。** 只要 $B\ge k^2,\ U\le B$，对任意 $L_B\mid r,\ L_B\mid s$，有
$$
 \boxed{\gcd(H_r,H_{rs})=G.}\tag{4}
$$
尤其在 $\mathcal S$ 下取 $L=L_{4^k}$，任意正整数 $a<b$ 都有 $\gcd(H_{L^a},H_{L^b})=G$。此处没有用外部素数间距或最小公倍数估计。方向数固定，$L$ 的二进制长度却随 $k$ 指数增长。

**证明。** 设 $q=p^e\mid M_y$ 且 $q\nmid M_x$。必有 $p\mid U$，从而 $p\le B$。令 $A$ 为不超过 $B$ 的最大 $p$ 幂，则 $A\ge k$。事实上 $p\ge k$ 时显然，否则 $pA>B\ge k^2$。

下面的关键推论只要求 $A$ 为 $p$ 幂、$A\ge k$ 且 $A\mid r,s$。若 $i\equiv rj,\ i'\equiv rsj'\bmod q$，必有 $q\nmid rA$，否则第二个同余已让 $q\mid i'$。故 $A\mid q$。两次命中的 $i,i'$ 均被 $A$ 整除，只能相等。消去 $r$ 得
$$
 j\equiv sj'\pmod{q/\gcd(q,r)} .
$$
由 $q\nmid rA$，模数是比 $A$ 更大的 $p$ 幂，于是 $A\mid j$。但 $Y$ 已有 $q$ 的倍数，这就是唯一的 $A$ 的倍数。因此 $q\mid j$，又有 $q\mid i$，矛盾。

同一论证还说明 $H_{L^a}/G$ 随 $a\ge1$ 两两互素，每个都整除 $U$。至多 $\omega(U)$ 个指数会给出 $H_{L^a}>G$，其中 $\omega$ 计不同素因子。只要 $\mathcal S$ 成立，这个数至多 $2k$。这是对所有正指数的结论，并不声称每个单独指数都能恢复 $G$。

### 用较小系数换取多数保证（纸笔）

任取整数 $d\ge1$，令 $B=dk^2,\ L=L_B$。按下标计重取 $dB$ 个方向
$$
 r_{a,u}=uL^{2a+1},\qquad 0\le a<d,\quad 1\le u\le B .
$$
对每个 $q=p^e\mid M_y,\ q\nmid M_x$，至多 $B$ 个下标会命中 (1)。

* 若 $p>B$，$Y$ 中唯一被 $p$ 整除的项已被 $q$ 整除，不能命中。其余 $j$ 都可逆。固定 $a,i,j$ 至多一个 $u$，总数至多 $dk(k-1)\le B$。
* 若 $p\le B$，记 $l=\nu_p L$，$p^l\ge k$。命中时必有 $\nu_p(i)<e$ 且等于 $\nu_p(r_{a,u}j)$。所以 $i$ 是 $X$ 中唯一的 $p^l$ 的倍数，而 $j$ 不能是 $Y$ 中已有的 $q$ 倍数，故 $\nu_p j<l$。又 $\nu_p u\le l$，因此
  $$
    (2a+1)l\le\nu_p i<(2a+3)l .
  $$
  这只能对一个 $a$ 成立，最多留下该组的 $B$ 个下标。

逐个素数幂层相乘可得
$$
 \prod_{a,u} H_{r_{a,u}} \mid G^{(d-1)B} M_y^B,\qquad
 \max_{a,u}\frac{M_y}{H_{r_{a,u}}}\ge U^{1-1/d}.\tag{5}
$$
另一方面，对每个 $p\mid U$，只需管超过 $G$ 的第一层 $p^{\nu_p G+1}$。故至多 $\omega(U)B$ 个下标有 $H_r>G$。若 $x\le y$ 且 $\mathcal S$ 成立，反向同样有 $M_x/G\le4^k$。取 $d=8k+1$，在同一列表中严格过半的下标同时恢复两个朝向的 $G$。共有 $O(k^4)$ 个下标，每个系数至多 $O(k^4)$ 比特，因为 $L_B\le4^B$。这条多数结论只给出恢复保证，不能据此假定 $U>1$。

## 3　整段方向都能通过，首次失败点可精确给出

令 $x=0,\ y=k$，设 $k+1,2k$ 都不是素数幂，例如任意 $k=30t+5$，这两个端点分别同时被 $2,3$ 和 $2,5$ 整除。则
$$
 \boxed{\quad M_k\mid D_r(0,k)
 \quad\Longleftrightarrow\quad
 \forall q=p^e\in(k,2k],\ q\nmid r.\quad}\tag{6}
$$
这里 $M_k$ 指晚段。任何 $q\le k$ 的公共层一定通过。超过 $k$ 且整除 $M_k$ 的素数幂本身就在晚段内，也有 $q-1,q+1$ 同在晚段。若 $q\mid r$，则无法命中早段。否则取 $r\bmod q$ 和它的负数的正代表中较小的一个，至多 $k$，用 $q+1$ 或 $q-1$ 命中。

由 Bertrand 定理，首次失败恰为大于 $k$ 的最小素数幂。即使 $M_k\nmid M_0$，所有 $1\le r\le k$ 仍能让**整个晚段最小公倍数**通过。这里没有预先排除相邻区间，这个例子专门检验方向判据。若检查 $ui-vj$ 的全部差，对任意正整数 $u$ 和 $1\le v\le k$ 仍然通过。对 $q>k$，当 $u$ 可逆时用 $u^{-1}v$ 的正负代表，当 $g=\gcd(u,q)>1$ 时取 $i=q/g\le k,\ j=q$。有理方向的这句延伸为纸笔推导。

## 4　逐素数恢复的二次下界

对任意 $k\ge21$、任意起点下限，存在更大的 $x$ 为 $2$ 的幂，$x+k<y,\ y+k<2x$，及素数 $p>k^2/25$，使
$$
 p\mid M_y,\qquad p\nmid M_x,\qquad
 \boxed{\quad p\mid D_r(x,y)\ \Longleftrightarrow\ p\nmid r.\quad}\tag{7}
$$
所以 (2) 的整数倍数上限若要求逐素数恢复，量级不能改成 $o(k^2)$。只要求找出任一失败素数时，其他素数可能更早暴露，不能直接套用这个下界。纯 $2$ 幂也不满足全部素数幂都很小的光滑性条件，这一更强要求另见[联合模型](erdos677-slope-limits.md)。

具体地，设 $4b+1\le k$ 且 $k+1<p\le b(2b+1)$，规定 $x\equiv1,\ y+2b+1\equiv0\bmod p$。早段没有 $p$ 的倍数。若 $p\nmid r$，将 $0,r,\ldots,br$ 的模 $p$ 代表放入 $b$ 个长度 $2b+1$ 的箱子，有
$$
 ra-rc\equiv h\pmod p,\qquad 0\le a,c\le b,\quad 1\le h\le2b .
$$
于是 $i=x+2h-1,\ j=y+2b+1+2a-2c$ 都在各自区间中，且 $i\equiv rj\bmod p$。若 $p\mid r$ 则不可能命中。一般方向 $ui-vj$ 的命中条件正好是 $p\mid u$ 或 $p\nmid v$，可以用模逆或晚段中心验证。

取 $b=\lfloor(k-1)/4\rfloor$，由 Bertrand 定理选 $b^2<p\le2b^2$。此时 $b\ge5,\ k\le5b,\ k+1\le b^2$。令 $x$ 为充分大的 $2^{\varphi(p)}$ 的幂，$y=p\lfloor3x/(2p)\rfloor-(2b+1)$，就得到所需位置。

更一般地，可对上述素数范围内任意集合 $\mathcal P$ 同时施加这两个同余。若取若干方向逐一揭示全部缺失素数，则必须有
$$
 \prod_{p\in\mathcal P}p\ \mid\ \prod_{r\in R}r .
$$
即使方向依赖于输入，这一限制也成立。对任意有理方向只需把右侧改成所有 $v$ 的乘积。所有方向取正系数时，选取 $2k<p\le b(2b+1)$ 的全部素数，由素数定理，总代价 $\sum\log v$ 至少为 $\Omega(k^2)$。这最后一条渐近估计使用外部素数定理。它不限制不经这些方向而直接计算公因数的算法。

## 5　整个单向检验也能推迟到二次量级，但要分清早晚

对任意 $k\ge21$ 和起点下限 $T$，可取
$
 T<y,\qquad y+k<x,\qquad
 P(y)\le(k-1)!\,G,\qquad M_y=pG,\qquad p>k^2/25
$
使 $p$ 为素数，且对**每个**正整数 $r$ 有
$
 \boxed{ M_y\mid D_r(x,y)\quad\Longleftrightarrow\quad p\nmid r. }\tag{8}
$
这里特意让 $y$ 为较早的起点。$M_y$ 在 $M_x$ 中只缺一个素因子，首次失败恰为 $r=p$。因此就任意相对顺序的单向整除而言，(2) 的二次量级上限不能再降阶。这次没有只跟踪单个素数而放任别的素数提前失败。

**证明。** 按 §4 选 $b,p$。由中国剩余定理选任意大的 $y$ 满足
$
 y\equiv0\pmod {L_k},\qquad y+2b+1\equiv p\pmod {p^2}.
$
由于 $p>k+1$，两个模数互素。晚一步选的起点记作 $x$。设 $N=M_y/p$。素数 $p$ 只在 $Y$ 的指定项出现一次且赋值为一，所以 $p\nmid N$。取
$
 x>y+k,\qquad x\equiv y\pmod N,\qquad x\equiv1\pmod p .
$
对 $N$ 中的每个素数幂，$Y$ 中的任一命中在 $X$ 中的对应位置仍然命中。故 $N\mid M_x$。另由 §4，$p\nmid M_x$，从而 $G=N$。所有 $D_r$ 都被 $N$ 整除，剩余的 $p$ 正好由 (7) 判定。

最后，损耗周期给出 $f_y=f_0=k!/L_k$。由 $kp\le k^3\le2^k\le L_k$，得到 $P(y)=f_y pG\le(k-1)!G$。这个方向还说明，若某个待证推论只写了 $P(y)\le(k-1)!G$ 而不使用 $x+k\le y$，它必须容纳 (8)。在 677 的剩余分支里 $y$ 需要是较晚的起点，不能把本构造调换方向后沿用大小条件。对较晚段的**整个**最小公倍数，§3 给出了线性下界，§4 给出了逐素数二次下界，两者之间仍有差距。

## 6　核验范围

* [SlopeCode](../LeanSmallProblems/Erdos677/SlopeCode.lean) 和 [SlopeMeet](../LeanSmallProblems/Erdos677/SlopeMeet.lean) 在 Lean 中核验 (1)–(3)、双向及单向恢复、整除检验，包含零差情形。
* [SlopePair](../LeanSmallProblems/Erdos677/SlopePair.lean) 核验 (4) 及全表大小的接入。取两个幂次是直接代入。后续关于例外指数的计数、多数恢复及 (5) 为纸笔论证。
* [SlopePrefix](../LeanSmallProblems/Erdos677/SlopePrefix.lean) 核验 (6)、无穷长度族和实际不整除。[SlopeMask](../LeanSmallProblems/Erdos677/SlopeMask.lean) 核验 (7)、任意起点下限、一般方向的模 $p$ 条件和给定同余下的乘积整除。
* [SlopeReverse](../LeanSmallProblems/Erdos677/SlopeReverse.lean) 的 isolated 和 quadratic 核验 (8)、任意高度、唯一缺失因子和较早一侧的大小条件。

这些定理统一回答哪些方向能**还原**共同数据。尚未证明在 $\mathcal S$ 下必有任一朝向缺失某个素数幂。
