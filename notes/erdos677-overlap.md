# Erdős 677 的中心带交集和独有部分

## 1. 结论

令 $M(a,k),P(a,k)$ 分别为 $a+1,\ldots,a+k$ 的最小公倍数和乘积。取 $k\ge4$、$d=m-n\ge k$、$X=m+n+k+1$、$L=\operatorname{lcm}(1,\ldots,k)$。沿用[互素因子](erdos677-packets.md)

$$
g_{ij}=\gcd(m+i,n+j),\quad U_{ij}=g_{ij}/\gcd(g_{ij},L),\quad W(S)=\prod_{(i,j)\in S}U_{ij}.
$$

在 $1\le i,j\le k$ 内取两条宽度为三的带

$$
D=\{|i-j|\le1\},\qquad S=\{|i+j-k-1|\le1\},\qquad I=W(D\cap S).
$$

每条带由三条平行线组成。称 $U_{ij}>1$ 的格子为占用格，等价于 $g_{ij}$ 含有一个大于 $k$ 的素数幂。不同占用格可选不同素数，因为 $U_{ij}$ 两两互素。这里不要求素数本身超过 $k$。

下表中的指数和系数只取决于 $k$。

| 长度 | $e$ | $J$ | 交集格数 |
|---|---:|---:|---:|
| $k=2h$ | 2 | $L$ | 4 |
| $k=2h+1$ | 1 | $(k-1)L$ | 5 |

令 $D_0=4k(k^2-1)L^2$、$S_0=4kL^2$。在 $d>k$ 和单向整除 $M(m,\ell)\mid M(n,k)$、$\ell\ge k$ 下，同时有

$$
\begin{aligned}
I^2 &\le J X^{4-e},\\
X^e &\le J\big(D_0 W(D\setminus S)\big)^2,\\
X^e &\le J\big(S_0 W(S\setminus D)\big)^2,\\
X^{4+e} &\le J\big(D_0 S_0 W(D\cup S)\big)^2 .
\end{aligned} \tag{1}
$$

交集上界也适用于 $d=k$。**若原题的两个最小公倍数相等**，且

$$
X>J D_0^2(2L^3)^3, \tag{2}
$$

那么每条带至少有四个占用格，其中至少 $e$ 个不在另一条带内，并集至少有 $4+e$ 个占用格。这给出了偶长六格、奇长五格的局部约束。阈值对数为 $O(k)$，用 $L\le4^k$ 即得。并集有足够多的位置，计数本身未形成矛盾。

## 2. 把多个格的平方合并到一个整数

由 small_ratio 取同一组 $0<A<B$、$B\mid L$，使 $A P(m,k)=B P(n,k)$。记

$$
Z(a)=k\binom{a+k}{k},\qquad c_i=(-1)^{i-1}\binom{k-1}{i-1}.
$$

则 $A Z(m)=B Z(n)$。固定一格，简写 $g=g_{ij}$、$U=U_{ij}$。由 [Cross.at_member 与 expansion](erdos677-gcd.md)，有 $c_i Z(m)=(m+i)F$ 且 $m+i\mid L(F-1)$。从 $g\mid L(F-1)$ 得到 $U\mid F-1$，因此

$$
c_i Z(m)\equiv m+i\pmod{U^2},\qquad c_j Z(n)\equiv n+j\pmod{U^2}.
$$

目标是找一对固定的整数 $V,W$，使交集内每格都存在相同作用于两端的系数 $c$，满足 $V\equiv c Z(m), W\equiv c Z(n)\pmod{U^2}$。允许 $c$ 随格改变。这样每格的 $U^2$ 都整除 $AV-BW$，合并得 $I^2\mid AV-BW$。[Overlap](../LeanSmallProblems/Erdos677/Overlap.lean) 中 linear、together 证明了这两步。

### 偶数长度的二次式

置 $x=m+h,y=n+h$。交集为 $i,j\in\{h,h+1\}$。取 $V=x(x+1)$，$W=y(y+1)$。当 $U\mid x$ 时 $V\equiv x$，当 $U\mid x+1$ 时 $V\equiv -(x+1)$，模数都是 $U^2$。由 $c_{h+1}=-c_h$，四格均可用 $c_h$。在两段乘积中去掉中央两项后，右段剩余乘积严格较大，故

$$
0<I^2\le B y(y+1)-A x(x+1)\le L y(y+1).
$$

### 奇数长度的三次式

置 $x=m+h+1,y=n+h+1$。在以中心为原点的坐标中，交集由原点和上下左右四个相邻格组成。取

$$
Q_h(x,y)=x\big((h+1)(x^2-1)-(h-1)y^2\big),\quad V=Q_h(x,y),\quad W=Q_h(y,x).
$$

在中心格两端的一次系数都是 $-(h+1)$。在相邻格，居中一端的一次系数为 $-2h$，偏离一位的一端为 $2(h+1)$。这里一次系数指模 $U^2$ 展开后，乘在该格对应区间元素上的系数。由 $(h+1)c_h=(h+1)c_{h+2}=-h c_{h+1}$，同一格两端乘上各自的 $c_i,c_j$ 后一致。因而五格共用一个三次式。

## 3. 三次式为什么不为零

固定中心 $x>y+1$、$y>h$。写 $P_h(x)=\prod_{a=-h}^h(x+a)$。从 $h=1$ 时的等式开始，证明对 $h\ge2$ 有

$$
P_h(x)Q_h(y,x)<P_h(y)Q_h(x,y).
$$

关键是下面的精确分解

$$
\begin{aligned}
&(y^2-h^2)Q_h(x,y)Q_{h-1}(y,x)
 -(x^2-h^2)Q_h(y,x)Q_{h-1}(x,y)\\
&=xyh(h-1)(x^2-y^2)\big((x+y)^2-1\big)\big((x-y)^2-1\big)>0.
\end{aligned}
$$

乘以 $P_{h-1}(x)$，再用前一步的不等式。只需约去正的 $Q_{h-1}(x,y)$，无需假设 $Q_h(y,x)$ 为正。结合乘积比得到

$$
0<I^2\le T=AQ_h(x,y)-BQ_h(y,x)\le 2h L x^3.
$$

还可消去高度。把 $T$ 写成[正向递推余项](erdos677-diagonal.md)的组合，

$$
4kT=\big(d^2+(k-3)X^2-k-1\big)E_1-X E_2 .
$$

由正性得 $4T\le X^2 E_1$。再用 $3XE_1\le k^2 d^2 E_0$ 与 $XE_0\le2Lkd$，得到

$$
\boxed{6I^2\le k^3 Ld^3.}
$$

[Core](../LeanSmallProblems/Erdos677/Core.lean) 中 odd_sign、odd_bound 和 odd_gap 证明了上述三步。取两种上界的较小者即可。

## 4. 反带下界与扣除交集

正带由 strip_uniform 在半宽 1 给出 $X^2\le D_0 W(D)$。对反带，沿用[反射笔记](erdos677-reflect.md)中的 $H_\pm,G_X,C,\sigma_{\pm1}$。三个公因数 $G_X,H_-,H_+$ 均整除 $L W(S)$，因为每个相关素数幂在对应子段内有一个倍数，按固定和反向配对后得到带内的一格。另有

$$
\gcd(H_-,H_+)\gcd(\sigma_{-1},\sigma_{+1})\mid 2 .
$$

左端同时整除 $X-1$ 与 $X+1$。又 $G_X$ 与 $H_-H_+$ 互素。因此 $G_X H_-H_+\gcd(\sigma_{-1},\sigma_{+1})\mid 2L W(S)$。代入 sum_mass 得

$$
C X^2\le S_0 W(S).
$$

仅用 $C\ge1$ 已够。分别把两带乘积拆成独有部分乘 $I$，再用 $W(D)W(S)=W(D\cup S) I$。平方后代入交集上界，约去 $X^4$ 就得到 (1)。

最后假设原题的相等条件。若 $d=k$，已有边界定理直接排除。任一格满足 $U_{ij}^2\le 2L^3 X$，这是 Cross.cross_square 的推论。若某个格集的占用格数为 $q$，则其乘积平方至多 $(2L^3 X)^q$。将四格目标和两个独有部分目标分别代入，若少一格就与 (2) 矛盾。并集计数取一条完整带，加上另一条的独有部分。详见 [Bands](../LeanSmallProblems/Erdos677/Bands.lean) 中 anti_bound、joint 和 counts。

## 5. 剩余问题

目前只对半宽 1 构造了能共同整除且严格非零的低次式。更宽时，交集由中心坐标下的菱形格点组成。可尝试同时匹配各点的一次系数，并用删去最外一对元素的递推证明符号。真正要检查的是随半宽增长时多项式次数和系数的开销是否仍小于两条带的联合下界。未进行候选枚举、独立复核或完整文献查重。
