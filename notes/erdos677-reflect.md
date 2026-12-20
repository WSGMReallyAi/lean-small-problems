# Erdős 677 的反对角线与中心交点

沿用[正对角线递推](erdos677-diagonal.md)的记号。$M(n,k)$ 与 $P(n,k)$ 分别是 $n+1,\ldots,n+k$ 的最小公倍数和乘积。令

$$
d=m-n,\quad X=m+n+k+1,\quad L=\operatorname{lcm}(1,\ldots,k).
$$

考察 $n\ge0$、$d\ge k\ge2$。对原题，$d=k$ 已由 erdos_677_boundary 排除。以下递推取 $d>k$。除明确使用相等外，邻项估计只要求 $M(m,\ell)\mid M(n,k)$，其中 $\ell\ge k$。这保证存在同一组整数 $0<A<B$、$B\mid L$，使 $A P(m,k)=B P(n,k)$。

## 1. 结论与适用范围

取 $G_D=\gcd(D,M(n,k))$，其中 $D=d$ 或 $X$。记

$$
r=d/G_d,\quad s=X/G_X,\quad C=\gcd(G_d,G_X),\quad
T_d=rC,\quad T_X=sC.
$$

两条中心线分别是格子 $(i,j)$ 中的 $i=j$ 和 $i+j=k+1$。$T_d\mid d$，$T_X\mid X$。当 $k$ 为奇数，令 $i=(k+1)/2$、$g=\gcd(m+i,n+i)$，则 $g\mid C\mid 2g$。确实 $g$ 同时整除两数之和、之差以及左段最小公倍数，反向用 $2(m+i)=X+d$ 和 $2(n+i)=X-d$。偶数长度没有中心格，仍使用原定义的 $C$。

* 奇数长度时，$rsC$ 同时整除两套递推的**每个奇数项**。
* 任意长度下，反对角线的两个邻项均须单独承载公因数。写 $H_-=\gcd(X-1,M(n,k-1))$、$H_+=\gcd(X+1,M(n+1,k-1))$，则

$$
T_X\le 2kL\min(H_-,H_+),\qquad
T_X X\le 4kL H_-H_+.
$$

* 若原题两段最小公倍数相等，$X-1,X+1$ 不可能各含一个平方大于 $L^3(m+n+2k)$ 的素因子。若这两个邻项均为素数，则

$$
\boxed{T_X X\le 2kL,\qquad X\le 2kL.}
$$

这些是必要条件。后一高度界只涉及和中心的两邻项均素的情形，与之前关于 $d\pm1$ 的界有不同前提。

## 2. 按和反向配对

在反对角线 $i+j=k+1+v$ 上，右项与左项之和固定为 $S=X+v$。取 $t=|v|$、$l=k-t$。当 $v=+t$，重叠两子段的起点分别为 $x=m+t,y=n+t$。当 $v=-t$，取 $x=m,y=n$。均有 $x+y+l+1=S$。定义 $\sigma_v=S/\gcd(S,M(y,l))$。

假设 $A'P(x,l)=B'P(y,l)$。令 $M=M(y,l)$、$G=\gcd(S,M)$、$w=M/G$。对任一左项 $a$ 有

$$
w(S-a)=a\big(\sigma_v(M/a)-w\big).
$$

在整数等式里逐个消去 $a$，再模 $\sigma_v$，利用 $\gcd(w,\sigma_v)=1$ 消去 $w^l$，得到 $(-1)^l A'\equiv B'\pmod{\sigma_v}$。这避免了在同余式里消去不可逆的左项。代入原乘积等式可得

$$
\begin{aligned}
(-1)^{k-t}A P(m,t)&\equiv B P(n,t)\pmod{\sigma_{+t}},\\
(-1)^{k-t}A P(m+k-t,t)&\equiv B P(n+k-t,t)\pmod{\sigma_{-t}}.
\end{aligned}
$$

将左区间取负并倒序，间距和中心互换，左乘积多出 $(-1)^k$。沿用原递推的 err，令

$$
E_j=\operatorname{err}(k,d,X,A,B,j),\qquad
F_j=\operatorname{err}(k,X,d,(-1)^k A,B,j).
$$

有 $F_0=B-(-1)^kA$、$F_1=kX(B+(-1)^k A)-dF_0$，并且

$$
F_{j+1}=(k^2-j^2)(X^2-j^2)F_{j-1}-(2j+1)dF_j,\quad j\ge1.
$$

[Reflect](../LeanSmallProblems/Erdos677/Reflect.lean) 中 reverse_block 把反序乘积变为带符号的原乘积，结合 terminal 得 $F_k=0$。由 $F_0>0$ 与终点为零向内反推，$j<k$ 时 $F_j>0$。把 $X\equiv\mp t$ 代入第 $t$ 步，利用参数交换及 proportional 将递推系数改写为端点乘积。反序带来 $(-1)^t$，与上面同余中的 $(-1)^{k-t}$ 相乘恰得 $(-1)^k$。从而 $\sigma_{\pm t}\mid F_t$。因 $\sigma_{\pm t}\mid X^2-t^2$，整除关系传到每个 $j\ge t$。$t=0$ 时直接用首两项。所有偏移共用同一组 $A,B$。

## 3. 两列余项共享的因子

当 $k$ 为奇数时，$r\mid B-A$，$s\mid B+A$。把两个初值交叉代入，

$$
E_1=kd F_0-X E_0,\qquad F_1=kX E_0-d F_0 .
$$

因 $rC\mid d$、$sC\mid X$，两式各项均被 $rsC$ 整除，无需假定 $r,s,C$ 互素。对每个 $j$，已有 $r\mid E_j$、$s\mid F_j$，于是 $rsC\mid X E_j$ 且 $rsC\mid d F_j$。递推按奇数下标归纳即可。偶数长度时 $F_0=B-A$，这里不主张相同的结论。

## 4. 对所有长度的两个邻项估计

不分奇偶，由 $r\mid E_0$、$s\mid F_0$ 直接得 $T_d\mid E_1$、$T_X\mid F_1$。令 $\rho_{\pm1}$ 为[正对角线的约化商](erdos677-diagonal.md)。因 $T_d$ 与 $d\pm1$ 互素，$T_X$ 与 $X\pm1$ 互素，得到

$$
\begin{aligned}
3X T_d\operatorname{lcm}(\rho_{-1},\rho_{+1})&\le (k^2-1)(d^2-1)L,\\
T_X\operatorname{lcm}(\sigma_{-1},\sigma_{+1})&< 2kLX .
\end{aligned}
$$

第一式使用 $3XE_1\le(k^2-1)(d^2-1)E_0$ 和 $E_0\le L$，第二式使用 $0<F_1<2kLX$。乘第二式以 $H_\pm$，得到 $T_X(X\pm1)<2kLX H_\pm$。因 $T_X\le X$，整数取整给出 §1 的逐侧下界。再乘原第二式以 $H_-H_+h$，其中 $h=\gcd(\sigma_{-1},\sigma_{+1})\mid2$，得到 $T_X(X^2-1)<2kLX H_-H_+h$。同样取整给出

$$
T_X X\le 2kL H_-H_+h.
$$

若 $X\pm1$ 均素，二者都大于对应左子段的所有项，故 $H_-=H_+=h=1$。若两侧各有一个超过平方界的素因子，由 Cross.power_square，两者均不整除共同最小公倍数，故分别整除两个约化商。它们不同，乘积超过 $L^3(m+n+2k)\ge 2kLX$，矛盾。

[Pivot](../LeanSmallProblems/Erdos677/Pivot.lean) 中 middle、shared、gap_bound、sum_bound、each_sum、sum_mass、twin_sum、exclude_sum 分别验证上述主要结论。§1 中常数 4 的乘积界由 sum_mass 和 $h\mid2$ 直接推出。

## 5. 缺口

若 $C$ 很大，尤其是在奇数长度的中心格有大公因数时，两个邻项的约束同时收紧。若 $C$ 很小且两边的公因数分散在许多格子上，这些界仍允许候选存在。下一步可将两条宽度为三的带相交，在估计其并集内互素因子的乘积时逐一扣除重叠格，检验现有跨段公因数平方界是否足以控制这项损失。没有做候选枚举、独立复核或完整文献查重。
