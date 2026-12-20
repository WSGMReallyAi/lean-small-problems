# Erdős 677 的对角线商、有限递推和间距排除条件

## 结论

设 $M(n,k)=\operatorname{lcm}(n+1,\ldots,n+k)$，$P(n,k)=\prod_{i=1}^k(n+i)$，$L=\operatorname{lcm}(1,\ldots,k)$。取 $m=n+d$、$n\ge0$、$d\ge k\ge2$，写 $X=m+n+k+1$。

**直接排除条件。** 如果 $d-1$ 有素因子 $p$，$d+1$ 有素因子 $q$，且

$$
\min(p^2,q^2)>L^3(m+n+2k),
$$

则 $M(m,k)\ne M(n,k)$。特别地，如果 $d-1,d+1$ 本身都是素数，那么任何反例都满足

$$
(d-1)^2\le L^3(m+n+2k),\qquad X\le32 k^2 L^5. \tag{1}
$$

这给出了一个对所有长度有效的有限高度归约。阈值以下没有做枚举，不能据此排除整个孪生素数分支。

**更一般的联合约束。** 对任意 $r\ge k$，仅假设 $M(m,r)\mid M(n,k)$。对每个 $0\le j<k$，把偏移 $-j$ 到 $j$ 的全部对角线一起处理。下面给出一个正整数 $E_j$，所有这些对角线的约化商都整除它。它同时给出带内互素因子的统一乘积下界 (9)。这是有限不等式，无需任何关于 $m,k$ 增长速度的假设。

### 验证

| Lean 模块 | 公开定理的主要内容 |
| --- | --- |
| [Erdos677Diagonal](../LeanSmallProblems/Erdos677Diagonal.lean) | 对角线公因数的最小公倍数、商分解、任意偏移的端点同余 |
| [Erdos677Recurrence](../LeanSmallProblems/Erdos677Recurrence.lean) | 长度与间距互换、终止恒等式、整系数比例关系 |
| [Erdos677Joint](../LeanSmallProblems/Erdos677Joint.lean) | 余项归零、严格正性、任意两侧的联合整除、相邻步不等式 |
| [Erdos677Strip](../LeanSmallProblems/Erdos677Strip.lean) | 任意半宽的带内乘积下界、间距与高度关系及两邻项商的上界 |
| [Erdos677Gap](../LeanSmallProblems/Erdos677Gap.lean) | exclude_neighbors、twin_gap、twin_height，给出开头的排除与高度界 |

五个模块合计 29 项公开定理。专题构建和逐项公理检查通过，依赖均包含于 propext、Classical.choice、Quot.sound，未使用主猜想。以下第 6 节另列的推广为纸笔推论。尚未独立复核或判定优先权。

## 1. 从逐格到逐条对角线

写 $g_{ij}=\gcd(m+i,n+j)$，$U_{ij}=g_{ij}/\gcd(g_{ij},L)$，沿用[互素因子笔记](erdos677-packets.md)。对 $1-k\le\delta\le k-1$ 令

$$
D_\delta=d+\delta,\quad
G_\delta=\operatorname{lcm}_{i-j=\delta}g_{ij},\quad
\rho_\delta=D_\delta/G_\delta,\quad
R_\delta=\frac{D_\delta}{\prod_{i-j=\delta} U_{ij}}.
$$

各项下标都取 $1,\dots,k$。取 $a=\max(\delta,0)$，$b=\max(-\delta,0)$，$l=k-|\delta|$。逐项公因数为 $\gcd(D_\delta,n+b+i)$，$1\le i\le l$。按素数幂取最小公倍数，再用互素因子乘积公式，得

$$
G_\delta=\gcd(D_\delta,M(n+b,l)),\qquad
R_\delta=\rho_\delta\gcd(G_\delta,L). \tag{2}
$$

这是原商与本次所用约化商的精确换算。不能直接把两者等同。

先截断右段到长度 $k$。由 Packets.small_ratio，可取整数 $0<A<B$，$B\mid L$，使得

$$
A P(m,k)=B P(n,k). \tag{3}
$$

不要求这两个系数互素。对每个 $0\le t<k$，有

$$
\begin{aligned}
 A P(m,t)&\equiv B P(n+k-t,t)\pmod{\rho_t},\\
 A P(m+k-t,t)&\equiv B P(n,t)\pmod{\rho_{-t}}.
\end{aligned} \tag{4}
$$

这里 $P(n,0)=1$。直接从乘积同余中约去重叠部分可能非法。正确的消去如下。记重叠子段左边各项为 $y_i$，右边为 $y_i+D$，其中 $D=D_\delta$。取 $M'=\operatorname{lcm}_i y_i$、$G=\gcd(D,M')$、$v=M'/G$、$\rho=D/G$。有 $\gcd(v,\rho)=1$ 且

$$
(y_i+D)v=y_i(v+\rho M'/y_i).
$$

将 (3) 乘 $v^l$，逐项约去正整数 $y_i$，再模 $\rho$ 约去可逆的 $v^l$，得到 (4)。这一步对小素数及高次幂同样有效。

## 2. 统一所有偏移的递推

对固定 $X$，定义 $f_0(k,d)=1,\ f_1(k,d)=kd-X$，其后

$$
f_{j+1}=(k^2-j^2)(d^2-j^2)f_{j-1}-(2j+1)Xf_j,\qquad j\ge1.
$$

令 $E_j=B f_j(k,d)-A f_j(k,-d)$，于是

$$
\begin{aligned}
 E_0 &= B-A,\\
 E_1 &= (A+B)kd-X(B-A),\\
 (k^2-j^2)(d^2-j^2)E_{j-1}&=(2j+1)X E_j+E_{j+1}.
\end{aligned} \tag{5}
$$

关键是证明 $E_k=0$。以下是 Lean 中多项式证明的思路。写

$$
T_k(z)=\prod_{i=0}^{k-1}(X+z-k+1+2i).
$$

对所有整数 $X>k$，证明恒等式

$$
T_k(z)f_k(k,z)-T_k(-z)f_k(k,-z)=0. \tag{6}
$$

固定 $X$ 后左端的 $z$ 次数至多 $2k$。对 $k$ 作强归纳，$k=0$ 显然。取 $0\le t<k$，有

$$
T_k(\pm t)=T_t(\pm k)T_{k-t}(0),\qquad
f_j(k,\pm t)=f_j(t,\pm k).
$$

因此在 $z=t$，第 $t$ 步的相应线性组合由归纳假设消失。第 $t+1$ 步因系数 $z^2-t^2=0$ 也消失，故一直传递到第 $k$ 步。$t=0$ 时直接用首两项。由奇性得到 $1-k,\ldots,k-1$ 共 $2k-1$ 个根。

还差两个根。取 $z=X+k-1$，此时 $T_k(-z)=0$，且由递推归纳有

$$
f_{i+1}(k,z)=(k-i-1)(z+i+1) f_i(k,z).
$$

故 $f_k(k,z)=0$。再取相反数，共有 $2k+1$ 个不同的根，(6) 得证。代回 $T_k(d)=2^kP(m,k)$、$T_k(-d)=2^kP(n,k)$，使用 (3) 就得到 $E_k=0$。

由于 $d\ge k$，(5) 中第 $1$ 至 $k-1$ 步的两个系数都严格为正。如果 $E_{k-1}\le0$，由 $E_k=0$ 倒推得 $E_0\le0$，矛盾。故从末端倒推有

$$
E_j>0\quad(0\le j<k).
$$

这也给出了 $kd(A+B)/(B-A)$ 的有限连分式展开，本文直接使用无除法形式 (5)。

## 3. 为什么同一个余项能吸收此前全部约化商

对于每个 $t\le k$，存在整数 $u$，对所有整数 $z$ 有

$$
f_t(t,-z)=u T_t(z).
$$

事实上 $T_t$ 是首一多项式，$X>k$ 保证它的根均为负数且互异。在这些根处，$T_t(-z)\ne0$，故由 (6) 知 $f_t(t,-z)=0$。减去后者的 $t$ 次项系数乘 $T_t(z)$，得到次数小于 $t$ 且有 $t$ 个根的多项式，必恒为零。$t=0$ 直接成立。

模 $\rho_t$ 有 $d\equiv-t$，交换参数得到

$$
f_t(k,d)\equiv u T_t(k),\qquad f_t(k,-d)\equiv u T_t(-k).
$$

在此模数下，$T_t(k)\equiv 2^tP(n+k-t,t)$，$T_t(-k)\equiv2^tP(m,t)$。由 (4) 得 $\rho_t\mid E_t$。模 $\rho_{-t}$ 时 $d\equiv t$，相同两项的角色互换，使用 (4) 第二式即可。全程无需约去 $u$ 或 2。再用 (5) 中的 $d^2-t^2$ 把整除性传向后续每一步。故

$$
\boxed{\rho_\delta\mid E_j\qquad (|\delta|\le j<k).} \tag{7}
$$

注意 (7) 不保证这些商两两互素。

## 4. 中心带的乘积下界

记 $W_j=\prod_{|i-l|\le j}U_{il}$，$V_j=\prod_{\delta=-j}^j(d+\delta)$，$K_j=k\prod_{i=1}^j(k^2-i^2)$，$O_j=(2j+1)!!$。空积取 1。由 (5) 和正性，

$$
E_0 X\le (A+B)kd,\qquad (2j+1)X E_j\le (k^2-j^2)(d^2-j^2)E_{j-1}.
$$

相乘并约去中间余项，得到

$$
E_j O_j X^{j+1}\le (A+B)K_j V_j. \tag{8}
$$

另一方面，由 (2)、(7)，每个 $d+\delta$ 都整除 $L W_j E_j$。对这连续 $2j+1$ 个整数使用乘积整除阶乘乘以最小公倍数的旧定理，得 $V_j\mid (2j)!\,L W_j E_j$。结合 (8) 并约去正整数 $E_j$，得到

$$
\boxed{O_j X^{j+1}\le (A+B)K_j(2j)!\,L W_j
\le 2K_j(2j)!\,L^2 W_j.} \tag{9}
$$

Lean 中的 window_dvd、window_upper、strip_bound、strip_uniform 分别对应这些步骤。这里对每一个半宽同时有下界，使用同一对起点和同一个系数比。取 $j=0$ 还可从 $E_0\ge1$ 直接得 $X\le2Lkd$（height_gap）。

## 5. 排除间距两邻项各有一个过大素因子的情况

记 $u=\rho_{-1},v=\rho_1$。由 (7)，二者都整除 $E_1$，又 $\gcd(u,v)\mid2$，所以 $uv\mid2E_1$。在 (5) 取 $j=1$，用 $E_2\ge0$ 和 $E_0\le L$，得到

$$
3Xuv\le2(k^2-1)(d^2-1)L. \tag{10}
$$

式 (10) 对单向整除也成立。现在假设两段最小公倍数相等。令 $H=L^3(m+n+2k)$，由 $k\le L$ 与 $d\le X\le m+n+2k$，(10) 给出 $uv\le H$。

若素数 $p\mid d-1$ 且 $p^2>H$，则由[公因数平方界](erdos677-gcd.md) Cross.power_square，$p$ 不整除共同最小公倍数。因而它不能整除 $G_{-1}$，只好整除 $u$。同理，若素数 $q\mid d+1$ 且 $q^2>H$，则 $q\mid v$。这会给出 $uv\ge pq>H$，矛盾。

若 $d-1,d+1$ 均为素数，就有 $(d-1)^2\le H$。再用 $X\le2Lkd$，$d\le2(d-1)$ 以及 $m+n+2k\le2X$，得 $X^2\le32k^2 L^5 X$，即 (1)。以上均已形式化。

## 6. 推论及边界（以下为纸笔）

1. 若 $d-1=c_-p$、$d+1=c_+q$，其中 $p,q$ 为素数且 $c_\pm\le C$，同一证明得 $X\le32 C^2 k^2 L^5$。当 $\log m/k\to\infty$ 时，$L\le4^k$ 与 height_gap 给出 $\log d\sim\log m$。于是至少一个邻项的最大素因子不超过 $d^{1/2+o(1)}$。
2. 在任意中心带内，若 $j+1$ 个不同偏移各自满足 $d+\delta=c_\delta p_\delta$，其中 $p_\delta$ 素且 $1\le c_\delta\le C$，则在相等假设下有

$$
X\le \max\left\{8C^2 k^4 L^5,\;
\frac{2^{j+1}C^{j+1} K_j(2j)!\,L^2}{O_j}\right\}.
$$

证明分两种情况。若某个 $p_\delta^2\le H$，由 $d/k\le d-k+1\le d+\delta$ 得 $X\le 2 C L k^2 p_\delta$，推出第一界。否则所有选中对角线的 $p_\delta$ 都不整除共同最小公倍数，因此每条对应的互素因子乘积整除 $c_\delta$。另 $j$ 条的乘积各至多 $d+j\le2X$，故 $W_j\le C^{j+1}(2X)^j$。代入 (9) 即得第二界。
3. 由 (9) 和 $L\le4^k$，统一于 $j$ 有 $\log W_j\ge (j+1)\log X-O(k+(j+1)\log k)$。因此若 $\log k=o(\log m)$，每个中心带至少有 $j+1-o(k)$ 条对角线包含非平凡 $U$。这里每条线的全部 $U$ 的乘积至多 $d+j\le2X$。这对小 $j$ 可能是空界，应优先用 (9) 的有限形式。

**剩余问题。** 递推和端点同余用到了乘积方程。它们不能代替完整的最小公倍数相等条件。当各邻项分解为许多较小因子时，(10) 和平方界仍可能同时成立。后续可将正反两种对角线联合，或研究 $E_j$ 中除了已强制的约化商之外还有哪些素因子必须出现。未执行候选枚举。[Danesh–Bianchetti](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf) 已讨论对角分解、中心对角线及间距的整除限制。未对有限连分式恒等式及本次应用作完整文献查重。
