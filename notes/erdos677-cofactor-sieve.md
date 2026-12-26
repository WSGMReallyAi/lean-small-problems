# Erdős 677 的余因子区间筛与平方对数高度界

取整数 $k\ge2$、$n\ge0$、$m\ge n+k$，记 $I_m=(m,m+k]\cap\mathbb N$，$M(a,r)=\operatorname{lcm}(a+1,\ldots,a+r)$，$M_a=M(a,k)$，$L_h=M(0,h)$，空集最小公倍数取 1。只要求 $M_m\mid M_n$。下文 $R=m/k$ 表示相对高度，和[辅助系数笔记](erdos677-auxiliary.md)的行列式绝对值是两个不同的量。本篇式中 $\log$ 均指自然对数。

核心是把同一既约方向的所有公因数放入一个整数区间。区间的二项式上界只需支付一次低层 $L_h$。再按方向排序，所有区间的总长度可用相邻既约分数间距控制。该机制同时处理任意长度，不要求某个预先指定的有理方向靠近 $m/n$。

## 1. 方向区间的精确分解

任意选 $s,t,h\ge0$，定义
$$
N_*(s,t)=\operatorname{lcm}_{x\in I_m,\ y\in I_n,\ tx\ne sy}\gcd(x,y).
$$

给定互素正整数 $u,v$，记
$$
a_{uv}=\max\{h,\lfloor m/u\rfloor,\lfloor n/v\rfloor\},\qquad
b_{uv}=\min\{\lfloor(m+k)/u\rfloor,\lfloor(n+k)/v\rfloor\}.
$$
令 $S$ 包含所有满足 $tu\ne sv$、$a_{uv}<b_{uv}$ 的互素正整数对，且仅包含这些对。必有 $u\le(m+k)/(h+1)$ 和 $v\le(n+k)/(h+1)$。对每个这样的方向记 $r_{uv}=b_{uv}-a_{uv}$。

分解 $x=ud,\ y=vd$，其中 $d=\gcd(x,y)$。若 $d>h$，则 $d$ 恰落在 $(a_{uv},b_{uv}]$ 内。反过来，这一段中的每个整数 $d$ 都给出一格，且 $\gcd(ud,vd)=d$。由此
$$
\operatorname{lcm}(L_h,N_*(s,t))
=\operatorname{lcm}\bigl(L_h,\operatorname{lcm}_{(u,v)\in S}M(a_{uv},r_{uv})\bigr). \tag{1}
$$
特别地，$h=0$ 精确恢复 $N_*$。当 $s=t=1$，不相交保证所有格都被保留。右段每个素数幂在左段有承载项，故 $M_m=N_*(1,1)$。此处用到了 $M_m\mid M_n$，式 (1) 本身不需要。

对每一段 $M(a,r)$ 有
$$
 M(a,r)\mid L_r\binom{a+r}{r}.
$$
证明可用[对齐整除笔记](erdos677-alignment.md)的最小损耗定理 $\ell(0,r)\mid\ell(a,r)$，其中 $\ell(a,r)=\prod_{j=1}^r(a+j)/M(a,r)$。每个 $r_{uv}\le\lceil k/u\rceil\le k$，故 $h\ge k$ 时
$$
\operatorname{lcm}(L_h,N_*(s,t))
\mid L_h\operatorname{lcm}_{(u,v)\in S}\binom{b_{uv}}{r_{uv}}. \tag{2}
$$
[DirectionSieve.lean](../LeanSmallProblems/Erdos677/DirectionSieve.lean) 的 Sieve.exact、interval_dvd、sieve_dvd、upper 核验了上述分解和可用于高估的乘积界。upper 可使用包含实际余因子对的任意有限超集，空区间贡献 1。

## 2. 所有方向的总开销

以下取 $s=t=1,\ h\ge k$。记
$$
 c_{uv}=\lceil k/u\rceil,\qquad W=\sum_{(u,v)\in S}c_{uv},\qquad
 U=(m+k)/h.
$$
每段有 $b_{uv}\le (R+1)c_{uv}$。将 $z=1/(R+1)$ 代入 $(1+z)^{b_{uv}}$ 的二项展开，只取第 $r_{uv}$ 项，即得
$$
 \binom{b_{uv}}{r_{uv}}
 \le (R+1)^{r_{uv}}\exp(b_{uv}/(R+1))
 \le [3(R+1)]^{c_{uv}}.
$$
用连续乘积整除 $(k-1)!M_m$ 和式 (2)，得到
$$
 R^k\le M_m\le L_h[3(R+1)]^W. \tag{3}
$$

每个互素方向有 $u>v\ge1$。按 $v/u$ 严格递增排序，设有 $j$ 项。令 $z_i=(m+k)v_i/u_i-n$，则 $0<z_i\le2k$，因为 $v_i/u_i=y/x$，其中 $m<x\le m+k$ 和 $n<y\le n+k\le m$。相邻分数交叉相乘的差是正整数，故
$$
 z_i-z_{i-1}\ge\frac{m+k}{u_i u_{i-1}}\ge\frac h{u_i}\qquad (2\le i\le j).
$$
又 $c_i\le(k+u_i)/u_i\le(k+U)/u_i$。对 $i\ge2$ 按差值求和，得到
$$
 \frac Wk\le\frac{c_1}k+\frac{2k}h+\frac{2(m+k)}{h^2}. \tag{4}
$$
空集时约定 $c_1=0$。一般有 $c_1\le(k+1)/2$。若 $R>1$，还可用 [DirectionHeight.lean](../LeanSmallProblems/Erdos677/DirectionHeight.lean) 的 direction 对首个实际方向 $u_1/v_1$ 给出
$$
 m+1\le(k-1)4^{u_1+v_1+\mathbf1_{v_1=1}}\le(k-1)4^{2u_1},
 \qquad
 \frac{c_1}k\le\frac{2\log4}{\log R}+\frac1k. \tag{5}
$$
这里必须取实际出现的方向集 $S$，随意扩大后不能保证 (5)。[FareyCost.lean](../LeanSmallProblems/Erdos677/FareyCost.lean) 对首项使用 $(k+1)/2$，其余项用相邻分数间距，避免另行估计方向总数。[BinomialRate.lean](../LeanSmallProblems/Erdos677/BinomialRate.lean) 给出整数参数的二项式估计。

## 3. 纸笔推论，显式常数

设 $k\ge32,\ \lambda=\log R\ge32$。则
$$
 \boxed{m>\frac1{128}k^2\lambda^2.} \tag{6}
$$
否则取 $h=\lceil k\lambda/3\rceil$。由 (4)、(5) 和 $2\log4<3$，
$$
 \frac Wk\le\frac9\lambda+\frac1k+\frac{18}{128}+\frac{18}{k\lambda^2}
 <\frac{46}{100}.
$$
由于 $\log L_h\le h\log4$，$\log4<7/5$，$\log(3(R+1))\le\lambda+2$，(3) 两侧取对数后给出
$$
 1\le\frac75\left(\frac13+\frac1{k\lambda}\right)
 +\frac{46}{100}\left(1+\frac2\lambda\right)<1,
$$
矛盾。这一版本不需要素数定理。

上一轮 [DirectionGap](../LeanSmallProblems/Erdos677/DirectionGap.lean) 的几何漏网族有 $n=(b+1)^2 k,\ m=(b+2)(b+1)k$。例如 $b\ge e^{16}$ 且 $k\ge b^2$ 时，$\lambda\ge32$，而 $m\le 4k^2$，由 (6) 立即排除 $M_m\mid M_n$。该推论只涉及此族的部分范围。

## 4. 纸笔推论，渐近常数

考虑任意 $k\to\infty$ 且 $M_m\mid M_n$ 的不相交区间序列。必有 $R\to\infty$。否则某子序列满足 $m\le Ck$，由素数定理，充分大时 $(m,m+m/C]$ 内有素数。该素数整除 $M_m$ 却大于 $n+k$。这一论证只需要固定比例区间内最终有素数。

再用素数定理的切比雪夫函数形式 $\log L_h=\psi(h)\sim h$。固定 $0<\theta<1$，取 $h=\lceil\theta k\lambda\rceil$。由 (3) 得 $W/k\ge1-\theta-o(1)$。由 (4)、(5) 得
$$
 1-\theta-o(1)\le\frac{2(m+k)}{\theta^2 k^2\lambda^2}+o(1).
$$
这一步不需要预先假设 $m/(k^2\lambda^2)$ 有界。取 $\theta=2/3$ 优化 $\theta^2(1-\theta)/2$，得到
$$
 \liminf\frac{m}{k^2\log^2(m/k)}\ge\frac2{27}.
$$
特别地，充分大时 $m>k^2$，于是
$$
 \boxed{\liminf\frac{m}{k^2\log^2 k}\ge\frac2{27}.}
$$
若仅利用 $\log L_h\le h\log4$，取 $\theta=2/(3\log4)$ 可得常数 $2/(27\log^2 4)$。

**两起点联合形式。** 保留方向区间的实际宽度还能给出左起点的下界。由
$$
 z_i\le(m+k)(n+k)/m-n=k\bigl(1+(n+k)/m\bigr)
$$
可将 (4) 中后两项的共同系数 2 换成 $1+(n+k)/m$。仍取 $\theta=2/3$，则
$$
 \liminf\frac{(m+k)(1+(n+k)/m)}{k^2\log^2(m/k)}\ge\frac4{27}.
$$
分子为 $m+n+O(k)$。又由 $M_m\mid M_n$、连续乘积整除式与第 1 节的单区间上界，
$$
 \frac{(m+1)^k}{(k-1)!}\le M_m\le M_n\le L_k\frac{(n+k)^k}{k!}.
$$
由于 $L_k^{1/k}\to e$，可得 $m+1\le(e+o(1))(n+k)$。因此
$$
 \liminf\frac{m+n}{k^2\log^2 k}\ge\frac4{27},\qquad
 \liminf\frac{n}{k^2\log^2 k}\ge\frac{4}{27(e+1)}.
$$

## 5. 证明范围与来源

上面第 3、4 节的常数为纸笔推导。项目的 Lean 证明采用单独的整数阈值与对数底数，不能将该验证范围直接套到 $1/128$ 或 $2/27$ 上。结论约束假设整除时的起点，没有证明所有可能的起点都不可行。

[六频判据笔记](erdos677-sums.md)已有更强的纸笔渐近结论。若接受其中第 3 节的解析论证，$n$ 与 $m-n$ 均须超过某个超多项式函数。那条路线借助 Suzuki 的素数指数和估计，解析部分尚未形式化。本篇提供不依赖该指数和的独立推导，特别是式 (6) 的显式范围和方向筛的整数形式，便于在 Lean 内核验。

有关连续乘积、周期损耗与 Kapre 对齐引理的文献见[既有核对记录](erdos677-literature.md)和[对齐整除](erdos677-alignment.md)。此次还用 alphaXiv 检索了题号、相等最小公倍数、二次下界和 Farey 间距，检索结果包括 [Kapre 的预印本](https://hexagonmath.org/2612.05245)。先前文献中起点线性下界、间距下界、固定长度时的起点上界与这里的起点渐近下界须分别比较。检索范围有限，未据此断言首创性。
