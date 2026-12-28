# Erdős 677 的割、首个非零幂和与乘法关系

2026-12-28。设 $m,n,k$ 为非负整数，$k>0$，$m\ge n+k$。写
$$
 x_i=m+i,\quad y_j=n+j,\quad M_u=\operatorname{lcm}_{i=1}^k(u+i),
 \quad P_u=\prod_{i=1}^k(u+i),\quad L_k=\operatorname{lcm}(1,\ldots,k).
$$
主假设只需 $M_m\mid M_n$。$H=\log m$，对数均取自然底。以下 $L$ 专指标号上界，区别于 $L_k$。以行、列各 $k$ 个顶点作二部图，边权为
$$
 g_{ij}=\gcd(x_i,y_j),\quad U_{ij}=g_{ij}/\gcd(g_{ij},L_k),
 \qquad w_{ij}=\log U_{ij}.
$$
只把 $w_{ij}>0$ 的边计入连通性。一个割的代价是横跨两侧的所有边权之和，互补的割视为同一个。平衡指每一侧行数等于列数。

**本轮结论。** 以下渐近结论均指 $k$ 充分大，$C$ 可取充分大的绝对常数。

* 任意等势非空真行列子集的乘积比和全表乘积比在 $H\ge C k\log^3 k/\log\log k$ 时乘法独立。此项不限制跨割因子。
* 对任意平衡的非平凡割，令一侧有 $t$ 行，$e=k/\gcd(k,t)$。有一个由两侧位置决定的正整数 $r\ll\log^2 k/\log\log k$。若 $H\ge C k\log^3 k/\log\log k$，割代价 $b$ 必须满足
  $$
   e(b+B_0)\ \ge\ 2r(H-O(\log k)),\qquad B_0\le2\log((k-1)!L_k).
  $$
  这里 $B_0$ 可以按整张表精确计算。$r$ 是下文 (9) 所给权重的首个非零阶。有限形式只用一个不整除 $k$ 的素数。
* 若 $H\ge C(k\log(2k))^{3/2}$，则代价至多 $H/(16\sqrt k)$ 的非平凡割至多一个，且必平衡。可同时选去一行和一列，使余下 $2k-2$ 个数乘法独立。证明允许任意整数指数。
* 低于全表恢复的门槛仍有局部约束。若能分离前 $N$ 阶，则在代价满足 (8) 的任意分块中，任取 $d$ 块共 $t\le N+1$ 行，必有 $(L+1)^d\le Lt+1$。全表恢复时，所有 $q$ 块同时满足 $(L+1)^{q-1}\le k$。

上述结论均不依赖外部雅可比估计。Lean 已验证有限形式，渐近估计、优化常数、图论与乘法秩推论为纸笔，范围见 §8。尚不能排除有一个例外割、所有割都较重或其余高度的真实碰撞。

## 1. 把行列整除改写为乘积的高度

写 $d_i=x_i/\prod_j U_{ij}$，$d'_j=y_j/\prod_i U_{ij}$。格子因子两两互素，故两类商都是正整数。令
$$
 B_0=\sum_i\log d_i+\sum_j\log d'_j,\qquad
 E(u,v)=\sum_{i,j}w_{ij}|u_i-v_j|.
$$
$L_k$ 整除每段的最小公倍数。每个超过 $L_k$ 中相应指数的素数幂，在每段至多出现一次。由逐素数取最高层或[原有全表公式](erdos677-packets.md)，$\prod U_{ij}=\gcd(M_m,M_n)/L_k$。单向整除下 $\gcd(M_m,M_n)=M_m$，又 $P_n<P_m\le(k-1)!M_m$，因而
$$
 B_0=\log(P_m P_n L_k^2/M_m^2)\le 2\log((k-1)!L_k).                 \tag{1}
$$
若无单向整除，上界右边加 $2\log(M_m/\gcd(M_m,M_n))$ 即可。

取任意整数权重 $u_i,v_j$，令
$$
 Z=\frac{\prod_i x_i^{u_i}}{\prod_j y_j^{v_j}},\qquad
 \mathcal H(Z)=\log(a b')\quad(Z=a/b'\text{ 既约且 }a,b'>0).
$$
记 $D(u,v)=\sum_i|u_i|\log d_i+\sum_j|v_j|\log d'_j$。有
$$
 \boxed{\quad |\mathcal H(Z)-E(u,v)|\le D(u,v).\quad}               \tag{2}
$$
事实上，格子部分 $\prod U_{ij}^{u_i-v_j}$ 的高度恰为 $E$，逐素数用三角不等式即可。Lean 用到的是上界，允许分子分母尚未约分。若 $Z\ne1$，则对数的积分下界给出
$$
 |\log Z|\ge1/\max(a,b')=\exp(-(\mathcal H(Z)+|\log Z|)/2)
 \ge\exp(-\mathcal H(Z)).
$$
这同时说明小于 $\exp(-E-D)$ 的读数必须为零，以及当 $|\log Z|\le1$ 时可以使用更强的一半指数。

## 2. 从一个乘积关系构造一个二项式

由 [Packets.small_ratio](../LeanSmallProblems/Erdos677/Packets.lean) 和 [PeakSlope.direction](../LeanSmallProblems/Erdos677/PeakSlope.lean)，有
$$
 A P_m=B P_n,\quad 0<A<B,\quad B\mid L_k\le4^k,\quad
 \xi^k=B/A,\quad 1<\xi\le4,\quad |m-\xi n|\le4k .
$$
$A,B$ 无须约分。有限判据另设 $n\ge2k$，故 $m/n\le6$。所讨论的渐近范围内有 $n\ge m/5$。

令两侧权重各自零和，各自绝对值总和不超过 $W$。令
$$
 C_j=\sum_i u_i(-i)^j,\qquad D_j=\sum_i v_i(-i)^j,
 \qquad r=\min\{j:C_j\ne0\text{ 或 }D_j\ne0\}.
$$
非零权重时 $1\le r\le k-1$，由插值可知。对数展开给出
$$
 \left|\log Z+\frac{C_r-(m/n)^rD_r}{r m^r}\right|
 \le T_m(r)+T_n(r),\qquad T_a(r)=2W(k/a)^{r+1}.                   \tag{3}
$$
若 $Z=1$，就构造出一个明确非零的辅助整式
$$
 F(X,Y)=C_r Y^r-D_r X^r,\qquad
 |F(m,n)|\le n^r m^r r(T_m(r)+T_n(r)).
$$
它的系数至多 $W k^r$。重点在能否保证 $r$ 小，以及如何避免首项在周期方向上继续抵消。

约分 $r/k=s/a$，此处 $a$ 是方向分母，和割大小的分母 $e$ 不同。若 $a>\lfloor\log_2 k\rfloor$，则
$$
 A^s C_r^a-B^s D_r^a\ne0 .
$$
当 $D_r=0$ 时直接成立。其余情形若相等，取 $v_p(B)>v_p(A)$ 的素数，$a$ 必整除 $v_p(B)-v_p(A)$，与 $B\mid L_k$ 矛盾。这正是[幂次方向障碍](erdos677-peak-precision.md)在有理数域的特例。置 $M_r=1+4^r W k^r$，用幂差分解得到
$$
 1\le A^s(2M_r)^a|C_r-\xi^r D_r| .
$$
因为 $|(m/n)^r-\xi^r|\le12^r(4k/n)$，可把所有实际系数消去。定义 $\operatorname{Height}(N,W)$ 为每个 $1\le r\le N$ 都有 $a>\lfloor\log_2 k\rfloor$ 且
$$
 L_k^s(2M_r)^a\left[
 m^r r (T_m(r)+T_n(r))+12^r\frac{4k}{n} W k^r
 \right]<1.                                                         \tag{4}
$$
于是 $Z=1$ 强迫所有 $0\le j\le N$ 同时有 $C_j=D_j=0$。这一步没有对 $u,v$ 的形状、相同支撑或非零项数作要求。

**统一高度估计。** 若 $1\le W\le 2k^2$，$N\lfloor\log_2 k\rfloor<k$，则 $H\ge C k N\log(2k)$ 对 $N\ge1$ 足以保证 (4)。确实 $a\ge k/r$，$s\le r$，$\log L_k=O(k)$，$\log(2M_r)=O(r\log(2k))$。由 $m/n\le6$ 得方括号至多 $\exp(-H+O(r\log(2k)))$，前面的因子至多 $\exp(O(kr\log(2k)))$。若 $W\le k^{C_1}$，只需允许常数依赖固定的 $C_1$。

## 3. 三种不同的幂和检测

设 $C_j=0$ 对所有 $j\le N$ 成立。等价地，对次数至多 $N$ 的每个整数多项式 $P$ 有 $\sum_i u_i P(-i)=0$。

**局部插值。** 若 $u$ 的非零位置包含在 $T$ 中，$|T|\le N+1$，对每个 $i\in T$ 代入 $P(X)=\prod_{j\in T\setminus\{i\}}(X+j)$ 就得 $u_i=0$。允许 $v$ 有任意支撑。

**一个素数。** 令 $p$ 素，$1\le h\le p-1$，$h(p-1)\le N$，$0\le j<p$。取
$$
 P_j(X)=(1-(X+j)^{p-1})^h.
$$
在 $X=-i$ 处，若 $i\equiv j\bmod p$，括号模 $p^h$ 等于一。否则由 Fermat 小定理，括号是 $p$ 的倍数。于是
$$
 p^h\ \Bigm|\sum_{i\equiv j\bmod p}u_i,\qquad
 W<p^h\ \Longrightarrow\ \sum_{i\equiv j\bmod p}u_i=0.              \tag{5}
$$
若再有 $p\nmid k$，区间 $[1,k]$ 中余 $1$ 的位置比余 $0$ 的位置多一个。除去 $1$ 后，双射为 $i\mapsto i+1$。若所有 $u_i+c$ 是 $d$ 的倍数，两类分别求和再相减得
$$
 \boxed{\ d\mid c.\ }                                               \tag{6}
$$
一般权重未必由单个素数恢复，例如在位置 $1,1+p$ 分别赋 $1,-1$，其余赋零，各类和都为零。若 $p\mid k$，两类数目相同，上述差分推理失效。取 $k=2p$，前 $p$ 个位置为 $1$，后 $p$ 个位置为 $-1$，各类和为零且全部同余于 $1\bmod 2$。这两个例子只说明剩余类信息本身的局限。

**任意有限素数族。** 取有限素数集 $\mathcal P$，各自选 $h_p$ 满足 (5) 中的次数和大小条件，且
$$
 \sum_{p\in\mathcal P}(p-1)>k.                                      \tag{7}
$$
令 $f(X)=\sum_i u_i X^i$。在任何 $p$ 次单位根上按 $i\bmod p$ 分组，得 $f$ 为零。不同素数的本原单位根互不相交，故 $f$ 有超过 $k$ 个根，只能恒为零。同理恢复 $v$。条件 (7) 足够，未主张必要。

**两个阶数范围。** 以下用素数定理的标准推论 $\pi(2x)-\pi(x)\sim x/\log x$，只在纸笔选择参数时使用。

1. 对任意 $W\le2k^2$，取 $X=C_1\sqrt{k\log(2k)}$，$\mathcal P$ 取 $[X,2X]$ 的全部素数，$h_p=5$，$N=\lceil10X\rceil$。$C_1$ 充分大时 (7) 和全部大小条件成立。于是任意非零权重的首个非零阶 $r\le N$。这与[镜像幂和的 Jensen 估计 §5](erdos677-mirror-sign.md)同阶。这里把系数的整数性用于逐类恢复，另有每个素数的精确信息。
2. 若只需 (6)，取 $X=C_2\log k$，$C_2$ 充分大。区间 $[X,2X]$ 内所有素数的对数和大于 $\log k$，其中至少有一个 $p\nmid k$。取 $h=\lceil 3\log k/\log p\rceil$，则 $h\le p-1$，$p^h>2k^2$，且 $h(p-1)\ll\log^2 k/\log\log k$。对任意 $u_i\equiv-c\bmod d$ 且 $d\nmid c$ 的权重，这给出远小于全表界的首个非零阶上界。这里对 $k$ 与 $d$ 的素因子无额外要求。

## 4. 标号的联合约束

考虑所有行列标号 $f_i,g_j\in\{0,\ldots,L\}$，要求各份标号分别满足 $\sum_i f_i=\sum_j g_j$ 及 $E(f,g)\le B_*$。取两份这样的标号 $(f,g),(f',g')$。令
$$
 4 k^2 L(1/m+1/n)<\exp(-2LB_0-2B_*).                               \tag{8}
$$
若两份行总和模 $k$ 相同，令 $c=(\sum f_i-\sum f'_i)/k$。有 $|c|\le L$，$u=f-f'-c$，$v=g-g'-c$ 各自零和。$D(u,v)\le 2L B_0$，$E(u,v)\le2B_*$。将对数中的 $\log m,\log n$ 消去，用 $\log(1+i/m)\le i/m$ 得 $|\log Z|$ 至多为 (8) 左端。因此 (2) 迫使 $Z=1$。

设 (4) 对 $W=2kL$ 成立。于是两份标号去掉公共平移后，前 $N$ 阶幂和相同。结合 §3，可得三个结论。

* 若两份行总和相同，则 $c=0$。行侧若有差异，至少有 $N+2$ 个不同位置。列侧单独也成立。在给定 $t\le N+1$ 个位置以外全取零的行标号，最多 $Lt+1$ 种，列侧不必有同样的小支撑。
* 若只取一个合适的 $p\nmid k$，且逐行 $d\mid f_i-f'_i$，则由 (6) 有 $kd\mid\sum f_i-\sum f'_i$。即使 $d$ 与 $k$ 不互素也成立。逐列的版本同理。
* 若有 (7)，则相同剩余类只能相差一个公共平移。模掉这一平移，整族大小至多 $k$。这里的 $k$ 只来自行总和的模数。

**应用于任意分块。** 把全部顶点分成 $q$ 个非空平衡块，设所有跨块边权之和为 $b$。每块取一个常数标号，$E\le Lb$。取 $B_*=Lb$。若有 (7)，固定一个块为零，其余块任取，得到
$$
 (L+1)^{q-1}\le k.
$$
更准确地，设各块有 $t_j$ 行，则其余块的标号向量到 $\sum_j t_j f_j\bmod k$ 的映射单射。若只有前 $N$ 阶，任取 $d$ 块合计 $t\le N+1$ 行，把其余块统合为零，就得到 $(L+1)^d\le Lt+1$。例如取 $L\ge1$，令 $d$ 是使 $(L+1)^d>L(N+1)+1$ 的最小正整数。若 $q\ge d$，最小 $d$ 块行数和至多 $kd/q$，又至少为 $N+2$，故 $q\le kd/(N+2)$。这个估计允许 $N$ 尚不足以控制全表。

特别地，$H\ge k^{1+\delta}$，$0<\delta<1/2$ 固定，取 $L=\lfloor k^{\delta/2}\rfloor$、$N=\lfloor c k^\delta/\log(2k)\rfloor$，$c>0$ 充分小。若 $b\le H/(8L)$，(1)、(4)、(8) 同时成立。这里 $d=O_\delta(1)$，故 $q=O_\delta(k^{1-\delta}\log k)$。§6 的平衡论证在该范围也适用。

## 5. 一个割与一个素数

对单个平衡割，设一侧为 $I,J$，$|I|=|J|=t$，$0<t<k$，设 $g=\gcd(k,t)$，$e=k/g$，$c=t/g$。取
$$
 u_i=e\,1_I(i)-c,\qquad v_j=e\,1_J(j)-c .                           \tag{9}
$$
有 $0<c<e$，两侧零和，各自的绝对值和至多 $k^2$。若有一个 §3 的适用素数 $p\nmid k$，则 (6) 表明这些权重不能让前 $N$ 阶全部为零。故 $r\ll\log^2 k/\log\log k$，所有割共用同一个素数和同一个阶数上限。若 $H\ge Ck\log^3 k/\log\log k$，则 (4) 成立，必有 $Z\ne1$。

在有限版本，直接把 $f=e\,1_I,\ g=e\,1_J,\ f'=g'=0$ 代入 §4 的第二条。只要 $e\le L$、(4)、(8) 和单素数条件同时成立，就得到 $ke\mid et$，与 $0<t<k$ 矛盾。[CutShift.forbidden](../LeanSmallProblems/Erdos677/CutShift.lean) 甚至只要求行标签是 $e$ 的倍数且总和为 $et$，列侧只要等和且满足标号范围及代价界。

**保留精确高度会得到更强的不等式。** 由 (3) 和 $r\ge1$，
$|\log Z|\le \exp(-rH+O(r\log(2k)))$。结合 (2) 后的强间隙和 $E=e b,\ D\le e B_0$ 得
$$
 \boxed{\quad
  2r(H-O(\log(2k)))\le
  \mathcal H\!\left(
    \left(\frac{\prod_{i\in I}x_i}{\prod_{j\in J}y_j}\right)^e(A/B)^c
  \right)\le e(b+B_0).\quad}                                       \tag{10}
$$
这一步同时保留共同尺度、割上的实际约分与周期系数。若该割两侧平均下标均为 $(k+1)/2$，则 $r\ge2$，首阶下界自动翻倍。小 $e$ 的割更难存活。大 $e$ 时 $eB_0$ 可能已经超过左端，即使 $b=0$ 也不能仅凭 (10) 宣布矛盾。

### 5.1 与整表乘积比的乘法独立性

还有一个不需要小割假设的结论。令 $f_i,g_j$ 为任意整数，$\sum f_i=\sum g_j=t$，$k\nmid t$。设 $R=\prod_i x_i^{f_i}/\prod_j y_j^{g_j}$，$T=P_m/P_n=B/A$，并定义
$$
 u_i=kf_i-t,\quad v_j=kg_j-t,\qquad
 \Delta=k\log R-t\log T .
$$
设两侧调整后的绝对值总和均至多 $W$，成立 (4)，存在 §3 的一个合适素数 $p\nmid k$，另外满足
$$
 \lfloor\log_2 k\rfloor\,(2W k/m+2W k/n)<1/L_k.                     \tag{11}
$$
则对**任意** $a,b\in\mathbb Z$，有
$$
 \boxed{\quad R^a=T^b\quad\Longrightarrow\quad a=b=0.\quad}         \tag{12}
$$

证明如下。若 $\Delta=0$，由 (4)、(5)、(6) 取 $d=k,c=t$，即得 $k\mid t$，矛盾。另一方面，$0<|\Delta|\le 2Wk/m+2Wk/n$。因 $T>1$，可取素数 $\ell$ 使 $1\le v_\ell(T)\le\lfloor\log_2 k\rfloor$，这个素数与 §3 的 $p$ 可以不同。若 $a\ne0$，对 $R^a=T^b$ 分别取对数与 $\ell$ 进赋值，消去 $b/a$ 得
$$
 v_\ell(T)\Delta=
 (k v_\ell(R)-t v_\ell(T))\log T .
$$
右边括号是非零整数。又 $\log T\ge (B-A)/B\ge1/L_k$，与 (11) 矛盾。故 $a=0$，继而 $b=0$。

对于任意固定的多项式权重界，$H\ge Ck\log^3 k/\log\log k$ 即足够，常数可依赖多项式次数。特别地，**任一非空真行集与同样大小的列集所给出的乘积比，都和整表乘积比乘法独立**。不论两边选取的下标是否相同，也不需要先固定 $t$。这还说明任何平衡二分的两块乘积比彼此乘法独立，因为它们的积为 $T$。不同二分的全部比值之间未必独立，例如互补两块的比值相乘就是 $T$。

**可直接用于素数分布的判据。** 一个平衡真块的乘积比与 $T$ 的赋值向量不能成比例。因此必有两个素数使相应的二阶行列式非零。再作一张图，若某素数在全部 $2k$ 项中只出现在 $x_i,y_j$，且两处正指数相等，就连边 $ij$。真碰撞时每个出现的素数 $\ell>k$ 都给出这样的边。任意乘法关系 $\prod x_i^{a_i}=\prod y_j^{b_j}$ 必使端点指数相等。若图连通，全体指数相同，$T>1$ 迫使全零。若恰有两个连通分量且各自平衡，按分量取常值便是上述两块乘积比的乘法关系，也只能全零。这时全部 $2k$ 项乘法独立。这个图与 $U_{ij}>1$ 的图不同，小素数可能在多处出现。

## 6. 任意删格与乘法秩

以下只用主假设，$H\ge C(k\log(2k))^{3/2}$。取 $L=\lfloor\sqrt k\rfloor$，$W=2kL$，用 §3 的有限素数族给出 $N\ll\sqrt{k\log(2k)}$。由 §2 可保证 (4)。这比[镜像有符号高度 §7](erdos677-mirror-sign.md)所用的 $Ck^2$ 门槛低，代价是这里只控制分割和部分乘法独立性，不含原结论中所有正反窗口。

**平衡自动成立。** 对任意顶点子集，令 $I,J$ 为其行列，$b$ 为割代价。以指示函数作权重，有
$$
 \left|\log\frac{\prod_{i\in I}x_i}{\prod_{j\in J}y_j}\right|\le B_0+b,\qquad
 \log\frac{\prod_{i\in I}x_i}{\prod_{j\in J}y_j}
   =(|I|-|J|)H+O(k).
$$
第一式由 (2)，第二式只用 $n\ge m/5$。故当 $B_0+b+O(k)<H$ 时必有 $|I|=|J|$。这也适用于高于 $k\log k$ 且 $b\le H/2$ 的渐近范围，具体要求 $H/(k\log k)\to\infty$。

**至多一个例外。** 若整个分块的跨块代价 $b\le H/(8\sqrt k)$，则每个块平衡。由 (1) 有 $L B_0=o(H)$，所以 (8) 对 $B_*=Lb$ 成立。§4 给出 $(L+1)^{q-1}\le k$，而 $(L+1)^2>k$，故 $q\le2$。若有两个不同的非平凡割，各自代价至多
$$
 \tau=H/(16\sqrt k),
$$
把每个顶点按在两个割中的归属分组，至少产生三个非空块，跨块代价至多 $2\tau$，矛盾。

任意删去总权重至多 $\tau$ 的边后，至多剩两个连通分量。若有两种删除方式均使图断开，它们产生的是同一个二分。支持图本身若不连通，则它的分量也满足此结论。上述估计没有排除最后一个二分。

**有向的 Hall 割。** 设 $b_+$ 是 $I\times J^c$ 上的总权，$b_-$ 是 $I^c\times J$ 上的总权。从 §1 的分解有
$$
 b_+-b_-=(|I|-|J|)H+O(k)+O(B_0).
$$
因此删除总权重至多 $\tau/4$ 后，$|I|>|J|$ 时不可能把 $I$ 的所有邻居限制在 $J$ 内。若 $0<|I|=|J|<k$，且 $b_+\le\tau/4$，则 $b_++b_-\le\tau$，因 $k+B_0=o(\tau)$。所有这种取等候选都只能来自同一个二分及其互补。

**任意整数指数。** 若存在例外二分，选一行和一列分居两侧，平衡保证可选。若没有，任取一行一列。对这两处为零的整数权重 $u,v$，令 $D=\max_i(|u_i|,|v_i|)$。若 $D>0$，同时变号使正最大值为 $D$。每个正层集 $\{\text{顶点上的权重}\ge j\}$，$1\le j\le D$，都非空且避开两处选定顶点，所以无一是例外割。逐边计算穿越的正层数，得到 $E(u,v)\ge D\tau$。于是
$$
 \mathcal H(Z)\ge D(\tau-B_0)\ge D H/(32\sqrt k).
$$
这给出剩下 $2k-2$ 项的乘法独立性。如果没有例外割，固定一处权重为零即可，得到 $2k-1$ 项。§5.1 中两个平衡分量的加强需要指定的素数图条件。

## 7. 与既有方法的关系

* [镜像乘积 §5](erdos677-mirror-sign.md) 用 Jensen 估计控制首阶，再用结式排除抵消。这里在有理数域上用 $r/k$ 约分后的幂差，结合整数剩余类，在多项式大小权重下解除原来总次数与 $r$ 同阶的限制。由 (3) 和 §2 的幂差下界，当 $H/(k\log(2k))^{3/2}\to\infty$ 时，一致有 $-\log|\log Z|=rH+o(H)$。事实上首项乘 $r m^r$ 后大小介于 $\exp(\pm O(kr\log(2k)))$ 之间，替换方向及 Taylor 余项乘相同因子后至多 $\exp(-H+O(r\log(2k)))$。单割只需 $H/(k\log^3 k/\log\log k)\to\infty$。
* (3) 的小量与 (2) 的小分子分母提供不同信息。前者对全表通用，后者在稀疏分割上特别强。二者能产生矛盾的原因是相同的 $Z$ 同时受实数处和整数处约束。若跨块代价很大，(8) 可以完全失效。全表无小割是本方法允许的情形。
* 若采用[外部估计 (J) 的精确接口](erdos677-jacobian-bridge.md)，[上一轮 §6 的 (12)](erdos677-peak-precision.md) 可作用于本页 $F$。例如 $H\ge c(k\log(2k))^{3/2}$，$c>0$ 任意固定，$r=O(\sqrt{k\log k})$，方向分母 $a\ge k/r\gg\log k$，$s\log B=O(H)$，$a\log\|F\|_\infty=O(H)$，且 $r=o(H)$。因此 $\log|F(m,n)|=rH+o(H)$，与 (3) 在 $Z=1$ 时给出的 $(r-1)H+o(H)$ 上界矛盾。单割的高度尺度也同样可以把充分大的常数改成任意固定正常数。这是额外的条件推论，Lean 主链完全没有导入 (J)。现阶段优先继续使用初等证明。
* 本轮用 AlphaXiv 和 Firecrawl 复查题号、区间最小公倍数与相关工作，并复用[已有文献笔记](erdos677-literature.md)中的逐格、分离与周期资料。Kapre 的逐格估计等没有在本证明中作为额外假设。这里没有作原创性判断。

**仍缺的一步。** 在真实碰撞时，(12) 要求每个平衡真块都保留两个线性独立的素数赋值方向。可以针对实际周期先剔除与整表比例相同的赋值，再研究剩余赋值是否足以支撑每个平衡块。仅由这一必要条件还不能证明必有一块失败。尤其当所有跨块代价都大时，要从正反窗口或格子的额外整除产生短关系，或直接迫使赋值方向退化。

## 8. 核验范围

本地自写的有限定理均不使用外部雅可比估计。可沿以下入口检查。

| 模块 | 已核验的内容 |
|---|---|
| [CutMoment](../LeanSmallProblems/Erdos677/CutMoment.lean)、[CutSeries](../LeanSmallProblems/Erdos677/CutSeries.lean) | 幂差非零及实数下界，逐项对数展开、首个非零阶与二项式分离 |
| [CutCost](../LeanSmallProblems/Erdos677/CutCost.lean)、[CutGrid](../LeanSmallProblems/Erdos677/CutGrid.lean) | 真实格子分解、乘积、未约分高度上界与强迫相等的充分条件 |
| [CutPacking](../LeanSmallProblems/Erdos677/CutPacking.lean)、[CutBlocks](../LeanSmallProblems/Erdos677/CutBlocks.lean) | 共同平移、(8)、标号单射与任意有限分块，最初以非消失为假设 |
| [CutResidue](../LeanSmallProblems/Erdos677/CutResidue.lean)、[CutRoots](../LeanSmallProblems/Erdos677/CutRoots.lean) | 素数幂检测、(5)、不同素数的本原单位根计数与整组权重恢复 |
| [CutApply](../LeanSmallProblems/Erdos677/CutApply.lean) | (4) 到所有前缀幂和，接上 (7) 后消去非消失假设，主入口为 component_bound |
| [CutLocal](../LeanSmallProblems/Erdos677/CutLocal.lean) | 小支撑插值、相同总和标号的最少差异位置及局部分块上界 |
| [CutShift](../LeanSmallProblems/Erdos677/CutShift.lean) | 两类位置计数、(6)、模数提升和单割的有限排除条件 |
| [CutDependence](../LeanSmallProblems/Erdos677/CutDependence.lean)、[CutRatio](../LeanSmallProblems/Erdos677/CutRatio.lean) | 赋值与对数的消元，(11) 和单素数条件下的 (12)，主入口为 independent |

运行 `lake build LeanSmallProblems.Erdos677.All` 成功。13 个新增模块共 73 条公开定理逐项执行 `#print axioms`，只依赖 `propext`、`Classical.choice`、`Quot.sound`。Lean MCP 的 `lean_diagnostic_messages` 对各模块及更新后的 `All.lean` 均返回完整成功、诊断为空。MCP 客户端在会话退出清理子进程时另有 Python 事件循环已关闭的提示，发生在结果返回后。原题文件第 64 行的开放定理仍有原占位，未用于这些定理。

素数定理选参、渐近高度界、(2) 的反向估计、(10) 的强高度界、§6 的图论与乘法秩结论、§5.1 的图论应用和 §7 的外部条件推论为纸笔推导。未进行数值枚举。
