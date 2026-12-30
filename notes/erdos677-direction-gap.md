# Erdős 677　任意大方向的距离下界与唯一可能例外

本页给出通用初等估计及若干直接推论。长度增长时的更强结论见[联合判断](erdos677-direction-closure.md)。见[任意精度与闭合性总览](erdos677-power-window.md)。

以下均为纸笔。沿用 $0\le x<y$、$M=M_x=M_y$、$Q=M/L_k$ 和 $S_{u,v}=\gcd(Q,uR_x-vR_y)$。本文只讨论有可能给出大小矛盾的**非零差**。取本原整数方向 $(u,v)$，即 $\gcd(|u|,|v|)=1$，令
$$
D=uy-vx,\qquad h=\max(|u|,|v|),\qquad T=\max(h,|D|),
$$
$$
L_{ij}=D+uj-vi,\qquad
W=\operatorname{lcm}_{1\le i,j\le k}|L_{ij}|.
$$
设 $L_{ij}$ 全部非零。若有零差，保留该项的最小公倍数就是零，相应整除没有给出大小矛盾。必要条件的实际右端为 $\operatorname{lcm}(L_k,W)$，下界只用 $W$ 即可。目标是判断通过 $MS_{u,v}$ 超过这个右端来排除假想碰撞的可行性。这里事实上 $L_k\mid M\mid W$，可直接用[最高格证法](erdos677-direction-crt.md)。若方向再乘非零整数 $a$，$W$ 放大 $|a|$ 倍，$S$ 至多放大 $|a|$ 倍。因此下文已经有 $W>MS$ 的方向，其非本原倍数也不能这样排除。

## 整数线性阵列本身的下界

对任意 $k\ge2$、任意本原方向 $h\ge k$、任意整数 $D$，只要无零项，有绝对常数 $C$ 使
$$
\boxed{\quad \log W\ge \frac{k^2-1}{10}\log T-C k^2\log(2k).\quad}
$$
这里不需要乘积曲线，也没有在误差中隐藏依赖 $k$ 或斜率的常数。

**先看实处。** 如果 $|D|>4kh$，则每项的绝对值至少为 $T/2$。否则选步长为 $h$ 的轴，沿其平行的每行中绝对值小于 $T/(8k)\le h/2$ 的项至多一个。其余项至少为 $T/(8k)$，所有项绝对值至少为一，故
$$
\sum_{ij}\log|L_{ij}|\ge k(k-1)\log T-O(k^2\log(2k)).
$$

**再看每个素数幂的重复。** 对 $q=p^t$，$t\ge1$，令 $m_q$ 为 $q\mid L_{ij}$ 的格数。则
$$
\sum_{ij}\log|L_{ij}|-5\log W
\le\sum_{q=p^t}(m_q-5)_+\log p .
$$
分两种情况控制右侧。

1. 命中格不共线。任三个命中格构成的三角形，其二倍有向面积被 $q$ 整除。事实上两个差向量都与 $(-v,u)$ 模 $q$ 正交，至少一个系数是单位。将这些点的凸包作三角剖分，包含全部命中点为顶点，内部或边上的点可以逐个插入。至少有 $m_q-2$ 个非退化三角形，故 $(m_q-2)q\le2(k-1)^2$。这批的贡献至多
$$
2(k-1)^2\sum_{p^t\le 2(k-1)^2}\frac{\log p}{p^t}
=O(k^2\log(2k)).
$$
上界只需 $\log(n!)=\sum_{p^t\le n}\lfloor n/p^t\rfloor\log p$ 及 $\lfloor n/q\rfloor\ge n/(2q)$。

2. 命中格共线且 $m_q>5$。其本原线方向记作 $(a,b)$，忽略整体符号，令 $s=\max(|a|,|b|)\le k-1$，$\Delta=ub-va$。由于 $h\ge k$ 且两方向本原，$\Delta\ne0$。同一直线上的命中点之间，沿 $(a,b)$ 的整步数都被
$$
w=p^{\max(0,t-v_p(\Delta))}
$$
整除。故 $m_q\le 1+(k-1)/(sw)$。对给定 $s$ 至多有 $4s$ 个无向本原方向。对每个固定方向，$w=1$ 的层贡献至多 $((k-1)/s-4)_+\log|\Delta|$，而 $|\Delta|\le 2kT$。用
$$
\sum_{s\ge1}4s\left(\frac{K}{s}-4\right)_+
\le\int_0^\infty 4(K-4t)_+\,dt=K^2/2
$$
取 $K=k-1$，得到这一批总计至多 $(k-1)^2\log(2kT)/2$。若 $w=p^b>1$，对每个方向和每个 $p,b$ 至多对应一个层数 $t=v_p(\Delta)+b$。在同一求和式取 $K=(k-1)/p^b$，得这一批合计至多
$$
\frac{(k-1)^2}{2}\sum_{p^b,\ b\ge1}\frac{\log p}{p^{2b}}=O(k^2).
$$
收敛性由 $\sum_{n\ge2}(\log n)/n^2<\infty$ 即得。这样避免了对每个方向重复支付 $\log L_k$。

相加并整理，$5\log W$ 的 $\log T$ 系数至少为 $k(k-1)-(k-1)^2/2=(k^2-1)/2$，即得所述下界。数字 5 是用于平衡两类损失的固定选择，不主张最优。

## 固定长度时，方向可随输入任意改变

取固定 $k\ge41$，在乘积曲线 $A P_k(y)=B P_k(x)$ 的假想碰撞上，$0<A<B$、$\gcd(A,B)=1$、$AB\mid L_k/k$。令 $\alpha=(B/A)^{1/k}$。这是无理代数数。否则 $B$ 是严格大于一的 $k$ 次幂，某个 $p^k$ 整除 $L_k$，矛盾。因 $x+1\le P_k(x)^{1/k}\le x+k$，有 $y=\alpha x+O_k(1)$、$x\asymp_k y$。

Roth 定理（K. F. Roth, *Rational approximations to algebraic numbers*, Mathematika 2, 1955）给任意 $\epsilon>0$ 和 $u\ne0$ 时 $|u\alpha-v|\gg_{k,\epsilon} h^{-1-\epsilon}$。固定 $k$ 只有有限个比例，所以可以统一常数。因
$$
x|u\alpha-v|\le |D|+O_k(h)\ll_k T,
$$
有 $T\gg_{k,\epsilon} (y+1)^{1/(2+\epsilon)}$。故在所有 $h\ge k$ 的本原方向上同时有
$$
\log W\ge\left(\frac{k^2-1}{20}-o(1)\right)\log(y+1).
$$
因 $k\ge41$ 时 $(k^2-1)/20>2k$，而 $MS_{u,v}\le M^2\le (y+k)^{2k}$，故高处 $W>MS_{u,v}$。本节的截止非有效，且没有跨 $k$ 的统一门槛。若不调用 Roth，也可直接用上一节给定的实际 $T$ 判断。

对 $h<k$、$uv\ne0$，只有有限个本原方向。不同偏移 $uj-vi$ 有 $N\ge2k-1$ 个，各项为 $\asymp_k y$ 且任两不同项的公因数有固定上界，故 $W\asymp_k y^N$。这里可直接用下两节的初等界。$2\le h<k$ 时 $N\ge3k-2>2k$。$h=1$ 时，切线格计数与非切线格整除给 $MS_{u,v}\ll_k y^{5k/3+2}$，而 $2k-1>5k/3+2$ 对 $k\ge10$ 成立。若一分量为零，则 $S=1$ 且 $W=M$，也没有矛盾。

## 长度增长时的统一版本

令 $k\to\infty$，$H=\log(y+1)$，并固定 $\delta>0$。设 $H/(k\log k)\to\infty$，仍用真实同值给出的 $A,B$。标准界 $L_k\le 4^k$ 给出 $1<\alpha\le 4$，从而 $y=\alpha x+O(k)$、$x\asymp y$，常数绝对。这里 $L_k$ 的界也可由 $L_{2n}\mid L_n\binom{2n}{n}$ 及 $L_{2n+1}\mid L_{n+1}\binom{2n+1}{n}$ 归纳，后一个二项式不超过 $2^{2n}$。这两个整除式均由逐素数幂计数即得。

**大方向。** 所有 $h\ge k$、$k\log T/H\ge20+\delta$ 的本原方向同时满足 $W>MS_{u,v}$。事实上
$$
\log W\ge\left(2+\delta/10-o(1)\right)kH,\qquad
\log(MS_{u,v})\le 2k\log(y+k)=(2+o(1))kH.
$$
其余仍满足 $h\ge k$ 且须检查的方向至多一个，忽略整体符号。因为两个满足 $T,T'<\exp((20+\delta)H/k)$ 的方向有
$$
x|uv'-u'v|=|u'D-uD'|\le2\exp(2(20+\delta)H/k)<x .
$$
整数行列式只能为零，再用本原性即可。这个证明允许方向依赖整张表和所有整数输入。

**小方向。** 若 $h<k$、$uv\ne0$，由 $\alpha$ 无理以及有理数 $B/A$ 不是有理 $k$ 次幂，
$$
\frac1A\le |(u\alpha)^k-v^k|
\le k(4k)^{k-1}|u\alpha-v|.
$$
故 $\log|u\alpha-v|\ge-O(k\log k)$。用 $D=x(u\alpha-v)+O(k^2)$ 得对 $|c|\le 2k^2$ 一致有 $\log|D+c|\ge H-O(k\log k)$。不同偏移 $uj-vi$ 的个数恰为
$$
N=k^2-(k-|u|)(k-|v|).
$$
同值格构成沿本原步 $(u,v)$ 的链，每条链点数减边数为一。步的总条数即上式的第二项。若 $2\le h<k$ 则 $N\ge3k-2$。取任意 $3k-2$ 个不同偏移，相应项两两最大公因数至多 $4k^2$。用最小公倍数至少为乘积除以所有两两最大公因数的乘积，得到
$$
\log W\ge (3k-2)H-O(k^2\log k)> 2k\log(y+k)\ge\log(MS_{u,v}).
$$
若 $h=1$ 则 $N=2k-1$，同法给 $\log W\ge(2k-1)H-O(k^2\log k)$。还需压低 $S_{u,v}$，下面只对此处使用更高的高度假设。

## 两条单位方向的统一切线界

设 $(u,v)=(1,\pm1)$。令
$$
d_i=P'_k(-i)=(-1)^{i-1}(k-1)!/\binom{k-1}{i-1},\qquad
q_{ij}=\frac{\gcd(x+i,y+j)}{\gcd(x+i,y+j,L_k)} .
$$
各 $q_{ij}$ 两两互素且乘积为 $Q$。事实上每个 $p\mid Q$ 的最高幂在两段各有唯一命中，该格贡献 $p^{v_p Q}$，其余格贡献一。写 $f_x=P_k(x)/M$、$f_y=P_k(y)/M$、$C_0=B f_x=A f_y$。由于 $P'_k(x)\equiv d_i$、$P'_k(y)\equiv d_j\bmod q_{ij}$，可得
$$
S_{u,v}\mid\gcd(Q,C_0(uR_x-vR_y))
=\prod_{ij}\gcd(q_{ij},uB d_i-vA d_j).
$$
截断模数下不需要约去 $C_0$。

**非切线格。** 由阶乘的逐层赋值公式，每层对二项式赋值至多加一，故 $\binom{k-1}{i-1}\mid L_k$。在 $uB d_i\ne vA d_j$ 的格上，
$$
L_k(uB d_i-vA d_j)=(k-1)!\,E_{ij},\qquad
E_{ij}\in\mathbb Z,\qquad 0<|E_{ij}|\le 2\cdot16^k.
$$
因为 $q_{ij}$ 两两互素，所有这些格的最大公因数的乘积整除 $(k-1)!\prod|E_{ij}|$。公共阶乘全表只需计一次。因此非切线格总对数至多
$$
\log((k-1)!)+k^2(k\log 16+\log2).
$$

**切线格。** 在折叠后的 $n=\lceil k/2\rceil$ 个递增的绝对层级 $c_a=\binom{k-1}{a}$，$0\le a<n$ 中，考虑 $c_b/c_a=B/A>1$ 的配对数 $t$，先只取能给出切线格的配对。按 $a$ 递增排序，$b$ 也严格递增。因此每一对的跨度 $b-a\le n-t$。另一方面相邻比 $c_{a+1}/c_a$ 严格递减，所以相同跨度不能有两个配对，故 $t\le n/2$。偶 $k$ 下每一层的两个原位置恰好异号，每对至多贡献两个切线格，切线格数 $m\le 2\lfloor k/4\rfloor$。奇 $k$ 下每层原位置符号相同，正方向所有跨度为偶数，负方向所有跨度为奇数。有配对时最大跨度至少 $2t-1$，故 $t\le (n+1)/3$，从而
$$
m\le 4\lfloor(n+1)/3\rfloor\le 2k/3+2 .
$$
每个切线格至多贡献 $q_{ij}\le y+k$。两种奇偶性合并给出
$$
\log(MS_{u,v})\le(5k/3+2)\log(y+k)+k^3\log16+O(k^2).
$$
因此在 $H/k^2\to\infty$ 时这两条方向也有 $W>MS_{u,v}$。更准确地说，$\liminf H/k^2>3\log16$ 即可，限偶数 $k$ 可换为 $2\log16$。

**合并结论。** 在 $\liminf H/k^2>3\log16$ 时，除坐标轴和有零差的退化情形，所有本原方向里至多一个无向方向还可能在大小比较上贴近 $MS_{u,v}$，且它必须满足 $k\le h\le T<\exp((20+\delta)H/k)$。该断言仅限制借助单方向右端大小寻求矛盾的能力，未排除余下方向，也未排除跨方向联合整除的其他用法。


## 何时可以排除最后一个极近方向

下面只讨论 $k\to\infty$、$H/(k\log k)\to\infty$、$h\ge k$。记 $d_\alpha=[\mathbb Q(\alpha):\mathbb Q]$，以免与间距混淆。

**低次数，无需 Roth。** 设 $\alpha$ 的整系数本原极小多项式首项系数为 $a>0$。由 Gauss 引理，$a\mid A$，且所有共轭根绝对值均为 $\alpha\le4$。将该多项式齐次化后在 $(v,u)$ 处代入，得非零整数。因此
$$
1\le a\prod_{\sigma}|u\sigma(\alpha)-v|\le A(5T)^{d_\alpha-1}|u\alpha-v|.
$$
另一方面 $x|u\alpha-v|\le |D|+O(kh)\ll kT$，从而
$$
d_\alpha\log T\ge H-O(k).
$$
若 $\limsup d_\alpha/k<1/20$，可选固定 $\delta>0$ 使 $k\log T/H\ge20+\delta$ 最终成立。这不排除假想碰撞，只排除出现极近大方向的可能。

**比例高度较小，使用外部定理。** 若 $\log B=o(k/\log k)$，即使 $d_\alpha=k$ 也能排除最后一个极近大方向。采用 Matveev 的乘性线性形式下界在两个正有理数上的标准特例（E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in logarithms of algebraic numbers II*, Izv. Math. 64, 2000）。当 $u,v$ 正且互素，$v/u\ne 1$ 时，
$$
\log\left|\frac AB(v/u)^k-1\right|
\ge -C_1\log(2h)\log(2B)\log(2k)
$$
其中 $C_1$ 为绝对常数。两底数取 $v/u,A/B$，指数取 $k,1$，数域为有理数，表达式非零由 $\alpha$ 无理保证。即便使用要求两底数乘性独立的版本，相关情形也可直接处理。此时存在正有理数 $r>1$ 及非零整数 $m,n$ 使 $v/u=r^m$、$B/A=r^n$，这是由素数赋值向量共线得到的。既然 $km\ne n$，则 $|r^{km-n}-1|\ge1-1/r\ge1/B$，足够使用。

反设 $T<\exp((20+\delta)H/k)$。因 $x,y\asymp e^H$ 且 $|D|\le T$，两分量同号，可同取正，本原性和 $h\ge k$ 排除相等。由 $|v/u-\alpha|\ll kT/x$，中值定理或二项展开给
$$
\log\left|\frac AB(v/u)^k-1\right|
\le -H+O(\log T+\log k)=-(1-o(1))H .
$$
这里 $k^2 T/x=o(1)$，因此幂展开不会带来指数损失。而 Matveev 下界为 $-o(H)$，矛盾。未证明任意 $\log B\asymp k$ 的满次数输入均能满足相同结论。上述各节均为关于方向大小论证本身的边界，未给出原题的无条件终止。


**补充，去掉一个对数损失。** 这里还可以采用专门的两对数估计，适用范围扩到 $\log B=o(k)$。对乘性独立的 $v/u,B/A$ 用 M. Laurent, [Linear forms in two logarithms and interpolation determinants II](https://doi.org/10.4064/aa133-4-3), Acta Arith. 133 (2008), Corollary 2 的有理数情形。极近条件还给 $v/u>1$，因为 $\alpha-1\ge 1/(Ak4^{k-1})$ 而 $|v/u-\alpha|\ll kT/x$。记 $X_1=\log(2h)$、$X_2=\log(2B)$，它们满足该界的对数高度下限。取 $b'=k/X_2+1/X_1$，则
$$
\log|k\log(v/u)-\log(B/A)|
\ge -C_2 X_1 X_2 (1+\log(1+b'))^2 .
$$
在极近假设下 $X_1=O(H/k)$，若 $X_2/k\to0$，乘积右端的绝对值为
$$
O\left(H\,\frac{X_2}{k}\left(1+\log(1+k/X_2)\right)^2\right)=o(H).
$$
原来的上界对对数差同样为 $-(1-o(1))H$，由 $|\log(1+z)|\le 2|z|$ 在 $|z|\le1/2$ 时成立。乘性相关情形沿用前段。这个增强仍然依赖外部两对数定理。
