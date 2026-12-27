# Erdős 677 的多位置最高层与整块余数

本页按纸笔推导撰写。已由 Lean 核验的部分、原题接口和适用条件另见[模数合并与提升计数](erdos677-mod-join.md)。第 3 节的排除条件见 [RayShortMinus](../LeanSmallProblems/Erdos677/RayShortMinus.lean)。例族构造仍属纸笔。

这里给出纸笔推导，接[互补平方](erdos677-joint-pin.md)第 5、6 节。先处理最高层有很多位置时的消去，再把整块压缩用于低于最高层的尺度。最后给出两族可以在真实区间上产生的系数与方向，并证明保持这些系数和方向时所有尺度都不能碰撞。原猜想仍未解决。

设 $k\ge3,\ m\ge n+k,\ n\ge0$，记 $P_z=\prod_{i=1}^k(z+i)$，$M_z=\operatorname{lcm}_{1\le i\le k}(z+i)$。用最简正整数比 $A:B=(P_n/M_n):(P_m/M_m)$。于是碰撞 $M_m=M_n$ 等价于 $AP_m=BP_n$。写

$$
 x=2m+k+1=pg,\qquad y=2n+k+1=qg,\qquad
 \epsilon=k\bmod 2,\quad \alpha=Ap^\epsilon,\quad\beta=Bq^\epsilon,\quad
 \Delta=\beta-\alpha.
$$

本页的 $x,y$ 表示双倍中心。约定 $p,q,g$ 为正整数。固定奇素数 $\lambda$，假设 $\lambda\nmid pq$。写 $\nu=\nu_\lambda$，$d=\nu(g)$。两个非零有理数 $u,v$ 满足 $u\sim v$ 指 $u/v\in 1+\lambda\mathbb Z_{(\lambda)}$，因此两者的赋值也相等。这比普通模 $\lambda$ 同余保留更多信息。

## 1. 覆盖全部非零平方的最高层

取 $Q=\lambda^e$，$e\ge0$，$b=1+\epsilon$，假设

$$
 (\lambda-3+b)Q<k\le\lambda Q,\qquad d=e.
$$

正偏移 $\tau=k-1,k-3,\ldots,b$ 中，所有被 $Q$ 整除的项恰为 $Qj$，其中 $j$ 属于

$$
 D=\{b,b+2,\ldots,\lambda-3+b\}.
$$

$D$ 和 $-D$ 模 $\lambda$ 不交，合在一起恰代表全部非零剩余类。这里可以有任意多个最高位置。把中心项提出后，令 $z=g/Q$，在 $\mathbb Z_{(\lambda)}[Y]$ 定义

$$
 U(Y)=\prod_{\tau>0}\left(1-\frac{Q^2Y^2}{\tau^2}\right).
$$

每个 $Q/\tau$ 在这个局部环里有意义。碰撞给出精确等式 $\alpha U(pz)=\beta U(qz)$。不是 $Q$ 倍数的偏移贡献模 $\lambda^2$ 为 $1$，故

$$
 U(Y)\equiv\prod_{j\in D}(1-Y^2/j^2)\pmod{\lambda^2},
 \qquad
 U(Y)\equiv1-Y^{\lambda-1}\pmod\lambda .
$$

第二个多项式恒等式由根集、次数和常数项确定。对每个单位 $v$，令 $s_v\in D\cup(-D)$ 唯一满足 $s_v\equiv v\pmod\lambda$。由于 $U(s_v)=0$ 且 $U'(s_v)\equiv1/s_v\pmod\lambda$，

$$
 U(v)\equiv(v-s_v)/s_v\pmod{\lambda^2}.
$$

取 $s=s_{pz}$，$t=s_{qz}$，得到两种不同的结论。

* 若 $\lambda\nmid\Delta$，多项式 $\alpha U(pZ)-\beta U(qZ)$ 在每个非零剩余类上都为零，且在该类的导数模 $\lambda$ 为 $-\Delta/Z\ne0$。因此每一类都恰有一个 $\lambda$ 进单位根。这一分支单靠该素数的完整局部乘积方程无法排除。这里用的是单根 Hensel 引理，亦可逐层写 $Z'=Z+c\lambda^j$，由导数可逆逐次唯一解出 $c\bmod\lambda$。
* 若 $\lambda\mid\Delta$，则 $\alpha,\beta$ 都是单位，因为 $A,B$ 互素。两边的 $U$ 值都已被 $\lambda$ 整除，模 $\lambda^2$ 可将两个权重换成同一个。代入上式并消去单位 $z$，得到

$$
 \boxed{pt\equiv qs\pmod{\lambda^2}.} \tag{1}
$$

给定 $p/q\bmod\lambda$，每个 $t$ 都确定 $s$，而 $(s,t)$ 与 $(-s,-t)$ 给出同一个模 $\lambda^2$ 比值。因此 $\lambda$ 个可能的方向提升中至多允许 $(\lambda-1)/2$ 个。特别地，若 $p\equiv\pm q\bmod\lambda$，必须进一步有 $p\equiv\pm q\bmod\lambda^2$，符号一致。

以上在约掉系数公因数之前取必要条件。没有在模 $\lambda^2$ 下约去可能被 $\lambda$ 整除的 $r=\gcd(\Delta,\alpha(p^2-q^2))$。当 $\lambda\mid r$ 时，(1) 可能弱于完整加权等式约分后的限制。

## 2. 任意长度下的中心余数

令 $L=\lambda^h,\ h\ge1$，现在允许所有 $0\le d<h$。取与 $k$ 同奇偶性的基准长度

$$
 k_0=L-1+\epsilon.
$$

对双倍中心 $X=x,y$，暂要求 $X> L$。置

$$
 a_X=(X-L-\epsilon)/2,\qquad
 r_X=X-2L\big(\lfloor a_X/L\rfloor+1\big).
$$

于是 $r_X=2(a_X\bmod L)-L+\epsilon$。因为 $\nu(X)=d<h$，

$$
 0<|r_X|<L,\qquad \nu(r_X)=d,\qquad r_X\equiv1-\epsilon\pmod2 .
$$

记 $F_j(X)=\prod_{i=1}^j(X+2i-j-1)$。它在真实起点 $a=(X-j-1)/2$ 处等于 $2^j\prod_{i=1}^j(a+i)$。由 [RayStrip.bin_compress](../LeanSmallProblems/Erdos677/RayStrip.lean) 取整块长度 $L$，有

$$
 \binom{a_X+L}{L}\sim\lfloor a_X/L\rfloor+1=\frac{X-r_X}{2L}.
$$

奇长取整块本身，偶长去掉末项 $a_X+L=(X+L)/2$，而 $(X+L)/X\sim1$。两种情形给出

$$
 F_{k_0}(X)\ \sim\ \frac{2^L L!}{2L}\,\frac{X-r_X}{X^{1-\epsilon}}. \tag{2}
$$

设 $\mathcal T$ 为 $k,k_0$ 两组正偏移的对称差，$\sigma=\operatorname{sgn}(k-k_0)$。较短区间的正偏移集包含于较长者，因而有精确修正

$$
 \Psi(X)=\prod_{\tau\in\mathcal T}(X^2-\tau^2)^\sigma,\qquad
 F_k(X)=F_{k_0}(X)\Psi(X).
$$

由碰撞与 (2) 得

$$
 \frac{x-r_x}{y-r_y}\ \sim\
 \frac BA\left(\frac pq\right)^{1-\epsilon}
 \frac{\Psi(y)}{\Psi(x)}.
$$

因此只要 $\alpha\Psi(x)\sim\beta\Psi(y)$，就有 $(x-r_x)/(y-r_y)\sim p/q$。由于 $L\mid y-r_y$，可再多取一位精度，得到

$$
 \boxed{q r_x\equiv p r_y\pmod{\lambda^{h+1}}.} \tag{3}
$$

若 $\nu(y-r_y)>h$，(3) 中指数还可提高到 $1+\nu(y-r_y)$。这里先在有理数中比较单位比值，再恢复公因数，故无需假设压缩后的二项式系数是单位。

### 方向的短表示

取任意非零整数 $a,b'$，满足

$$
 \lambda\nmid ab',\qquad b'p\equiv a q\pmod{\lambda^{h+1-d}},
 \qquad |a|+|b'|\le\lambda.
$$

由于 $\lambda^d\mid r_y$，由 (3) 得 $\lambda^{h+1}\mid b'r_x-a r_y$。而该差绝对值严格小于 $\lambda L$，故必有

$$
 \boxed{b'r_x=a r_y.} \tag{4}
$$

偶长时，若 $a,b'$ 异奇偶，(4) 立即矛盾。奇长时设 $\gcd(a,b')=1$，则 $(r_x,r_y)=(a u,b'u)$，其中 $u$ 为非零偶数且 $\nu(u)=d$，故

$$
 2\lambda^d\max(|a|,|b'|)<L.
$$

特别当 $d=h-1$ 时，若 $\max(|a|,|b'|)\ge\lambda/2$ 就同样矛盾。以上检验只需方向和余数满足条件，无需枚举 $g$。

### 反推余段中必须出现的偏移

仍取 $d<h$。假设 $\lambda\mid\Delta$ 且

$$
 p\equiv(1-\lambda)q\pmod{\lambda^{h+1-d}} .
$$

偶长取任意 $d<h$，奇长再假设 $d=h-1$。这时 $a=1-\lambda,b'=1$ 使上节的取值条件产生矛盾。具体地，碰撞必须有

$$
 \boxed{
 \exists\tau\in\mathcal T,\quad qg\equiv\pm\tau\pmod{\lambda^{d+1}},
 \qquad (2-\epsilon)\lambda^d\le |k-L|-1 .
 } \tag{5}
$$

若两个中心都超过 $L$ 且没有这样的 $\tau$，则所有修正因子中 $\nu(y\pm\tau)\le d$。因 $\lambda^{d+1}\mid x-y$，每个 $(x\pm\tau)/(y\pm\tau)\sim1$，从而 $\Psi(x)\sim\Psi(y)$。同时 $\alpha,\beta$ 是单位且 $\alpha\sim\beta$。由 (4) 及后面的奇偶限制得到矛盾。若某个中心 $X<L$，由于 $X>k$ 且 $X\equiv k+1\bmod 2$，该中心本身就在 $\mathcal T$ 中，仍有要求的同余。$X=L$ 已由 $d<h$ 排除。

最后，命中的 $\tau$ 满足 $\nu(\tau)=d<h$，故 $\tau-L$ 非零且被 $\lambda^d$ 整除。偶长时这个差还是偶数。由 $\mathcal T$ 的端点可见 $|\tau-L|\le |k-L|-1$，即得 (5)。偶长中若取不依赖 $d$ 的条件 $p\equiv(1-\lambda)q\pmod{\lambda^{h+1}}$，令 $c=\lceil\log_\lambda((|k-L|+1)/2)\rceil$，便有 $d<c$ 或 $d\ge h$。对多个素数都可把排除的中间指数区间作用于同一个尺度。

## 3. 两族整方向排除与真实系数

以下两族都取 $h\ge2$，$\lambda\ge5$。这里的“方向”同时固定 $k,A,B,p,q$。构造的起点用于证明这些参数可以同时出现，碰撞不可能性适用于该方向下所有合法起点。没有主张它们通过所有先前的全局实数估计。以下两个真实起点构造都用到一个事实。对偶数 $k$，$L_*$ 是 $1,3,\ldots,k-1$ 的最小公倍数，因而包含不超过 $k$ 的一切奇素数幂。

### 多个最高位置与全部较低尺度

取 $k=L-1$，假设 $\lambda\mid B-A$、$\lambda^2\nmid J$，其中 $J=\Delta/r$。若存在异奇偶非零整数 $a,b'$ 满足

$$
 \lambda\nmid ab',\qquad b'p\equiv a q\pmod{\lambda^{h+1}},
 \qquad |a|+|b'|\le\lambda,
$$

则所有尺度都排除。确实，$d<h$ 时 $X\ge L$，又不能等于 $L$，且 $\Psi=1$，故由 (4) 矛盾。$d\ge h$ 时，正偏移最小公倍数 $L_*$ 的 $\lambda$ 指数为 $h-1$，$w=g/\gcd(g,L_*)$ 被 $\lambda$ 整除。由[约化矩条件](erdos677-scale-primes.md)的 $w^2\mid J$ 又矛盾。这里最高偏移有 $(\lambda-1)/2$ 个，不能直接套用单位置条件。

**真实起点。** 固定任意 $h\ge2$，对所有充分大的奇素数 $\lambda$，可在 $(k/2,k)$ 取两个素数 $A<B$，使 $A\equiv B\bmod\lambda$ 但 $A\not\equiv B\bmod\lambda^2$。因为若每个模 $\lambda$ 的类中的素数都在同一个模 $\lambda^2$ 的类里，总数至多 $\lambda(1+k/\lambda^2)$。经典素数定理给出的实际数目渐近于 $k/(2\log k)$，固定 $h$ 时后者与前一上界之比趋于无穷。

令 $P$ 为不超过 $k$ 的最大二幂，取

$$
 g=L_*/(AB),\qquad p=q+2P,\qquad q\equiv2P\pmod{\lambda^{h+1}}.
$$

于是 $p\equiv 2q\bmod\lambda^{h+1}$，可取 $a=2,b'=1$。$r\mid B-A$，故 $\lambda^2\nmid J$。令 $q$ 为奇数，则 $p,q$ 互素，$g$ 为奇数，双倍中心反解得到整数起点。间距为 $m-n=Pg$，可令 $q$ 足够大以保证 $n\ge0$。由于 $\lambda^{h-1}\mid g$ 且 $P>k/2$，间距已经大于 $k$。

核对真实系数需让 $A$ 在 $n$ 段多命中一次，$B$ 在 $m$ 段多命中一次。对任一 $\rho\in\{A,B\}$，有 $\rho<k<2\rho$，且 $\rho\nmid g$。起点模 $\rho$ 的额外命中集非空非满，$m-n=Pg$ 是非零平移。该平移在素数阶循环群上传递，所以不保持此集合。由平移前后等势，两个相反方向的命中差均可选到。因 $2n=qg-k-1$，可用 $q\bmod\rho$ 分别指定。其他所有不超过 $k$ 的奇素数幂都整除 $g$，二幂都整除 $P$，故相应命中数一致。每个素数处的损耗指数是各层命中数 $c$ 的 $\max(c-1,0)$ 之和。超过 $k$ 的层最多命中一次，贡献为零，见 [Period](../LeanSmallProblems/Erdos677/Period.lean)。因此实际系数确为指定的 $A:B$。中国剩余定理同时实现 $q$ 的上述限制，且 $q$ 可任意大。

### 低尺度压缩和最高层平方检验互补

取 $k=L+1$，$A=1,B=4$，$p\equiv 2q\bmod\lambda^{h+1}$。当 $d<h$ 时，基准长度 $L-1$ 到 $L+1$ 只增加一对偏移，$\Psi(X)=X^2-L^2$。于是

$$
 \Psi(x)/\Psi(y)\sim(p/q)^2\sim4.
$$

所以仍有 $\alpha\Psi(x)\sim\beta\Psi(y)$，由 (4) 取 $a=2,b'=1$ 即矛盾。当 $d\ge h$ 时，[单位置定理](../LeanSmallProblems/Erdos677/RaySquare.lean)适用。因 $r\mid 3$，$\gamma=(4q^2-p^2)/r$ 被 $\lambda$ 整除，违背其单位条件。两段合在一起排除所有尺度。

**真实起点。** 固定 $h\ge2$，对任意充分大的二幂 $P$，取奇素数 $\lambda$ 满足 $P<\lambda^h+1<5P/4$。经典素数定理保证存在，因为对应区间的上、下端点比趋于 $(5/4)^{1/h}>1$。令

$$
 g=L_*,\qquad p=q+P/2,\qquad q\equiv P/2\pmod{\lambda^{h+1}},
 \qquad pg\equiv k-1\pmod{2P}.
$$

最后一个同余可唯一指定 $q\bmod 2P$，因 $g$ 奇而 $k-1$ 奇，$q$ 也为奇数。于是 $p,q$ 互素。中国剩余定理给出任意大的 $q$。取 $q$ 足够大使两起点合法，且 $m-n=Pg/4>k$，其中 $g\ge L$。又 $m\equiv-1\bmod P$，$n\equiv-1-Pg/4\bmod P$。长度 $k$ 在 $P/2$ 和 $P$ 两层的余段长度都是 $k-P\in(0,P/4)$。$m$ 段余段首项就命中，$n$ 段余段首项到下一倍数的距离至少为 $P/4$，所以这两层各差一次。更低的二幂都整除间距，所有不超过 $k$ 的奇素数幂都整除 $g$。因而真实系数恰为 $1:4$。

## 4. 与已有结论的关系及仍缺什么

[偏移分层](erdos677-scale-primes.md)式 (3) 保留指定指数上的多项式同余。第 1 节在最高层遍历非零平方时直接计算该层的模 $\lambda$ 导数，并在退化分支消去尺度。[周期命中](erdos677-hit-profile.md)处理素数幂层的计数差。第 2 节利用整块压缩得到的相对单位信息，把中心模 $L$ 的余数送进模 $\lambda L$ 的同余，特别可在 $\lambda\nmid AB$ 且命中差为零时使用。第 3 节第二族需要同[单位置单位平方](erdos677-joint-pin.md)联用，单靠任一段均没有这里的全尺度结论。

上述推导使用经典素数定理 $\lim_{X\to\infty}\pi(X)\log X/X=1$ 和单根 Hensel 引理，具体用途和量词已分别写在相应证明中。没有运行数值枚举。方向不具备短同余表示、修正因子不是所需的单位比、最高层不覆盖全部非零平方时，仍需其他条件。一个后续问题是把 (5) 强迫命中的那对偏移单独保留，利用余下因子的单位比反求它的下一位，再将这个限制送回[共同的互补因子](erdos677-joint-pin.md)。
