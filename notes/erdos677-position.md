# Erdős 677 的窗口最高幂、切线例外与光滑度的局限

设 $k\ge2,\ m\ge n+k,\ n\ge0$，令 $M_a=\operatorname{lcm}(a+1,\ldots,a+k)$，$H=\log m,\ h=H/k,\ L=\operatorname{lcm}(1,\ldots,k)$。以下为纸笔推导。前两节只要求 $M_m\mid M_n$，因此也适用于原题的反例。

## 1. 把平方和转移到整族窗口，保留完整素数幂

记 $x_i=m+i,\ y_j=n+j,\ U_{ij}=\gcd(x_i,y_j)/\gcd(x_i,y_j,L)$。对于任意整数 $a,b,c$，取 $D=|am+bn+c|>0$，令 $S$ 为直线 $ai+bj=c$ 上任意格集。对任意 $r\ge0$ 写
$$
 C_r(D)=\sum_{p\mid D}\min(r,\nu_p(D)\log p).
$$
对每格 $U_{ij}\mid D$，且各格两两互素，所以
$$
 C_r(D)\ge\sum_{z\in S}C_r(U_z)\ge\sum_{z\in S}\min(r,\log U_z).
$$
因此对任意多条线、任意非负权重 $w_\alpha$ 和阈值 $0\le r_\alpha\le h$，只要权重有限支撑，由[平方和定理](erdos677-energy.md)和 Cauchy–Schwarz 有
$$
 \boxed{\displaystyle
 \left(\sum_\alpha w_\alpha (r_\alpha |S_\alpha|-C_{r_\alpha}(D_\alpha))_+\right)^2
 \ll k^2 H\sum_{\alpha,\beta}w_\alpha w_\beta |S_\alpha\cap S_\beta|.} \tag{1}
$$
确实，每项正部至多 $\sum_{z\in S_\alpha}(h-\log U_z)_+$。对于单向整除，某格的负偏差可以同时在若干方向表现为该直线缺少足够多、足够分散的素数幂。

特别地，置 $d=m-n,\ X=m+n+k+1$。取 $\sigma=1$ 时用 $D_t=d+t,\ i-j=t$，取 $\sigma=-1$ 时用 $D_t=X+t,\ i+j=k+1+t$，两种情形均取 $|t|<k$，$\ell_t=k-|t|$。同一方向各线两两不交，取权为各正部除以 $\ell_t$，得
$$
 \sum_{|t|<k}\frac{(\ell_t h-C_h(D_t))_+^2}{\ell_t}\ll k^2H.         \tag{2}
$$
若前后两个方向同时使用，可在 (1) 保留交集项。与[对角线商](erdos677-diagonal.md)相比，(2) 可只读整段 $d+t$ 或只读整段 $X+t$，不需要预知两边哪些素数幂共享。$\log D_t-C_h(D_t)$ 正是所有完整最高幂的对数超过 $h$ 的部分之和。又 $D_t\le4m$，故
$$
 \sum_{p\mid D_t}(\nu_p(D_t)\log p-h)_+
 \le |t|h+\log4+O(k\sqrt{\ell_t H}).                                \tag{3}
$$
例如当 $H/k^3\to\infty$ 时，每一条线都需要至少 $\ell_t-o(k)$ 个不同素数，因为 $C_h(D_t)\le h\omega(D_t)$。这个结论在 $|t|$ 较大时可能较弱。

## 2. 共享幂和未共享幂不能随意加到同一素数上

式 (3) 对 $|t|=1$ 的单个最高幂给出约 $2h$ 的对数上界。下文利用乘积方程把一般情形的主项降为 $h$。

将反向共用变量写为 $y=n$（$\sigma=1$）或 $y=-n-k-1$（$\sigma=-1$）。两种情形均有 $D_t=m-y+t$。将列重排为 $j$ 或 $k+1-j$ 后，直线为 $i-j=t$。令 $P(x)=\prod_{i=1}^k(x+i)$，由[小系数乘积比](erdos677-packets.md)有
$$
 AP(m)=B'P(y),\qquad B'=\sigma^k B,\quad 1\le A<B\le L.
$$
对线上的格置
$$
 T_i=\prod_{l\ne i}(l-i),\quad
 a_0:b_0=A T_i:B'T_j
$$
为同时约去正公因数得到的带符号互素整数对，$a_0,b_0$ 的绝对值至多 $L2^k$，由 $T_i=(-1)^{i-1}(k-1)!/\binom{k-1}{i-1}$ 即得。称 $a_0=b_0$ 时为切线格，因为在此处两个局部线性项相同。若 $t=0$ 则没有此格。若 $t\ne0$，沿直线
$$
 \frac{|T_{i+1}/T_{j+1}|}{|T_i/T_j|}=\frac{i(k-j)}{j(k-i)}
$$
严格位于 1 的一侧，故至多有一个切线格。必要符号条件为 $(-1)^t=\sigma^k$。特别是 $d\pm1$ 和偶长的 $X\pm1$ 无切线格。

记 $W_t=\prod_{i-j=t}U_{ij}$（沿用重排后的列标）以及 $R_t=D_t/W_t$。对任意素数 $p\mid D_t$，有如下二择一。

* 若 $p$ 不在 $W_t$ 中，或 $p$ 在 $W_t$ 中所占的对数至多 $Ck$，则 $\nu_p(D_t)\log p\le\log R_t+Ck$。
* 否则 $p$ 在 $W_t$ 中只占一格 $z$，令 $r_z=2$ 对应切线格，其他格取 $r_z=1$。有
$$
 \nu_p(D_t)\log p\le r_z\log U_z+O(k).                              \tag{4}
$$

这里 $C$ 可取充分大的绝对常数。证明如下。令 $u=(m+i)/L,\ v=(y+j)/L,\ e=\nu_p(U_z)>0$。两坐标最小赋值为 $e$ 且 $D_t=L(u-v)$。定义
$$
 \psi_i(Z)=Z\prod_{l\ne i}(1+LZ/(l-i))\in\mathbb Z[Z].
$$
则 $a_0\psi_i(u)=b_0\psi_j(v)$。若 $\nu_p(u-v)=e$，已经得到 (4)。若大于 $e$，则 $u,v$ 赋值同为 $e$，故 $a_0,b_0$ 都是 $p$ 进单位。由于 $\psi_j(v)-\psi_j(u)$ 是 $v-u$ 乘以单位，
$$
 \nu_p(u-v)=\nu_p(a_0\psi_i(u)-b_0\psi_j(u)).
$$
右端多项式的首个非零系数为
$$
 c_z=\begin{cases}
 a_0-b_0 & a_0\ne b_0,\\
 a_0 L\left(\sum_{l\ne i}1/(l-i)-\sum_{l\ne j}1/(l-j)\right) & a_0=b_0 .
 \end{cases}
$$
第二种情形 $i\ne j$，括号内两项随下标严格递减，差不为零。两种情形均有 $\log |c_z|=O(k)$。所以 $e\log p>Ck$ 时，首项的赋值严格小于所有后续项，$\nu_p(u-v)=r_z e+\nu_p(c_z)$。乘回 $L$ 只增加 $O(k)$，证明 (4)。

由平方和估计，$\log U_z\le h+O(k\sqrt H)$，$\log R_t\le |t|h+\log4+O(k\sqrt{\ell_t H})$。用 $\kappa_t=2$ 表示线上有切线格，否则 $\kappa_t=1$，由上述二择一得到
$$
 \boxed{\displaystyle
 \max_{p\mid D_t}\nu_p(D_t)\log p
 \le \max(|t|,\kappa_t)\frac Hk + O(k\sqrt{\ell_t H}).}             \tag{5}
$$
若 $D_t=1$，约定最大值为零。于是沿 $H/k^5\to\infty$ 的序列，$d-1,d,d+1,X$ 的全部最高素数幂均至多为 $m^{(1+o(1))/k}$。对 $X\pm1$ 也成立，唯一保留的例外是奇长、确有切线格时出自该格的素数，此时指数上界为 $(2+o(1))/k$。

**切线的精确代价。** 对切线格 $z$，即使在小素数上也可保留一侧界。因 $a_0=b_0$，上述 $\psi_i(u)-\psi_j(u)$ 无一次项，且 $\psi_j$ 在 $p\mathbb Z_p$ 上保持差的赋值，故 $\nu_p(u-v)\ge2e$ 对每个 $p\mid U_z$ 成立。于是
$$
 U_z\mid R_t .
$$
若 $|t|=1$，有 $\log(R_t/U_z)\ll k\sqrt{kH}$。这时不来自切线格的完整最高幂仍然满足主项为 $h$ 的上界。

**切线份额扣除后的统一约分。** 令 $R_t^*=D_t/\prod_{z\in I_t}U_z^{r_z}$，其中 $I_t$ 表示线上的格集。由上段知这是正整数。对每一格，不论是否为切线格，都有
$$
 \gcd(R_t^*,U_z)\mid L|c_z| .                                       \tag{6}
$$
确实，若 $\nu_p(u-v)=e$，则该格不能是切线格，$\nu_p(R_t^*)=\nu_p(L)$。否则如上将 $u$ 代入首项，若 $\nu_p(c_z)<e$ 则 $\nu_p(R_t^*)=\nu_p(L)+\nu_p(c_z)$。若 $\nu_p(c_z)\ge e$，直接用 $\nu_p(U_z)=e$。这给出了对所有素数同时有效的 (6)，没有排除小素数。于是
$$
 \gcd(R_t^*,W_t)\mid L\prod_{z\in I_t}|c_z|,
$$
其中 $L$ 只计一次，因为各格的 $U_z$ 互素。与[有符号窗口](erdos677-mirror-sign.md)的约分相结合，可将切线格精确地再计一份，不必将这份完全吸收进误差。

## 3. 同时限制所有固定窗口的最高幂仍然不够

这一方向有一个明确的边界。固定 $k$，给定任意有限组非恒零的整仿射式 $F_s(m,n)$、任意正整数模数 $M$、任意两个起点剩余类以及任意 $\epsilon>0$。还可指定一个非空开区间 $I\subset(1,\infty)$。则存在任意大的实际起点 $m\ge n+k,\ m/n\in I$，同时满足

1. 两起点分别落在指定的模 $M$ 剩余类内。
2. 所有 $F_s(m,n)$ 都非零，每个完整最高素数幂都不超过 $m^\epsilon$。
3. $M_m\nmid M_n$。

这里的第二条可以同时涵盖全部行列项、$d+t,X+t$ 以及任意固定的有限个额外方向。构造使用 [Balog 与 Wooley，On strings of consecutive integers with no large prime factors，定理 2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf) 中线性式同时光滑的思路。该定理陈述控制素因子。为明确完整最高幂及指定同余的作用，下面给出自足的固定参数证明。

先取 $m_0,n_0$ 为所给剩余类的非负代表。再取正整数 $u>v$ 满足 $u/v\in I$，避开每个非常数式的零方向及全部 $(m_0+i)/(n_0+j)$（$1\le i,j\le k$），再避开有限集 $\{(B/A)^{1/k}:1\le A<B\le L\}$。这些条件只排除有限个实数，而开区间内有无限多个有理数。代入
$$
 m=m_0+MuZ,\qquad n=n_0+MvZ,
$$
平移 $Z$ 的原点（这不改变 $v(m_0+i)-u(n_0+j)$），使每个非常数式在整体变号后形如 $a_s Z+b_s$，其中 $a_s,b_s$ 为正整数。第三条对充分大的 $Z$ 成立，因为 $P(m)/P(n)\to (u/v)^k$，而单向整除会强制这个比位于前述有限个 $B/A$ 中。

为每个非常数式选一个奇正整数 $r_s$，各 $r_s$ 两两互素，满足 $\phi(r_s)/r_s<\epsilon/2$。这由去掉有限多个素数后余下的素数倒数和仍发散得到。取 $r=\prod_s r_s$。可选正整数 $C$ 使
$$
 a_s C/b_s=w_s^{r_s},\qquad w_s\in\mathbb N .
$$
只需对每个整除 $\prod_s a_s b_s$ 的素数 $p$，以中国剩余定理指定
$\nu_p(C)\equiv\nu_p(b_s)-\nu_p(a_s)\pmod{r_s}$，取充分大的非负代表。令 $Z=C T^r$，则
$$
 a_s Z+b_s=b_s\prod_{e\mid r_s}\Phi_{2e}\big(w_s T^{r/r_s}\big).
$$
每个因子作为 $T$ 的多项式，次数为 $\phi(e)r/r_s\le\phi(r_s)r/r_s<\epsilon r/2$。对固定 $s$，这些多项式两两互素，因为任一公共复根会导致两个不同圆分多项式有公共根。故不同因子在整数 $T$ 处取值的最大公因数整除相应的固定非零结式。对任意素数选一个赋值最大的因子，其余各因子在该素数上的总贡献被这些结式绝对值之积控制。连同固定的 $b_s$，每个完整最高幂都为 $O(T^{\epsilon r/2})$。用 $m\asymp T^r$ 即证第二条。若所有式都是常数则直接令 $Z\to\infty$。

例如，可先用[有限素数局部构造 §4](erdos677-shift-compression.md)固定真实周期类和任意预定有限批素数上的有限精度检验。其构造给出相应的剩余类，再令本节的 $\epsilon<1/k$。这样，所有上述固定窗口的完整最高幂同时低于 $m^{1/k}$，每个窗口的超额最高幂和都为零。还可把 $I$ 任意缩小到所需正实方向的邻域。在同一列反例中不要求邻域随高度缩小，也没有保证达到五系数候选所需的逼近精度。参数固定后高度可能极大，不主张落在任何外部给定的高度上限内。

**原题缺口。** 这组例子恰好揭示光滑度与真实共同位置的差别。若将所有 $m+i,n+j$ 也列入仿射式，则对所得任意一格，$\gcd(m+i,n+j)$ 都整除固定整数 $v(m_0+i)-u(n_0+j)$。这些整数由 $u/v$ 的选择均不为零。因此全表的共同部分有界，根本无法提供碰撞所需的 $kH-O(k\log k)$ 对数质量。后续应保留同一素数在两段及两个投影中的共同落点和分配总量，单纯对独立窗口不断压低固定的最高幂指数无法迫使碰撞条件矛盾。本页未形式化，也未进行候选枚举。
