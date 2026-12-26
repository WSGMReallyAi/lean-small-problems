# Erdős 677 的两组逼近误差与下一部分商

接[分母反解与统一计数](erdos677-ray.md)第 6–7 节。以下均为纸笔证明。这里的矩指有限族的平均幂。目的在于给出不依赖未知高度的严格正下界，并把两组误差放回**同一对中心**。第 5 节可对一整类下标使用部分商限制，第 6 节同时消去两个公因数。第 7 节给出高处从任一分母直接恢复起点的公式，另见[全高度整数反解](erdos677-farey.md)对第一组完整比例的独立形式化。尚未证明所有下标都被排除。

## 1. 对象与结论

设 $k\ge3$，$m>n\ge0$ 为整数，$K=k-1$，$C=k^2-1$，$P_b=\prod_{i=1}^k(b+i)$。先只假设正数 $A,B$ 满足 $AP_m=BP_n$。记

$$
\xi=(B/A)^{1/k}>1,\qquad \lambda=\xi^2,\qquad
x=2m+k+1=pg,\qquad y=2n+k+1=qg,
$$

$$
U=3x^2-C=D_2p_2,\qquad Y=3y^2-C=D_2q_2,\qquad E=\lambda Y-U.
$$

取 $g=\gcd(x,y)$、$D_2=\gcd(U,Y)$。两组分数均按正分母约分。真正的最小公倍数碰撞可取 $A:B$ 为两侧损耗 $P_n/\operatorname{lcm}_{1\le i\le k}(n+i)$ 与 $P_m/\operatorname{lcm}_{1\le i\le k}(m+i)$ 的最简正整数比。只在用到其额外算术性质时才要求这一选法。

置

$$
V=\frac45 C(k^2-4),\quad a=3K^2-C=2K(K-1),\quad
\mu=\frac47(k^2-16),\quad r=\max(C,a)\le2K^2,
$$

$$
M_1=\frac C6(\xi-\xi^{-1}),\qquad
M_2=\frac V2(\lambda-\lambda^{-1}).
$$

这里 $\mu$ 是修正后中心三阶矩与方差之比，与前篇第 3 节的符号不同。定义

$$
\Theta_1=\frac{y^2(\xi-x/y)}{M_1},\qquad
\Theta_2=\frac{EY}{M_2}.
$$

全部高度均有

$$
\boxed{1<\Theta_1<\frac y{y-K},\qquad
\frac{1}{1+\max(0,-\mu)/Y}<\Theta_2<\frac Y{Y-a}.} \tag{1}
$$

特别地 $k\ge4$ 时 $EY>M_2$，$k=3$ 时 $EY>10M_2/11$。两组上界都可代入 $y=k+1$ 得到与未知高度无关的上界，也可与前篇第 6 节的弦线界取较小者。对于 $k\ge4$，还能在下界中保留 $\Theta_2>(1-\mu/(\lambda Y))^{-1}$。

## 2. 一个适用于两组比例的有限族引理

对非恒定的有限实数族 $s_i$ 记等权平均为 $\langle\cdot\rangle$。设

$$
\langle s\rangle=0,\quad v=\langle s^2\rangle>0,\quad
h=\langle s^3\rangle/v,\quad b=\max s_i>0,\quad R=\max |s_i|.
$$

令 $G(z)$ 为 $z-s_i$ 的几何平均，$z>b$。给定 $t>b$、$\alpha>1$，定义 $Z(w)$ 满足 $G(Z(w))=wG(t)$，$1\le w\le\alpha$。因 $G$ 连续、严格递增且趋于无穷，此定义唯一。写

$$
\rho(z)=\left\langle\frac1{1-s/z}\right\rangle,\qquad
H(z)=z^2\left(1-\frac1{\rho(z)}\right).
$$

对数求导得 $zG'(z)/G(z)=\rho(z)$，故 $wZ'=Z/\rho(Z)$。严格凸性给 $\rho>1$，又因不全为最大值有 $\rho<z/(z-b)$。于是 $Z/w$ 严格递减、$(Z-b)/w$ 严格递增，$w>1$ 时

$$
b+w(t-b)<Z(w)<wt. \tag{2}
$$

关键恒等式为

$$
H(z)=\min_{u\in\mathbb R}\left\langle\frac{(s-u)^2}{1-s/z}\right\rangle.
$$

确实，展开右侧的二次式为 $z^2(\rho-1)-2uz(\rho-1)+u^2\rho$，取最小值得左侧。任给 $u$，对 $s\sqrt{1-s/z}$ 与 $(s-u)/\sqrt{1-s/z}$ 用柯西不等式。由于 $\langle s(s-u)\rangle=v$，第一个平方平均为 $v(1-h/z)$，得到下界。上界取 $u=0$，再用 $s_i\le b$。至少有一个负的 $s_i$，故上界严格。合起来

$$
\frac{v}{1-h/z}\le H(z)\le
\left\langle\frac{s^2}{1-s/z}\right\rangle<\frac{v}{1-b/z}. \tag{3}
$$

下界本身允许等号。所需的严格号来自 (2)。积分 $-(Z/w)'=H(Z)/(Zw^2)$ 得

$$
\frac{t(\alpha t-Z(\alpha))}{\alpha}
=\int_1^\alpha\frac{tH(Z(w))}{Z(w)w^2}\,dw.
$$

记 $\Theta=t(\alpha t-Z(\alpha))/(v(\alpha-\alpha^{-1})/2)$。将被积函数除以 $v/w^3$，由 (2)、(3) 得 $w>1$ 时

$$
\frac1{1-h/(wt)}<\frac{wtH(Z)}{vZ}<\frac{t}{t-b}.
$$

这是因为左侧比较用 $Z-h<wt-h$，右侧用 $Z-b>w(t-b)$。注意 $h$ 是以 $s_i^2$ 加权的 $s_i$ 平均，因而 $h\le b$。归一化后 $\Theta$ 正是中项按 $w^{-3}\,dw$ 的加权平均。取左端最小值得

$$
\begin{cases}
(1-h/(\alpha t))^{-1},&h\ge0,\\
(1-h/t)^{-1},&h<0
\end{cases}
\quad <\Theta<\frac{t}{t-b}. \tag{4}
$$

## 3. 幂和与配对

置 $u_i=2i-k-1$，$1\le i\le k$。为核对三阶矩，记 $B_j=\langle u^j\rangle$。对 $(u_i+1)^{2j+1}-(u_i-1)^{2j+1}$ 求和，端点为 $k$ 和 $-k$，故

$$
\sum_{l=0}^j\binom{2j+1}{2l}B_{2l}=k^{2j}.
$$

由 $B_0=1$ 逐次解 $1+3B_2=k^2$、$1+10B_2+5B_4=k^4$、$1+21B_2+35B_4+7B_6=k^6$，得

$$
B_2=C/3,\qquad B_4=C(3k^2-7)/15,\qquad
B_6=C(3k^4-18k^2+31)/21.
$$

一次中心取 $s_i=-u_i$。对称性给 $h=0$，$v=C/3$，$b=R=K$。因 $x+u_i=2(m+i)$，几何平均之比为 $\xi$。在 (4) 中取 $t=y$，$Z(\xi)=x$，即得 $\Theta_1$ 的两界。

修正中心取 $s_i=3u_i^2-C$，均值为零，$b=a$，$R\le r$，且

$$
\begin{aligned}
\langle s^2\rangle &=9B_4-C^2=\tfrac45 C(k^2-4)=V,\\
\langle s^3\rangle &=27B_6-27CB_4+2C^3
=\tfrac{16}{35} C(k^2-4)(k^2-16)=V\mu .
\end{aligned}
$$

于是 $h=\mu$。由于 $U-s_i=3(x+u_i)(x-u_i)=12(m+i)(m+k+1-i)$，对全部 $i$ 相乘恰为 $12^kP_m^2$，另一侧同理。因此 $G(U)/G(Y)=\lambda$，且 $Y-a=3(y^2-K^2)>0$。在 (4) 中取 $t=Y$，$Z(\lambda)=U$，得到 (1)。特别要保留 $k=3$ 时的负号，此时 $\mu=-4$，$Y\ge40$。$k=4$ 时 $\mu=0$，(2) 仍保证 $\Theta_2>1$。

## 4. 一致二阶估计

回到第 2 节。令 $e=R/t\le1/2$，并记

$$
J(\alpha)=\frac{\int_1^\alpha w^{-4}\,dw}{\int_1^\alpha w^{-3}\,dw}
=\frac{2(\alpha^2+\alpha+1)}{3\alpha(\alpha+1)} .
$$

则有显式余项

$$
\left|\Theta-1-\frac{hJ(\alpha)}t\right|<8e^2,\qquad
\left|\Theta^{-1}-1+\frac{hJ(\alpha)}t\right|<14e^2. \tag{5}
$$

**证明。** 由 (3) 及 $1/(1-d)=1+d+d^2/(1-d)$ 得

$$
0\le H(z)/v-1-h/z\le 2R^2/z^2\qquad(z\ge t).
$$

右式用 $\langle s^4\rangle\le R^2v$。对从 $1$ 到 $w$ 的积分应用 (4) 的上界，得

$$
0\le 1-\frac{Z(w)}{wt}\le\frac{v(1-w^{-2})}{2t(t-b)}\le e^2.
$$

因此 $l=wt/Z(w)$ 满足 $1\le l\le4/3$，$l-1\le4e^2/3$。加权平均的被积量满足

$$
\begin{aligned}
\left|l H(Z)/v-1-\frac h{wt}\right|
&\le (l-1)+e(l^2-1)+2l^3e^2\\
&\le \left(\frac43+\frac{14}9+\frac{128}{27}\right)e^2<8e^2 .
\end{aligned}
$$

求平均即第一式。再由 (4) 得 $|\Theta-1|\le2e$，$\Theta^{-1}\le1+e$。代入 $\Theta^{-1}=1-(\Theta-1)+(\Theta-1)^2/\Theta$ 得第二式。常数与族的大小、$\alpha$ 及 $\alpha-1$ 无关。

令

$$
w_1=\frac1{q^2(\xi-p/q)}=\frac{g^2}{M_1\Theta_1},\qquad
w_2=\frac1{q_2^2(\lambda-p_2/q_2)}=\frac{D_2^2}{M_2\Theta_2}.
$$

它们是两组正的归一化误差的倒数，定义不要求渐近分数。由一次中心的 $h=0$、$\Theta_1>1$ 与 (5) 第一式得

$$
0<\frac{g^2}{M_1}-w_1<\frac{8K^2}{M_1q^2}\qquad (y\ge2K). \tag{6}
$$

修正中心在 $Y\ge2r$ 时有

$$
\boxed{\left|w_2-\frac{D_2^2-\mu J(\lambda)D_2/q_2}{M_2}\right|
<\frac{14r^2}{M_2q_2^2}.} \tag{7}
$$

这是 (5) 第二式乘 $D_2^2/M_2$，用 $Y=D_2q_2$ 消去余项中的 $D_2$。主项仍含 $D_2$。两式的余项系数含 $M_i^{-1}$，不可在 $\xi\downarrow1$ 时当作绝对常数。相对估计 (5) 没有这一限制。

## 5. 怎样整类排除下一部分商

本节要求对应实数无理，且所用分数确为该实数的简单连分数渐近分数。对真实碰撞，最简 $A,B$ 满足 $AB\mid L_{k-1}$，其中 $L_j=\operatorname{lcm}(1,\ldots,j)$。若 $\lambda$ 有理，则 $B/A$ 为有理数的 $k/\gcd(k,2)$ 次幂，从而 $2^{k/\gcd(k,2)}\le k-1$，与 $2^k>(k-1)^2$ 矛盾。因此 $\lambda,\xi$ 都无理。这里的整除和无理性说明见[前篇第 6 节](erdos677-ray.md)。

记 $\alpha$ 为 $\xi$ 或 $\lambda$，$P/R$ 为相应分数。若 $P/R$ 是第 $j$ 个渐近分数（从 $j=0$ 开始），设 $d$ 为下一部分商，$\beta=R_{j-1}/R$ 为前一分母与本分母之比，$R_{-1}=0$。由相邻渐近分数行列式为 $\pm1$，正误差要求 $j$ 为偶数。记下一完全商为 $d+\theta$，其中 $0<\theta<1$。于是

$$
w=\frac1{R^2(\alpha-P/R)}=d+\beta+\theta.
$$

若 $L<w<H$，必要条件为

$$
L-\beta-1<d<H-\beta. \tag{8}
$$

未固定前一分母时可用 $L-2<d<H$。对任意已知下限 $y\ge y_0\ge k+1$，设 $Y_0=3y_0^2-C$，$\mu_-=\max(0,-\mu)$。由 (1) 得到全高度适用的区间

| 比例 | $L$ | $H$ |
| --- | --- | --- |
| $p/q$ | $g^2(1-K/y_0)/M_1$ | $g^2/M_1$ |
| $p_2/q_2$ | $D_2^2(1-a/Y_0)/M_2$ | $D_2^2(1+\mu_-/Y_0)/M_2$ |

若表中某行的 $L\ge2$，则 $w>2$。由勒让德定理，该行的既约分数自动是渐近分数，可以直接使用 (8)。若 $H\le1$，则该行不可能是渐近分数，但这本身没有排除一般既约分数。

**固定公因数时的整类排除。** 对某一行，若 $d\le L-2$ 或 $d\ge H$，该下一部分商对应的所有下标均不合格，不用逐点恢复起点。公因数未知时，可以先对允许的公因数取上述开区间的并。在[前篇第 7 节](erdos677-ray.md)的平移整除中，若 $s=0$，则该组公因数（第一组为 $g^2$，第二组为 $D_2$）必须整除固定的非零整数 $(B^2-A^2)R_{a,b}$。于是得到有限个区间的并。两行同时使用还须保留 $\gcd(g^2,D_2)\mid C$，这是由 $D_2q_2=3g^2q^2-C$ 直接推出的。若 $s>0$，不能仅凭该整除把公因数视为已受固定常数限制。

**精确到单个可能的下一部分商。** 令

$$
S_1=\frac{g^2}{M_1},\quad S_2=\frac{D_2^2-\mu J(\lambda)D_2/q_2}{M_2},\quad
\varepsilon_1=\frac{8K^2}{M_1q^2},\quad
\varepsilon_2=\frac{14r^2}{M_2q_2^2}.
$$

满足 (6) 或 (7) 的对应高度要求时，$|w_i-S_i|<\varepsilon_i$。若

$$
\operatorname{dist}(S_i-\beta,\mathbb Z)\ge\varepsilon_i,
$$

则 $d=\lfloor S_i-\beta\rfloor$ 是唯一允许值。因为 $w_i-\beta$ 和 $S_i-\beta$ 严格处于同一个相邻整数开区间。若此值非正或与实际部分商不同，便可排除。即使距离条件失败，也能将 (8) 与 $S_i-\varepsilon_i<w_i<S_i+\varepsilon_i$ 联合使用。

## 6. 同一对中心同时消去两个公因数

本节重新允许任意分母。写

$$
c=\frac{M_2}{C(\lambda-1)}=\frac{V(1+\lambda^{-1})}{2C},\qquad
\gamma=\frac{M_1}{2\xi}=\frac C{12}(1-\lambda^{-1}),\qquad
\Delta_i=1-\Theta_i^{-1}.
$$

恒等式 $3y^2(\lambda-x^2/y^2)=C(\lambda-1)+E$ 的左侧除以 $C(\lambda-1)$ 得 $\Theta_1(1-\gamma\Theta_1/y^2)$。右侧同除得 $1+c\Theta_2/Y$。因此

$$
\Delta_1=\frac{\gamma\Theta_1}{y^2}+\frac{c\Theta_2}{Y\Theta_1},
\qquad -\frac{\mu_-}{Y}<\Delta_2<\frac aY. \tag{9}
$$

构造只含两组有理数和系数比的量

$$
\begin{aligned}
\mathcal B
&=3M_1q^2w_1-\sqrt{M_2}\,q_2\sqrt{w_2}\\
&=\frac{3M_1}{\xi-p/q}-\sqrt{\frac{M_2}{\lambda-p_2/q_2}}\\
&=C-3y^2\Delta_1+Y\big(1-\sqrt{1-\Delta_2}\big).
\end{aligned} \tag{10}
$$

最后一步用了 $3q^2g^2=3y^2$ 与 $q_2D_2=Y$。给定 $y\ge y_0\ge k+1$，由 (1)、(9) 得

$$
0<3y^2\Delta_1<3\gamma\frac{y_0}{y_0-K}+c\frac{y_0^2}{y_0^2-K^2}.
$$

再由 $\sqrt{1+u}\le1+u/2$（$u\ge0$）及 $1-\sqrt{1-v}<v$（$0<v<1$），得

$$
-\mu_-/2<Y\big(1-\sqrt{1-\Delta_2}\big)<a.
$$

于是所有高度下均有

$$
C-3\gamma\frac{y_0}{y_0-K}-c\frac{y_0^2}{y_0^2-K^2}-\frac{\mu_-}2
<\mathcal B< C+a=3K^2. \tag{11}
$$

当 $y\ge4K$，左端可以取为正的统一常数倍

$$
\boxed{\frac{11}{75}C<\mathcal B<3K^2.} \tag{12}
$$

确实，令 $v=1/\lambda\in(0,1)$。对 $k\ge4$，$\mu_-=0$，且

$$
4\gamma+\tfrac{16}{15}c\le C\left(\frac{1-v}3+\frac{32(1+v)}{75}\right)\le\frac{64}{75}C.
$$

对 $k=3$，$C=8$，$\mu_-=4$，$4\gamma+16c/15=24/5-8v/15$。减去 $\mu_-/2$ 后，(11) 的左端仍至少为 $6/5>11C/75$。

### 6.1 逼近共同常数

设 $y\ge4K$，置

$$
\mathcal B_*=C-3\gamma-c+\frac{\mu J(\lambda)}2.
$$

则

$$
\boxed{|\mathcal B-\mathcal B_*|<\frac{40K^4}{y^2}
\le\frac{40K^4}{\max(q^2,(q_2+C)/3)}.} \tag{13}
$$

证明中写 $u=K^2/y^2\le1/16$。于是 $Y\ge(23/8)y^2$，$C/Y\le16u/23$，$r/Y\le16u/23$。由 (1)、(5) 有

$$
0<\Theta_1-1<8u,\qquad
|\Theta_2-1|\le\frac r{Y-a}\le\frac{32}{45}u<u.
$$

利用 $3y^2/Y=1+C/Y<2$、$\Theta_1>1$，得到

$$
\left|\frac{3y^2\Theta_2}{Y\Theta_1}-1\right|
\le\frac{(3y^2/Y)|\Theta_2-1|+C/Y+|\Theta_1-1|}{\Theta_1}<11u.
$$

故 (9) 给出 $|3y^2\Delta_1-3\gamma-c|<(24\gamma+11c)u<11Cu$，这里用 $\gamma\le C/12$，$c\le4C/5$。

另一方面，$z=\Theta_2-1$ 满足 $|z|\le2r/Y$，$1+z>2/3$。函数 $(1+z)^{-1/2}$ 在零点的一阶泰勒余项的绝对值至多 $2z^2$，因为二阶导数的一半至多 $(3/8)(3/2)^{5/2}<2$。结合 (5) 得

$$
\left|Y(1-\Theta_2^{-1/2})-\frac{\mu J(\lambda)}2\right|
<12r^2/Y<17K^2u.
$$

两界相加并用 $C\le2K^2$ 得 (13) 第一式。第二式由 $y=qg$、$3y^2=D_2q_2+C$ 得到。此处的误差常数对 $k$ 和系数比是统一的，但若让 $k$ 增长，须使 $y/K^2\to\infty$ 才能由该界直接保证绝对误差趋零。

### 6.2 联合否决下标

若同时给出 $0\le l_i<w_i<h_i$，则 (10) 强制

$$
3M_1q^2 l_1-\sqrt{M_2}\,q_2\sqrt{h_2}
<\mathcal B<
3M_1q^2 h_1-\sqrt{M_2}\,q_2\sqrt{l_2}.
$$

与 (11)、适用时的 (12)、(13) 任一开区间无交集即可排除。若两组均为渐近分数，可直接取 $l_i=d_i+\beta_i$、$h_i=d_i+\beta_i+1$。只知道部分商时也可取 $l_i=d_i$、$h_i=d_i+2$。若一组不是渐近分数，该组可直接使用定义式算出的 $w_i$，或任何经证明包住它的区间。

例如 $y\ge4K$ 时，下列任一条件足够排除两组均为渐近分数的下标对

$$
\begin{aligned}
3M_1q^2(d_1+2)-\sqrt{M_2}\,q_2\sqrt{d_2}&\le 11C/75,\\
3M_1q^2d_1-\sqrt{M_2}\,q_2\sqrt{d_2+2}&\ge 3K^2 .
\end{aligned}
$$

这些条件不含公因数，按单调性也能成批使用分母或部分商的上下限。若直接给定两组比例，(10) 的第二行与 (13) 允许不经过部分商而检验它们的联合误差。此处均是必要条件，并未证明任意下标都触发否决。尤其不能假定下一部分商必大，也不能从通过误差检验推出真实周期损耗、两组中心的整数相容性或原乘积等式。

## 7. 从任一完整比例恢复中心

**全高度唯一性。** 在第 2 节的记号下，固定 $d>1$。由于

$$
\rho(z)=1+\left\langle\frac{s^2}{z(z-s)}\right\rangle,
$$

且 $z(z-s_i)$ 在 $z>b$ 上严格递增，$\rho$ 严格递减。于是

$$
z\frac{d}{dz}\log\frac{G(dz)}{G(z)}=\rho(dz)-\rho(z)<0.
$$

固定几何平均之比后，给定 $d$ 至多容许一个 $z$。分别取 $d=p/q$、$d=p_2/q_2$，对应 $z=y$、$z=Y$，即可由任一完整比例得起点对至多一个。这里只用到有限族均值为零且非恒定。

**高处的显式恢复。** 若 $y\ge4K$ 且 $y^3\ge4K^4$，定义

$$
T_1=\frac{3M_1}{\xi-p/q}+3\gamma+c,\qquad
T_2=\sqrt{\frac{M_2}{\lambda-p_2/q_2}}+C+\frac{\mu J(\lambda)}2.
$$

第 6.1 节的两个分项估计分别给出

$$
|3y^2-T_1|<11CK^2/y^2,\qquad |3y^2-T_2|<17K^4/y^2 .
$$

两上界均至多 $22K^4/y^2\le11y/2<6y-3$，最后一步用了 $y\ge4K\ge8$。所以

$$
y-1<\sqrt{T_i/3}<y+1.
$$

取与 $k+1$ 同奇偶、距 $\sqrt{T_i/3}$ 最近的整数便是 $y$。任取一组完整比例就能恢复，若两种恢复不一致则可排除。由第一组恢复时再取 $x=yp/q$，由第二组恢复时取 $x=\sqrt{(Yp_2/q_2+C)/3}$。须回验整数性、范围与原题条件。该公式用到分子和分母，与前篇第 4 节只给 $q$ 的恢复定理所需输入不同。

**只给任一分母。** 再假设 $\xi\le4$，这对真实碰撞由原始系数界成立。若 $y\ge C=k^2-1$，则给定 $k,A,B$ 后，任给 $q$ 或 $q_2$ 中一个就能恢复唯一待检点。先用

$$
p=\lfloor\xi q\rfloor\qquad\text{或}\qquad
p_2=\lfloor\lambda q_2\rfloor,
$$

再代入对应的 $T_i$。理由如下。

由 $K\ge2$ 得 $C=K(K+2)\ge4K$，$C^3\ge K^6\ge4K^4$，所以显式恢复的高度条件成立。由 (1) 得

$$
0<\xi q-p<\frac{M_1}{g(y-K)},\qquad
0<\lambda q_2-p_2<\frac{M_2}{D_2(Y-a)}.
$$

第一式有 $M_1\le5C/8<K(K+1)=C-K\le y-K$。为处理第二式，注意 $x,y\equiv k+1\pmod2$。若 $k$ 奇，则两中心均偶且 $C\equiv0\pmod4$。若 $k$ 偶，则两中心均奇且 $C\equiv3\pmod4$。两种情况均给 $4\mid D_2$。又 $Y-a=3(y^2-K^2)$，$y^2-K^2\ge C^2-K^2>CK^2$，且

$$
M_2<\tfrac{32}{5}C(k^2-4)<12CK^2.
$$

最后一步等价于 $7K^2-16K+24>0$。故两组误差都严格小于一，向下取整无歧义。更一般地，只要显式恢复的高度条件成立，且已知 $y-K\ge M_1$ 或 $12(y^2-K^2)\ge M_2$，即可对满足该项条件的分母执行同样步骤。

这里对高处给出的是直接用实数根式和取整表示的纸笔公式。对于只给 $q$ 的情形，前篇的 Lean 结果使用整数二分并要求 $y\ge3K^2$。本节把保证覆盖的起始高度降到 $C$，同时允许改给 $q_2$。固定系数并未消除全部分母，恢复得到的也只是唯一待检点。
