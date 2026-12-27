# Erdős 677 的局部周期数据能锁定到什么程度

**对象。** 固定实数 $P\ge24,\ \varepsilon>0$。任取充分大的 $k$ 和任意一对实际起点
$$
 m\ge n+k,\quad n\ge0,\qquad
 k^{24}\le Y=2n+k+1\le k^P,\quad Y<X=2m+k+1\le4Y .
$$
沿用[周期微调](erdos677-tuned-loss.md)的 $P_z,M_z,\ell_z$。取任意素数集合 $S\subseteq\{\ell:\ell<k\}$，在这些素数上固定**这一对起点**的全部周期数据。可以扩大 $S$，先把 $\ell\le\sqrt k$ 以及 $kXY(X^2-Y^2)$ 的全部小于 $k$ 的素因子也固定。以下用扩大后的 $S$。令
$$
 \begin{aligned}
 R_S&=\prod_{\ell\in S}\ell^{\nu_\ell(\ell_m)-\nu_\ell(\ell_n)},&
 \mathcal U&=\{\ell<k:\ell\text{ 为素数},\ \ell\notin S\},\\
 H_{\mathcal U}&=\sum_{\ell\in\mathcal U}\log\ell,&
 \Delta&=\log(P_m/P_n)-\log R_S .
 \end{aligned}
$$
$R_S$ 可小于 $1$。要用其他起点 $m',n'$ 实现一个最简比 $B/A=\ell_{m'}/\ell_{n'}$，保持对所有 $\ell\in S$ 的两项起点模 $\ell^{\lfloor\log_\ell(k-1)\rfloor}$ 不变。最后在**原来的** $X,Y$ 上检验该比值。

## 1. 统一的余量条件（纸笔）

若
$$
 \boxed{|\Delta|\le H_{\mathcal U}-\varepsilon k,}                \tag{1}
$$
则存在这样的系数，满足
$$
 \begin{gathered}
 B/A\ne\ell_m/\ell_n,\qquad AP_m<BP_n,\qquad
 0<\log(B/A)-\log(P_m/P_n)< k^{1-14P},\\
 1<X/Y<\xi=(B/A)^{1/k},\qquad
 \mathcal C_*,\quad \mathcal C_3,\quad\mathcal C_5 .
 \end{gathered}                                                    \tag{2}
$$
三项条件见[全方向计数](erdos677-count-read.md) §1。固定 $T=Y$。因而[二阶选行](erdos677-bent-rows.md)的全部行都在原中心通过取整、整数像和平方检验。对这些固定系数，这对中心本身就是所在倍高带内唯一的严格候选。与此同时，$B/A$ 在 $S$ 上与原中心的真实系数逐素数完全相同。因 $\mathcal U$ 中各素数都不整除 $kXY(X^2-Y^2)$，还保留了
$$
 AB\gcd(L_k,\operatorname{lcm}(k,m-n,m+n+k+1))\mid L_k .
$$
确实在 $S$ 上直接用[真实周期预算](erdos677-scale-primes.md) §1，在 $\mathcal U$ 上每个素数最多贡献一次。素数 $k$ 本身若存在则不出现在 $AB$ 中。

反向，任何满足这些局部要求的比值都有
$$
 |\log(B/A)-\log R_S|\le H_{\mathcal U}.
$$
因此 $|\Delta|\ge H_{\mathcal U}+\varepsilon k$ 会排除 (2) 中的指定对数精度。这里有一个边界区间，未给出其中的充要条件。另须区分与原比值一致的情形。若本身有碰撞，则 $\Delta=\log(\ell_m/\ell_n)-\log R_S$，自动满足非严格上界。

## 2. 带冻结数据的逼近证明

对 $\ell\in\mathcal U$，有 $\ell^2>k,\ \ell\nmid k$。故系数指数的可选集合恰为 $\{-1,0,1\}$，由[微调 §2.3](erdos677-tuned-loss.md) 的 CRT 证明可对所有素数同时实现。这也给出反向界。

由 (1)，$\#\mathcal U\ge\varepsilon k/\log k$。取 $0<c<\min(\varepsilon/4,1/4)$，由素数定理，$[ck,k]$ 中仍有 $\gg_\varepsilon k/\log k$ 个可用素数。在这个集合中使用[微调 §2.1–2.2](erdos677-tuned-loss.md)的差分立方体。原证明只需要起始密度和点位于 $[ck,k]$，把分母下界 $k/2$ 换为 $ck$，(5) 上界的常数改为依赖 $c,j$ 即可。取 $D=14P$，预留 $O_D(k^{1/4})$ 个点只花去 $o(k)$ 的对数总量。

逼近两个不同目标 $\Delta+k^{1-D}/3$ 与 $\Delta+2k^{1-D}/3$。剩余对数总量超过两者绝对值，先按目标符号累加到越过目标，零目标可不加。误差至多 $\log k$。再用预留的立方体逐档校正到 $O_{D,\varepsilon}(k^{-D-1})$。两个所得比值不同，至少一个有别于 $\ell_m/\ell_n$。把这个比值固定，记 $\xi_0=(P_m/P_n)^{1/k}$，则 $0<\log(\xi/\xi_0)<k^{-D}$。由配对正偏移得 $\xi_0>X/Y$。又由 $AB\mid L_{k-1}$ 得 $\xi<\sqrt8$。

## 3. 容许方向任意接近一

在 $\xi_0$ 处有精确加权乘积等式。沿用[微调 §3.3](erdos677-tuned-loss.md) 的 $z=k(k^2-1)/(6Y^2),\ s=g^2$，以及除去尺度的系数和读数。该节 (9) 在精确乘积等式下与方向无关，给出
$$
 \bar R-1\asymp z^2,\qquad c_1 z^4/k\le\bar U-1< z^4/12
$$
其中 $c_1>0$ 为绝对常数。只要补上当 $X/Y$ 接近 $1$ 时的分母估计即可。

在区间 $\xi_0\le\zeta\le\xi$ 上记 $\rho=(X/(\zeta Y))^k,\ w=(Y/X)^2$。有
$$
 B_0=1-\rho,\qquad B_j=e_j Y^{-2j}(1-\rho w^j),\qquad
 B_1\ge z(1-w)\ge z/(4Y) .
$$
末步用 $X>Y,\ X\le4Y$。在左端点 $\bar a=B_1/B_0\le(1-z)^{-1}$，而 $B_0$ 随 $\zeta$ 递增，故全段 $B_0\ge z/(8Y)$。$B_j=O(z^j),\ |B'_j|\le k z^j$，对 $0\le j\le4$ 均成立。于是 $\bar a,\bar b,\bar c,\bar d$ 的导数为 $O(kY^2/z)$。区间长度 $O(k^{-14P})$，故各项变化量为
$$
 O(k^{1-14P}Y^2/z)=o(z^4/k),
$$
因为 $Y\le k^P,\ z\gg k^{3-2P}$。$\bar R$ 接近 $1$，$\bar F'(\bar R)=O(z)$，所以 $\bar U$ 对这些系数的偏导一致有界。两种读数的变化量也是 $o(z^4/k)$。由此得严格五系数检验，并用 $Yz^2=o(1)$ 得两种取整检验。所有误差界对 $S$ 及起点一致。

## 4. 能事先指定多少个素数

任取 $0<\theta<1,\ 0\le s_0<(1-\theta)/2$。若 $\log(X/Y)\le\theta$，可**任意**预先指定至多 $s_0 k/\log k$ 个素数。额外加入的素数只有 $O(\sqrt k+P\log k)$ 个。每个冻结素数的绝对对数贡献至多 $\log k$。因此由素数定理和配对展开
$$
 H_{\mathcal U}\ge(1-s_0-o(1))k,\quad
 |\log R_S|\le (s_0+o(1))k,\quad
 \log(P_m/P_n)=k\log(X/Y)+O(k^3/Y^2).
$$
取 $\varepsilon=(1-\theta-2s_0)/2$ 就有 (1)。例如 $X/Y\le\sqrt e$ 时，可任取一个严格小于 $1/4$ 的固定比例，按该比例预先指定小于 $k$ 的素数，保持所有相关周期数据，仍有假阳性。

**量词和局限。** 先给出 $k,m,n,S$，再选一个错误系数同时通过所列检验。改变 $S$ 可以重新选系数。若在知道系数后专门找一个不一致的素数，当然能识别此类错误。没有证明所有素数一起指定时仍能造假，也没有要求冻结素数上两段的最小公倍数指数彼此相等。固定幂高度在充分大长度时已被[六频估计](erdos677-sums.md)排除真实碰撞，所以这项构造针对方法的适用边界。它也说明为何把同一中心上的全部周期数据接入新的唯一候选仍有必要。
