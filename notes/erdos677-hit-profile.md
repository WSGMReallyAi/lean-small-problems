# Erdős 677 的周期命中数、短余段与尺度整除

接[最大尺度与逐层约分](erdos677-prime-profile.md)和[尺度的局部筛](erdos677-scale-primes.md)第 4、5 节。本页是纸笔推导。只使用真实周期系数的部分对任意两个区间都成立。引入碰撞的尺度上界之后，得到同一方向在所有高度上的排除条件，覆盖 $w=1$。没有做数值枚举。

## 1. 先把多个层归到同一个短余段

设 $k\ge3,\ m\ge n+k,\ n\ge0$ 为整数，$P_i$ 和 $M_i$ 分别为区间 $(i,i+k]$ 的乘积和最小公倍数。记

$$
 A:B=(P_n/M_n):(P_m/M_m),\qquad
 x=2m+k+1=pg,\qquad y=2n+k+1=qg,
$$

其中 $A,B$ 互素，$g=\gcd(x,y)$，$p,q$ 互素。固定一个素数 $\lambda$，写

$$
 e=\lfloor\log_\lambda k\rfloor,\quad \theta=\nu_\lambda(2),\quad
 a=\nu_\lambda(g),\quad U=g/\lambda^a,\quad
 D=\nu_\lambda(B)-\nu_\lambda(A),\quad b=|D|=\nu_\lambda(AB).
$$

令 $N_m(Q)$ 为 $m$ 段内 $Q$ 的倍数个数。由 [Period.layers](../LeanSmallProblems/Erdos677/Period.lean) 和[周期公式](erdos677-state.md)，

$$
 D_t=\sum_{i=1}^t\big(N_m(\lambda^i)-N_n(\lambda^i)\big),\qquad
 D=D_e,\qquad |D-D_t|\le e-t .
$$

最后一步用到同长区间在每层的命中数之差至多为 $1$。这是本页唯一所需的周期公式。给定正互素 $A,B$，支持在 $\lambda\le k$ 上时，所有 $D=D_e$ 同时成立也足以恢复这对系数。

对每个 $1\le t\le e$，按最近倍数写成

$$
 k=C\lambda^{t+\theta}+\sigma T,\qquad \sigma=\pm1,\qquad
 0\le T\le\lambda^{t+\theta}/2 .
$$

平局任选，$T=0$ 时约定 $\sigma=1$。二进制取 $2^{t+1}$ 的最近倍数，保留双倍中心所需的奇偶信息。定义

$$
 \mathcal S=\{s\in\mathbb Z:|\lambda^a s|<T,\quad
                      \lambda^a s\equiv T-1\pmod 2\},\qquad
 L=\max(0,t+\theta-a),\qquad
 F(X)=\sum_{s\in\mathcal S}\min(L,\nu_\lambda(X-s)).
$$

允许 $\nu_\lambda(0)=+\infty$。则有精确等式

$$
 \boxed{D_t=\sigma\big(F(pU)-F(qU)\big).} \tag{1}
$$

**证明。** 一段的双倍成员是 $x+1-k,x+3-k,\ldots,x+k-1$。当 $\sigma=1$，先去掉前 $C\lambda^{t+\theta}$ 个成员，余下 $T$ 个成员的双倍偏移为 $C\lambda^{t+\theta}+1-T,\ldots,C\lambda^{t+\theta}+T-1$，步长为 2。当 $\sigma=-1$，向右补 $T$ 个成员，补入的双倍偏移也恰为这些数。完整块在各层的计数两侧相同。$\lambda^i$ 整除区间成员等价于 $\lambda^{i+\theta}$ 整除双倍成员，所以对 $i\le t$，只需比较 $x,y$ 对偏移 $r=1-T,3-T,\ldots,T-1$ 的命中数，负号由对称性吸收。

当 $i+\theta\le a$，两边计数相同。更高层仅 $r=\lambda^a s$ 可能命中，约分后分别要求 $\lambda^{i+\theta-a}$ 整除 $pU-s,qU-s$。新层号遍历 $1,\ldots,L$，只有 $\lambda=2,a=0$ 时从 2 开始。后一情形下 $p,q,U$ 都是奇数，补上的第 1 层两边相同。逐个 $s$ 求和即得 (1)。证毕。

### 精确的中心项分支

若 $T=0$ 则 $D_t=0$。若 $1\le T\le\lambda^a$，只有 $T$ 奇时 $\mathcal S=\{0\}$，否则为空。特别地在 $T=1$ 时，无须预知 $a$，

$$
 D_t=\sigma\big(\min(L,\nu_\lambda(p))-\min(L,\nu_\lambda(q))\big). \tag{2}
$$

若 $\lambda\nmid pq$，该前缀消失，故 $b\le e-t$。若 $\lambda\mid pq$，令 $u=\nu_\lambda(pq)$，$\eta=1$ 当 $\lambda\mid p$，否则 $\eta=-1$，则必须

$$
 \max(0,\sigma\eta D-e+t)\le\min(u,L)\le
 \min(u,t+\theta,\sigma\eta D+e-t).
$$

记两端为 $B_-,B_+$。若 $B_->B_+$，此方向不可能。否则 $B_->0$ 时有 $a\le t+\theta-B_-$，$u>B_+$ 时有 $a\ge t+\theta-B_+$。这两个界合在一起对 $|D-D_t|\le e-t$ 足够，仍需保留其余层的实际约束。

当 $t=e$ 且 $T=1$ 时，(2) 直接给出该素数处的周期充要条件。即使 $b=0$，只要 $\lambda\mid pq$ 也强迫 $\lambda^{e+\theta}\mid g$。当 $b>0$，指定方向的一侧必须满足 $\lambda^b\mid p$ 或 $\lambda^b\mid q$，并且若 $u>b$，就必须精确取 $a=e+\theta-b$。

### 同时缩短真实区间

另一种处理共同低层的方法会保留全部更高层。令 $f=1+(k\bmod2)$，则 $f\mid g$。取 $\ell=\lambda^d$，其中 $d=\nu_\lambda(g/f)$。分别在两段保留 $\ell$ 的倍数后除以 $\ell$，得到两组连续整数。双倍中心改为 $pg/\ell,qg/\ell$，长度相同且为

$$
 K=\begin{cases}
 2\lfloor(k-1)/(2\ell)\rfloor+1 & k\text{ 奇},\\
 2\lfloor(k-1+\ell)/(2\ell)\rfloor & k\text{ 偶}.
 \end{cases}
$$

奇长时以整数中心计两侧，偶长时 $\ell$ 是奇数，正偏移只需计不超过 $(k-1)/\ell$ 的正奇数。条件 $K\ge1$ 下，两段最小公倍数在 $\lambda$ 处的指数都恰好下降 $d$。周期系数指数差 $D$ 原样保留，因为前 $d$ 层都等量命中，更高层的计数与短段精确对应。若 $K=0$，各层损耗差都为零。

例如 $\lambda\nmid pq,\ K\ge2$，置 $e'=\lfloor\log_\lambda K\rfloor$。则

$$
 b+\min\big(e',\max_{j=-1,0,1}\nu_\lambda(K+j)\big)\le e'.
$$

对于 $\lambda^t\mid K$，该层计数相等。对于 $\lambda^t\mid K\pm1$，奇素数时由短段的 (2) 知前 $t$ 层无差。二进制时只可能 $K$ 奇，两个短段的整数中心都是奇数。若 $K\equiv\sigma\bmod 2^t$，$\sigma=\pm1$，以 $K-\sigma$ 为完整块长度，多出或缺少的单项分别是整数中心加 $(K-\sigma)/2$。在每个 $i\le t$ 上，这一项是否为 $2^i$ 倍数在两侧一致。事实上 $i<t$ 时两边都是奇数，$i=t\ge2$ 时也都是奇数，$i=t=1$ 时两边奇偶相同。这证明了该界。这里只在素数 $\lambda$ 上使用缩短的区间，未假设短段在所有素数处也碰撞。

## 2. 不指定起点也能得到尺度指数上限

现在设 $b>0$，只需处理 $b\le e$。定义

$$
 c=\max(\nu_\lambda(p-q),\nu_\lambda(p+q)).
$$

任取 $e-b<t\le e$，仍用第 1 节与 $t$ 对应的量。置

$$
 j=b-e+t,\qquad \kappa=c+j,\qquad
 h=\begin{cases}p&\sigma D>0,\\q&\sigma D<0.\end{cases}
$$

那么

$$
 \boxed{ a\le e+\theta-c-b,\qquad
 \exists s\in\mathcal S,\quad hU\equiv s\pmod{\lambda^\kappa}. } \tag{3}
$$

**证明。** 由 $|D-D_t|\le e-t$，$D_t$ 与 $D$ 同号，且 $|D_t|\ge j$。在 (1) 的每一层，两个计数之差仍至多为 $1$。对新层号 $\ell\le c$，因 $p\equiv\pm q\bmod\lambda^\ell$ 和 $\mathcal S=-\mathcal S$，两边相同。所以至少有 $j$ 个 $\ell>c$ 在指定方向上多命中一次，至少一个这样的 $\ell$ 满足 $L\ge\ell\ge c+j$。将该层命中的偏移取为 $s$ 即得。证毕。

特别地 $T=0$ 自动排除。若 $T$ 为奇数且 $\lambda^\kappa\mid h$，同余允许 $s=0$。在其余情形，令

$$
 u_t=\min(\kappa,\nu_\lambda(h)),\qquad
 \rho_t=\begin{cases}2&\lambda\ne2,\ T\text{ 奇},\\1&\text{其余}.\end{cases}
$$

则 (3) 的非零偏移必须满足

$$
 \boxed{\lambda^{a+u_t}\rho_t\le T-1.} \tag{4}
$$

这是因为 $\lambda^{u_t}\mid s$，奇素数且 $T$ 奇时 $s$ 还得是偶数。这个界与 $\lambda$ 是否整除比例的分子或分母无关。若 $\lambda\nmid pq$，(4) 对每个指定的 $t$ 都适用，且 $u_t=0$。例如奇素数下取 $t=e-b+1$，就有

$$
 \lambda^a<\operatorname{dist}(k,\lambda^{e-b+1}\mathbb Z).
$$

(3) 中指数上界也可由 [RayUnitCap.span_bound](../LeanSmallProblems/Erdos677/RayUnitCap.lean) 得出。这里还要求同一层上的命中方向、偏移和单位同时可行。

**合并。** 令 $G$ 为已知的尺度整除上界，即 $g\mid G$，可使用 [RayCap](../LeanSmallProblems/Erdos677/RayCap.lean) 在碰撞假设下给出的 $g_*$。对每个 $\lambda\mid AB$，将 $\nu_\lambda(G)$ 与 (3) 的上界、所有有效的 $\lfloor\log_\lambda((T-1)/\rho_t)\rfloor-u_t$ 取最小，其他指数不变。若上界为负或要求 $T-1\ge1$ 时失败，排除此方向。否则得到更小或相同的 $G$，仍有 $g\mid G$。因此依旧可在该 $G$ 上检验原来的单调高度条件。此处只主张必要性，取到所有指数上界的尺度可能无法同时满足 (1) 的单位条件。

## 3. 不指定尺度指数，直接压缩到同一整数的整除

固定任一 $g\mid G$ 的上界 $G$，给定 $g\ge g_{\min}>0$。例如几何条件就给出 $g_{\min}\ge 2k/(p-q)$ 和 $g_{\min}\ge (k+1)/q$，也可以同时纳入修正平方下界。保持 (3) 的参数，作第二次约分

$$
 z=G/g,\qquad G_0=G/\lambda^{\nu_\lambda(G)},\qquad
 z_0=z/\lambda^{\nu_\lambda(z)}.
$$

有 $G_0=Uz_0$。将 (3) 乘以 $z_0$，记 $R=s z_0$，立得

$$
 \boxed{R\equiv hG_0\pmod{\lambda^\kappa},\qquad z_0\mid R,\qquad
       |R|g\le G_0(T-1).} \tag{5}
$$

末式用到了 $z_0g=\lambda^aG_0$。于是只用 $k,A,B,p,q,G$ 就可写出上界

$$
 g\cdot\|hG_0\|_{\lambda^\kappa}\le G_0(T-1),\qquad
 \|v\|_m=\min_{j\in\mathbb Z}|v-jm|.
$$

若代入 $g_{\min}$ 后仍违反该式，整方向排除。若 $\lambda^\kappa g_{\min}>2G_0(T-1)$，则 $R$ 已经唯一确定为 $hG_0$ 模 $\lambda^\kappa$ 的最小绝对值代表元。平局时两个代表都超出了范围。只要有解就得到新的**下整除**

$$
 \boxed{\frac{G_0}{\gcd(G_0,|R|)}\mid g.} \tag{6}
$$

这是由 $z_0\mid\gcd(G_0,|R|)$ 得出。各个素数和各个前缀都限制同一个 $g$，可以把全部 (6) 和第 1 节所得的强制素数幂取最小公倍数 $D_0$。若 $D_0\nmid G$，或者

$$
 \left\lceil\frac{g_{\min}}{D_0}\right\rceil>
 \left\lfloor\frac{g_{\max}}{D_0}\right\rfloor ,
$$

就不可能存在真尺度。这里 $g_{\max}$ 取 $G$ 与所有非零范数给出的上界的最小值。若两个取整值相等，就只需检验一个尺度。仍须检验这个尺度整除 $G$、产生实际的周期系数且满足原乘积等式。

### 把下整除送入互补平方同余

若 $G$ 也满足 [RayResidue.complement_residue_iff](../LeanSmallProblems/Erdos677/RayResidue.lean) 所需的公因数等式，则矩同余给出固定的 $S>0,R_0\in\mathbb Z$，使 $S\mid z^2(z^2-R_0)$。取 $V=G/D_0$，因 $z\mid V$ 可得

$$
 S'=\frac{S}{\gcd(S,V^2)},\qquad
 \boxed{z^2\equiv R_0\pmod{S'}.}
$$

只需将原整除的右端乘 $(V/z)^2$ 再约去公因数。若 $S'>\min(V,G/g_{\min})^2$，$z^2$ 只能是 $R_0$ 模 $S'$ 的最小非负代表元。该数非正、非平方或其平方根不整除 $V$ 时可排除整个方向。构造 $D_0$ 时可以使用较小的整除上界，但此处的 $G,z$ 必须对应同一个满足公因数等式的上界。可以直接保留原始 $g_*$ 作此用途。

### 只剩一对非零偏移时的平方同余

设 $\lambda\nmid pq$，记 $v=\nu_\lambda(p^2-q^2)=c+\theta$。在 (1) 中，$\lambda\mid s$ 的项均为零。将其余的正负偏移配对，记 $\mathcal R=\{s\in\mathcal S:s>0,\ \lambda\nmid s\}$，若 $L>0$，则

$$
 D_t=\sigma\sum_{r\in\mathcal R}
 \big(\min(L+\theta,\nu_\lambda(p^2U^2-r^2))-
      \min(L+\theta,\nu_\lambda(q^2U^2-r^2))\big).
$$

奇素数时，每对 $X-r,X+r$ 至少一项为单位。二进制时两项都为偶数且恰有一项的赋值为 $1$，因此两项截断之和是平方差赋值截断至 $L+1$。若 $\mathcal R=\{r\}$，在 $e-b<t\le e$ 的范围，要求 $D_t$ 与 $D$ 同号且 $|D_t|\ge j$，恰等价于

$$
 \min(L+\theta,\nu_\lambda(h^2U^2-r^2))\ge v+j .
$$

确实两项平方差相减的赋值恰为 $v$，故一旦截断读数不相同，较小者必为 $v$。当 $t=e$ 时把上面的不等式改成等式，即为周期目标 $D_e=D$ 的充要条件。可将该平方同余与[逐层中心乘积](erdos677-scale-primes.md)式 (3) 在同一个单位 $U$ 上联立。

## 4. 两个直接排除

### 真实系数与比例各自允许，联合时失败

设 $\lambda\ge7$ 为任意奇素数，$k=\lambda+1$，$A=1,\ B=\lambda$。该系数对确实可单独实现。令 $m\equiv-1,\ n\equiv0\bmod\lambda$，并让另外每个素数的两起点模其不超过 $k$ 的最高幂相等。中国剩余定理允许 $m\ge n+k$，周期公式给出所需系数对。

但此时 $t=e=1$，(2) 立即强迫 $\lambda\mid p$ 且 $\lambda\nmid g$，所以 **所有 $\lambda\nmid p$ 的方向都被排除**。这一限制甚至早于乘积等式。

为检验上一轮的最大尺度判据能否自动做到这一点，取 $q=4k\lambda+1,\ p=q+2$，两者互素且均为奇数。令 $L_k=\operatorname{lcm}(1,\ldots,k)$，$L_*$ 为全部正中心偏移的最小公倍数，取

$$
 g=C=\gcd(L_*,L_k/\lambda).
$$

此 $g$ 为奇数且不含 $\lambda$。它同时被互素的 $\lambda-2,\lambda-4$ 整除，故 $g\ge k$。起点由 $pg,qg$ 合法反解，间距 $g\ge k$，并且 $\lambda\nmid k(m-n)(m+n+k+1)$，所以以目标 $A,B$ 检查 [Period.squeeze](../LeanSmallProblems/Erdos677/Period.lean) 通过。此时 $w=1$，最大尺度所需的公因数等式也通过。还可直接估计

$$
 \frac{3p^2g^2-k^2+1}{3q^2g^2-k^2+1}
 =1+\frac{12(q+1)g^2}{3q^2g^2-k^2+1}
 <1+\frac{12}{q}.
$$

右端的 $k$ 次方小于 $\exp(3/\lambda)<3<\lambda^2$。因此 [RayCap.lower_iff](../LeanSmallProblems/Erdos677/RayCap.lean) 的单调条件通过，最大尺度也会通过。而本方向的 $p\equiv3\bmod\lambda$，根本无法产生目标周期系数。这一族只用于区分所列必要条件的强弱，未声称能通过其余全局逼近检验。

### 长度 $2\lambda^e-1$ 的奇中心

设 $\lambda$ 为奇素数，$e\ge1$，$k=2\lambda^e-1$。此时 $\lfloor\log_\lambda k\rfloor=e$，在 $t=e$ 处有 $\sigma=-1,\ T=1$。对真实碰撞，必有

$$
 \boxed{\lambda\mid p\iff\lambda\mid A,\qquad
        \lambda\mid q\iff\lambda\mid B.}
$$

由 (2)，若 $b>0$，系数的方向已经强迫相应的 $p$ 或 $q$ 被 $\lambda$ 整除。反过来若 $\lambda\mid pq$ 但 $b=0$，由 (2) 知 $\lambda^e\mid g$。两个区间的中心整数是 $pg/2,qg/2$，各自到端点的距离是 $\lambda^e-1$。故每段只有中心整数是 $\lambda^e$ 的倍数，两个最小公倍数的 $\lambda$ 指数相差 $\nu_\lambda(p)-\nu_\lambda(q)\ne0$，矛盾。这个论证也可复用[中心素数幂的承载条件](erdos677-central-powers.md)第 1 节。

## 5. 来源和下一步

[Danesh–Bianchetti](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) 的[全文](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf)式 (19)–(25) 已给出素数幂命中数、进位与间距限制。本库的 [Period.layers、Period.squeeze](../LeanSmallProblems/Erdos677/Period.lean) 同时保留了反向对齐。这里直接使用这些逐层计数，并将前缀整体投影到同一个短余段，得到 (1)–(6)。与[上轮的逐层允许区间](erdos677-scale-primes.md)式 (5) 相比，(1) 保留了同一个 $U$ 在各层上的依赖。未作首创性判断。

最有用的下一步是把 (5) 的指定侧 $h$、恢复的短偏移 $R$ 和加权乘积的单位同余联立。$b=0$ 时方向条件 (3) 不启动，但零差仍须满足 (1)，特别是 (2) 能强制某些素数幂整除 $g$。当 $G_0$ 很大而 $g_{\min}$ 很小时，(5) 允许多个代表元，尚未证明总能强制排除或唯一恢复。
