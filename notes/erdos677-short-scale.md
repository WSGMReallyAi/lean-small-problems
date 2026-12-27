# Erdős 677 的低尺度、短余数和整方向排除

本页按纸笔推导撰写。已由 Lean 核验的部分、原题接口和适用条件另见[模数合并与提升计数](erdos677-mod-join.md)。第 6 节的非零提升计数上界见 [RayLiftCount](../LeanSmallProblems/Erdos677/RayLiftCount.lean)。高次幂分类与例族构造仍属纸笔。

本页给出纸笔推导，接[互补平方检验](erdos677-joint-pin.md)和[周期命中数](erdos677-hit-profile.md)。沿用

$$
 P_x=\prod_{i=1}^k(x+i),\quad M_x=\operatorname{lcm}_{1\le i\le k}(x+i),\quad
 A:B=(P_n/M_n):(P_m/M_m),\quad
 pg=2m+k+1,\quad qg=2n+k+1.
$$

取 $k\ge3,\ m\ge n+k,\ n\ge0$，约分使 $\gcd(A,B)=\gcd(p,q)=1$。碰撞指 $M_m=M_n$，等价于 $A P_m=B P_n$。目标是在固定 $k,A,B,p,q$ 的前提下限制一切可能的 $g$。下面两族方向在任意高度都被排除，构造部分另证实际区间确能产生指定的系数与方向。

## 1. 短余段变成一条余数等式

取奇素数 $\lambda$，$Q=\lambda^e,\ e\ge1$。先设

$$
 k=Q+\delta,\qquad a=\nu_\lambda(g)<e,\qquad
 |\delta|\le\lambda^a,\qquad \lambda\nmid pqAB.
$$

设 $H_x=\lfloor x/Q\rfloor+1$，并定义

$$
 r_m=pg-2QH_m,\qquad r_n=qg-2QH_n,\qquad
 \eta=\begin{cases}
 0 & \delta\text{ 偶},\\
 \operatorname{sgn}(\delta) & \delta\text{ 奇}.
 \end{cases}
$$

若有非零整数 $u,v$ 满足

$$
 \lambda\nmid uv,\qquad
 vp\equiv uq\pmod{\lambda Q},\qquad
 A u^{1+\eta}\equiv B v^{1+\eta}\pmod\lambda,                       \tag{1}
$$

那么碰撞要求

$$
 \boxed{\lambda Q\mid v r_m-u r_n,\qquad
 0<|r_x|<Q,\qquad \nu_\lambda(r_x)=a,\qquad r_x\equiv\delta\pmod2.}  \tag{2}
$$

**证明。** 由 $r_x=2(x\bmod Q)+\delta+1-Q$ 可知 $|r_x|\le Q+|\delta|-1$，且奇偶性如上。由中心表示知 $\nu_\lambda(r_x)=a<e$，故 $r_x$ 是非零的 $\lambda^a$ 倍数，不能为 $\pm Q$。结合 $|\delta|\le\lambda^a$ 得到严格界。

用 [RayStrip.bin_compress](../LeanSmallProblems/Erdos677/RayStrip.lean) 在长度 $Q$ 处压缩。写 $P_x(b)=\prod_{i=1}^b(x+i)$，有

$$
 P_x(Q)=Q!\,H_x\,E_x,\qquad E_x\in1+\lambda\mathbb Z_{(\lambda)}.
$$

对 $\delta\ne0$，令 $T=|\delta|$。当 $\delta>0$，需要在 $P_x(Q)$ 后乘上尾段。当 $\delta<0$，需要除去长度 $Q$ 的末尾 $T$ 项。两种情形的尾段乘积 $F_x$ 都满足

$$
 2^T F_m=\prod_{j=1}^T(pg+Q+2j-T-1),\qquad
 2^T F_n=\prod_{j=1}^T(qg+Q+2j-T-1).
$$

对 $s=2j-T-1\ne0$，因 $|s|<\lambda^a$，有 $\nu_\lambda(s)<a$。把分子分母同时除以 $\lambda^{\nu_\lambda(s)}$，对应因子之比在模 $\lambda$ 下等于 1。若 $s=0$，则除以 $\lambda^a$ 后该比等于 $p/q\bmod\lambda$。综上，

$$
 (F_m/F_n)^{\operatorname{sgn}\delta}\equiv(p/q)^\eta\pmod\lambda .
$$

$\delta=0$ 时尾段因子取 1。把以上单位关系代入加权乘积等式，得

$$
 A(p/q)^\eta H_m\equiv B H_n\pmod\lambda.
$$

这里没有除以 $H_m$ 或 $H_n$。由 (1) 立即有 $v H_m\equiv u H_n\pmod\lambda$，进而 $v r_m-u r_n=(vp-uq)g-2Q(vH_m-uH_n)$ 被 $\lambda Q$ 整除。证毕。

由 (2) 有两种无需知道 $g$ 的单位部分的排除法。

* **偶长度。** 若 $\delta$ 奇，$u,v$ 奇偶相反且 $|u|+|v|\le\lambda$，则 $v r_m-u r_n$ 为奇数，绝对值又小于 $\lambda Q$，矛盾。
* **奇长度。** 若 $\delta$ 偶，$\gcd(u,v)=1,\ |u|+|v|\le2\lambda$，则因 $v r_m-u r_n$ 为偶数，它被 $2\lambda Q$ 整除，大小界迫使它为零。于是 $(r_m,r_n)=(u z,v z)$，其中 $2\lambda^a\mid z$ 且 $z\ne0$。故
  $$
   2\max(|u|,|v|)<\lambda^{e-a}.
  $$
  违反这一不等式就能排除相应的 $a$。

## 2. 把低尺度与高尺度放在同一方向上

令 $L_*$ 为 $k-1,k-3,\ldots$ 中正数的最小公倍数，$w=g/\gcd(g,L_*)$。若 $Q\mid g$ 但 $Q\nmid L_*$，则 $\lambda\mid w$，从 [RayBudget](../LeanSmallProblems/Erdos677/RayBudget.lean) 的 $w^2\mid B q^{k\bmod2}-A p^{k\bmod2}$ 得到

$$
 \lambda^2\mid B q^{k\bmod2}-A p^{k\bmod2}.                          \tag{3}
$$

下面取 $|\delta|<Q$，保留 (1) 和 $\lambda\nmid pqAB$，取消原来对 $a$ 的两项假设。

**偶长度、正余段。** 设 $0<\delta<Q$ 为奇数，$u,v$ 奇偶相反，$|u|+|v|\le\lambda$，$\lambda\nmid(u^2-v^2)$。则

$$
 \boxed{\lambda^{\nu_\lambda(g)}<\delta.}                            \tag{4}
$$

若 $Q\mid g$，则 $Q<k<2Q$。由 [RaySquare.single_band、collision_unit_square](../LeanSmallProblems/Erdos677/RaySquare.lean)，下式的 $\gamma$ 必为模 $\lambda$ 的单位，

$$
 \gamma=\frac{Bq^2-Ap^2}{\gcd(B-A,A(p^2-q^2))}.
$$

由 (1) 分子被 $\lambda$ 整除而分母不被整除，矛盾。故 $a<e$，再由第 1 节偶长度排除法得 (4)。

**偶长度、负余段。** 设 $-Q<\delta<0$ 为奇数，$u,v$ 奇偶相反，$|u|+|v|\le\lambda$，$\lambda^2\nmid B-A$。由于 $k<Q$，有 $Q\nmid L_*$，由 (3) 和第 1 节得 $\lambda^{\nu_\lambda(g)}<|\delta|$。这两个偶长度结论在 $|\delta|=1$ 时排除了整条方向。

**奇长度。** 设 $\delta$ 偶，$\gcd(u,v)=1,\ |u|+|v|\le2\lambda$，$\lambda^2\nmid Bq-Ap$。因 $k<2Q$ 且正偏移均为偶数，$Q\nmid L_*$。此时 (3) 仍排除了 $a\ge e$。于是

$$
 \boxed{a<e,\qquad
 \lambda^a<|\delta|\ \text{或}\ 2\max(|u|,|v|)<\lambda^{e-a}.}       \tag{5}
$$

这些上界也可与[互补平方检验](erdos677-joint-pin.md)合用。例如 (4) 给出 $\nu_\lambda(g)\le\lfloor\log_\lambda(\delta-1)\rfloor$（$\delta>1$）。若固定 $gt=G$，就得到了 $\nu_\lambda(t)$ 的下界。对各素数同时取最小公倍数可加强对 $t$ 的强制整除。

## 3. 两个确实产生指定系数的无限方向族

### 3.1 任意奇素数幂加一中的一族

设 $\lambda\ge5$，$k=Q+1$，$A=1,\ B=4$，$\lambda\nmid q$，$p\equiv 2q\bmod\lambda Q$。取 $u=2,\ v=1$，由 (4) 立即排除一切 $g$。这里 $\lambda\nmid pq$。

为构造真实方向，记 $P$ 为不超过 $k$ 的最大二幂，$D=P/2$。额外要求 $k$ 既非 $P$ 又非 $3P/2$。任一上述素数的正偶数指数都满足此要求，因为此时 $k\equiv2\bmod 8$ 且 $k\ge26$。设

$$
 g=L_*,\qquad p=q+D.
$$

由于 $g$ 是奇数，任意不超过 $k$ 的奇素数幂都整除 $g$，而 $m-n=Dg/2$ 在二进制的 $D/2$ 及以下层也整除对齐。只需令 $m$ 段在 $D,P$ 这两层各多一次命中。写 $b=k\bmod D$，则 $0<b<D$。令 $x=\max(0,D/2-b)$，有

$$
 0\le x<D-b,\qquad D-b\le x+D/2<D.
$$

取 $n\equiv x\bmod D$，就有 $m\equiv x+D/2\bmod D$，恰好只有 $m$ 段在 $D$ 层多命中一次。

* 若 $k=P+b$，选 $n$ 的模 $P$ 提升使 $m\equiv x+D/2+D\bmod P$。此时 $m\bmod P\ge P-b$，而 $n\bmod P<P-b$。
* 若 $k=P+D+b$，取 $n\equiv x\bmod P$。此时 $n\bmod P<D-b$，而 $m\bmod P\ge D-b$。

两种情形均达到目标。要求 $qg\equiv2n+k+1\bmod 2P$，再加 $q\equiv D\bmod\lambda Q$。由中国剩余定理可取任意大的奇数 $q$，与 $D$ 互素，且 $p\equiv2q\bmod\lambda Q$。中心反解给出非负整数起点，间距 $Dg/2\ge k$，因为 $P\ge8$ 且 $g\ge Q=k-1$。由 [Period.layers](../LeanSmallProblems/Erdos677/Period.lean) 即得真实的 $A:B=1:4$。

### 3.2 每个奇素数长度均有一族

设 $k=\lambda\ge5$ 为素数，$A=1,\ B=2$，$\lambda\nmid q$，$p\equiv(\lambda+2)q\bmod\lambda^2$。取 $e=1,\delta=0,\ u=\lambda+2,\ v=1$。此时 $\nu_\lambda(2q-p)=1$，而且 $u+v\le2\lambda$。由 (5) 得 $a=0$ 和 $2(\lambda+2)<\lambda$，矛盾。

仍记 $P$ 为不超过 $k$ 的最大二幂。设 $L=\operatorname{lcm}(1,\ldots,k-1)$，取

$$
 g=L_*,\qquad W=L/L_*,\qquad p=q+W.
$$

由于 $L_*$ 包含 $P$，$W$ 为奇数，且 $\lambda\nmid W$。取任意大的偶数 $q$，与 $W$ 互素，并令

$$
 q\equiv W/(\lambda+1)\pmod{\lambda^2}.
$$

这是相容的，例如附加 $q\equiv1\bmod W$ 后用中国剩余定理。于是 $p,q$ 互素且满足所需同余。中心式反解出的两个起点相距 $L/2\ge k$，这里使用 $L\ge(k-1)(k-2)$。

奇素数幂中小于 $k$ 的层以及低于 $P$ 的二进制层均整除间距，$\lambda=k$ 层两边各命中一次。写 $k=P+b$，$0<b<P$。因 $q$ 为偶数且 $P\mid g$，有

$$
 n\equiv(P-b-1)/2\pmod P,\qquad m\equiv P-(b+1)/2\pmod P .
$$

只有 $m$ 段在 $P$ 层有额外命中，故真实系数恰为 $1:2$。

两族都取到了 $g=L_*$，从而旧的 $w^2$ 整除条件自动通过。未声称这些构造也满足全部实数逼近或其他旧判据。

## 4. 任意长度的下一位限制

即使 $k$ 距离最近的素数幂太远，仍可先把整段压到最高层。取任意素数 $\lambda\le k$，令 $e=\lfloor\log_\lambda k\rfloor,\ Q=\lambda^e$。给定 $g$ 模 $2Q$ 的一个剩余类，代表元为 $g_0$。要求中心表示在此类上给出整数起点，取充分大的代表元使起点 $m_0,n_0$ 为正。写

$$
 g=g_0+2Qz,\qquad m=m_0+pQz,\qquad n=n_0+qQz.
$$

对 $x=m_0,n_0$ 分别令 $s=p,q$，定义

$$
 \begin{aligned}
 c_x&=\lfloor(x+k)/Q\rfloor-\lfloor x/Q\rfloor,\qquad b_x=\lfloor x/Q\rfloor,\\
 d_x&=\sum_{i=1}^k\min(e,\nu_\lambda(x+i)),\\
 V_x(Z)&=\prod_{\substack{1\le i\le k\\Q\nmid x+i}}
          \frac{x+i+sQZ}{\lambda^{\nu_\lambda(x+i)}},\\
 R_x(Z)&=\prod_{j=1}^{c_x}(b_x+j+sZ).
 \end{aligned}
$$

这里 $V_x$ 是整系数多项式，模 $\lambda$ 等于非零常数 $V_x(0)$。实际有精确等式

$$
 P_{x+sQz}=\lambda^{d_x}V_x(z)R_x(z).
$$

真实周期系数需满足 $\nu_\lambda(A)+d_{m_0}=\nu_\lambda(B)+d_{n_0}$。这是因为每一段的乘积除以最小公倍数后，$\lambda$ 指数恰好是 $d_x-e$，且前 $e$ 层的读数固定。此条件失败即排除该剩余类。通过后令 $A',B'$ 分别为 $A,B$ 除去全部 $\lambda$ 因子的商。任一碰撞必有

$$
 f(z)=0,\qquad
 f(Z)=A'V_{m_0}(Z)R_{m_0}(Z)-B'V_{n_0}(Z)R_{n_0}(Z).
$$

将 $f$ 模 $\lambda$ 约化，记为 $\bar f$，便只剩两个长度至多 $\lceil k/Q\rceil\le\lambda$ 的连续乘积。这里有三个可以直接应用的限制。

* 若 $\bar f$ 非零，则 $z\bmod\lambda$ 只能取至多 $\deg\bar f$ 个值。若是非零常数，则该剩余类排除。
* 若 $\bar f$ 的根全为单根，则每个允许的剩余类模任意 $\lambda^j$ 均只有一个提升。这是简单根的 Hensel 引理，也可直接对第 $j$ 位用 $f(z+\lambda^j h)\equiv f(z)+\lambda^j h f'(z)\bmod\lambda^{j+1}$ 归纳。特别当 $c_{m_0}=c_{n_0}=1$ 时，若一次项不消失，固定 $g\bmod2Q$ 后所有高位均被强制。高位唯一不保证提升到正整数解。
* 当 $\lambda\nmid pq$，若 $c_{m_0}\ne c_{n_0}$，则 $\bar f$ 一定非零。若 $c_{m_0}=c_{n_0}=c$ 且 $2\le c\le\lambda-2$，那么 $\bar f$ 恒零必有 $p\equiv\pm q\bmod\lambda$。

最后一条的理由如下。恒零要求两个首项相同，两个首一化的乘积也相同。两边的根集分别是 $-(b_x+j)/s$，$1\le j\le c$。减去各自的平均数后，根的平方和为

$$
 \frac{c(c-1)(c+1)}{12s^2}.
$$

在指定范围内 $\lambda\ge5$，分子分母均为单位，故 $p^2\equiv q^2\bmod\lambda$。当 $c=1$ 或 $c=\lambda-1$ 时，根集或其补集只有一个元素，不能沿用此论证。$c=\lambda$ 时甚至可能出现非零多项式在整个剩余类域上取零值。

这一节对任意 $k$ 成立，包含 $Q\nmid g$ 与 $Q\mid g$。它保留了两边被同一高位 $z$ 驱动的关系。与[平移压缩](erdos677-shift-compression.md)第 4 节不同，两个起点的高位不能独立选择。与[偏移逐层检验](erdos677-scale-primes.md)第 3 节相比，这一步先用真实周期系数约去按位置计算的全部低层指数。第 1 节的短余数法在一类线性项消失时给出跨越所有较低位的矛盾。本页未排除所有剩余类，也未运行数值枚举。


## 5. 一次式完全消失时，所有例外余数都落在一条短直线上

沿用第 4 节的 $Q$，要求 $\lambda$ 为奇素数，$\lambda\nmid pq$，$Q\le k<2Q$。固定奇偶合法、$Q\nmid g_0$ 的低位类 $g_0\bmod 2Q$。若 $c_{m_0}=c_{n_0}=1$ 且 $\bar f$ 为零多项式，称为例外类。令

$$
 r_m=p g_0-2Q(b_{m_0}+1),\qquad
 r_n=q g_0-2Q(b_{n_0}+1),\qquad R=2Q-k-1 .
$$

这两个余数与类内代表元的选择无关，且

$$
 \boxed{0<|r_m|,|r_n|\le R,\qquad \lambda Q\mid q r_m-p r_n.}           \tag{6}
$$

确实，若 $x=m_0,n_0$，则 $c_x=1$ 要求 $0\le x\bmod Q\le 2Q-k-1$，因而相应余数 $2(x\bmod Q)-R$ 的绝对值至多为 $R$。两余数的赋值均为 $a=\nu_\lambda(g_0)<e$。由于两个一次式的根相同，有 $q(b_{m_0}+1)\equiv p(b_{n_0}+1)\bmod\lambda$，这给出 (6)。

**共线判据。** 给定整数 $0\le a_0<e$，若

$$
 R^2<\lambda^{a_0+1}Q,
$$

则所有 $a\ge a_0$ 的例外类对应的余数对共线。这包括 $a_0=e-1$，尤其在 $e=1$ 时包括全部低位例外类。

取两对余数 $(r_m,r_n),(r'_m,r'_n)$。由 (6)，$q(r_m r'_n-r'_m r_n)$ 是两个被 $\lambda Q$ 整除的数分别乘 $r'_n,r_n$ 后的差，故行列式被 $\lambda^{a_0+1}Q$ 整除。全部余数奇偶相同，行列式还是偶数。其绝对值至多为 $2R^2$，因此只能为零。这个论证无需事先指定第 1 节的 $u,v$。

若至少有一个例外类，把共同方向约成互素整数对 $(u,v)$。则所有余数对都形如 $(uz,vz)$，其中

$$
 0<|z|\le R/\max(|u|,|v|),\qquad
 \nu_\lambda(z)=a,\qquad
 vp\equiv uq\pmod{\lambda^{e+1-a}} .
$$

由于两余数赋值相同，$\lambda\nmid uv$。每个 $z$ 至多对应一个低位类，因为 $p$ 可逆模 $Q$ 且 $g_0$ 的奇偶性由 $k$ 固定。若 $k$ 为偶数则 $u,v,z$ 必须全奇，若 $k$ 为奇数则 $z$ 必须为偶数。共线仅是必要条件，尚须检验首项系数和真实周期。

### 多个素数的联合计数

取 $\lambda\ge5,\ \lambda\le k\le\lambda(\lambda-2)$，且 $\lambda\nmid pq(p^2-q^2)$。这时 $e=1$。只考察 $\lambda\nmid g$ 的类，设满足真实系数在该素数处的指数等式的例外类有 $E_\lambda$ 个。当 $k\ge2\lambda$，没有一次情形，约定 $E_\lambda=0$。按第 4 节检验的 $g\bmod 2\lambda^2$ 存活类数至多为

$$
 \boxed{k+(\lambda-1)E_\lambda.}                                    \tag{7}
$$

因为 $d_x=c_x$，真实系数在该素数处的指数差决定了 $c_{m_0},c_{n_0}$ 谁大。按固定的一侧记最大值为 $c_*$。在全部奇偶合法的低位类中，该侧起点遍历所有模 $\lambda$ 剩余类，所以 $c_*$ 对允许类求和至多为 $k$，每个位置最多贡献一次。非例外类的约化多项式必非零，因为 $c_*\le\lambda-2$ 且 $p^2\not\equiv q^2\bmod\lambda$，至多留下 $c_*$ 个提升。例外类中 $c_*=1$，改为计入全部 $\lambda$ 个提升，即得 (7)。

对任何满足上述条件的不同素数组 $\Sigma$，同时要求 $\gcd(g,\prod_{\lambda\in\Sigma}\lambda)=1$。由固定奇偶性和中国剩余定理，所有检验后的 $g$ 在模 $2\prod_{\lambda\in\Sigma}\lambda^2$ 下至多剩下

$$
 \prod_{\lambda\in\Sigma}\min\big(\lambda(\lambda-1),\ k+(\lambda-1)E_\lambda\big)
$$

个类。这只是一种计数上界，余下的类还须对应同一整除上界 $G$ 的因子，并满足全部原条件。

## 6. 素数长度的精确方向计数，以及升到素数幂后的差别

这里固定 $k=Q=\lambda^e$，$\lambda$ 为奇素数，$e\ge1$，$\lambda\nmid ABq$，$A<B$，要求 $Ap\equiv Bq\bmod\lambda$。记 $\rho=p/q\bmod\lambda Q$。定义

$$
 \delta_x=(x\bmod Q)-(Q-1)/2,\qquad H_x=\lfloor x/Q\rfloor+1.
$$

于是 $pg/2=QH_m+\delta_m$，$qg/2=QH_n+\delta_n$。由整块压缩，任何碰撞均满足 $A H_m\equiv B H_n\bmod\lambda$，从而

$$
 \boxed{q\delta_m\equiv p\delta_n\pmod{\lambda Q},\qquad
         |\delta_m|,|\delta_n|\le (Q-1)/2.}                           \tag{8}
$$

若 $\lambda^2\nmid Ap-Bq$，则由 (3) 得 $Q\nmid g$，故两余数均非零且赋值同为 $a=\nu_\lambda(g)<e$。

### 6.1 素数长度至多留下一半的非平凡提升

先令 $e=1$。固定 $\rho\equiv B/A\bmod\lambda$，只看 $\lambda-1$ 个满足 $A\rho\not\equiv B\bmod\lambda^2$ 的提升。碰撞要求 $\lambda\nmid g$。设 $r=(\lambda-1)/2$，把两个余数同时变号后可写成 $(s,t)$，其中 $1\le t\le r$，$0<|s|\le r$。给定 $t$，$s$ 必为 $Bt/A\bmod\lambda$ 的居中代表元，且

$$
 \rho\equiv s/t\pmod{\lambda^2}.
$$

所以每个 $t$ 至多给一个提升。当 $t=Az,\ s=Bz,\ 1\le z\le\lfloor r/B\rfloor$ 时，给出的都是已经略去的平凡提升。故通过 (8) 的非平凡提升数至多为

$$
 \boxed{\frac{\lambda-1}{2}-\left\lfloor\frac{\lambda-1}{2B}\right\rfloor.}     \tag{9}
$$

还可精确计数。因为 $|s t'-s't|\le 2r^2<\lambda^2$，不同的有理数 $s/t$ 模 $\lambda^2$ 也不同。每个分数约成最简后仍在上述范围内。因此只需计入 $\gcd(s,t)=1$ 且 $\lambda^2\nmid As-Bt$ 的数对。

当 $A=1,B=2$ 时，写 $\rho\equiv2+\lambda d\bmod\lambda^2$，$d\ne0\bmod\lambda$。若 $t<\lambda/4$，则 $s=2t$，只给平凡提升。其余情形 $s=2t-\lambda$，所以 (8) 要求且只要求

$$
 \boxed{\lambda/4<t<\lambda/2,\qquad d t\equiv-1\pmod\lambda.}          \tag{10}
$$

不同的 $t$ 给出不同的 $d$。恰有 $r-\lfloor r/2\rfloor=\lfloor(\lambda+1)/4\rfloor$ 个非平凡提升通过这个必要条件。这里计数的是可满足的中心余数同余，未断言任一提升存在碰撞。

### 6.2 素数幂的倒数第二层与一般低层

若 $a=e-1$，约去两余数的公因子 $\lambda^{e-1}$ 后，(8) 直接化为第 6.1 节的检验。因而在所有满足 $\lambda\parallel Ap-Bq$ 的 $(\lambda-1)\lambda^{e-1}$ 个模 $\lambda^{e+1}$ 提升中，允许 **这一层** 的数量至多为 (9) 乘 $\lambda^{e-1}$。当 $A=1,B=2$ 时，这一层的余数条件恰允许 $\lfloor(\lambda+1)/4\rfloor\lambda^{e-1}$ 个提升。

对其他 $a<e$，令 $D=\lambda^{e-a}$。将两余数同时除以 $\lambda^a$，问题变成

$$
 \exists s,t\in\mathbb Z,\qquad
 |s|,|t|<D/2,\quad \lambda\nmid st,\quad s\equiv \rho t\pmod{\lambda D}.       \tag{11}
$$

当 $D\ge4\lambda$，有一个不同的精确结论。**(11) 无解当且仅当**存在 $\sigma\in\{1,-1\}$ 使

$$
 \boxed{\rho\equiv\sigma\pmod D,\qquad \rho\not\equiv\sigma\pmod{\lambda D}.}   \tag{12}
$$

为证明这一点，先看 (12) 成立的情形。$D\mid s-\sigma t$ 且 $|s-\sigma t|<D$，故 $s=\sigma t$。因 $t$ 可逆，这违背 (12)。

反过来，先放宽 $\lambda\nmid st$ 的要求。对 $0\le i,j\le(D-1)/2$，共有 $((D+1)/2)^2>\lambda D$ 个数对。比较 $i-\rho j\bmod\lambda D$，由抽屉原理可得非零差对 $(s,t)$ 满足大小和同余条件。因 $\rho$ 可逆，两个坐标均非零。选 $\max(|s|,|t|)$ 最小的一对。若已是单位对则完成。否则写

$$
 (s,t)=\lambda^h(u,v),\qquad h\ge1,\qquad \lambda\nmid uv,\qquad
 M=\lambda D/\lambda^h.
$$

两坐标赋值相同是因为 $\rho$ 可逆。最小性保证 $\gcd(u,v)=1$，否则可以约去公共的单位因子。又 $u-\rho v=M c$，其中 $\lambda\nmid c$，否则原对还可同除以 $\lambda$。

寻找满足 $u y-v x=M$ 和 $c y\equiv1\bmod\lambda^h$ 的整数对 $(x,y)$。这两条等价于先指定 $y$ 模 $|v|$ 及模 $\lambda^h$ 的两个相容剩余类，再取 $x=(uy-M)/v$。于是

$$
 v(x-\rho y)=M(cy-1),\qquad \lambda D\mid x-\rho y,\qquad \lambda\nmid xy.
$$

这些解沿直线的步长向量可取 $\lambda^h(u,v)$。记 $T=|u|+|v|$，在直线上取实数点 $(-\operatorname{sgn}(v) M/T,\operatorname{sgn}(u) M/T)$，将步数四舍五入，总有一对整数解满足

$$
 \max(|x|,|y|)\le \frac MT+\frac{\lambda^h}2\max(|u|,|v|)
 <\frac MT+\frac D4 .
$$

当 $h\ge2$ 或 $T\ge4$ 时，$M/T\le D/4$，已经得到 (11)。只剩 $h=1,\ M=D,\ T\le3$。

* 若 $T=3$ 且 $|u|=2$，则 $|v|=1$。选 $D/4<\operatorname{sgn}(u)y<D/2$，因为区间长度 $D/4>\lambda$ 而 $y$ 的步长恰为 $\lambda$，总能选到。此时 $|x|=|uy-D|<D/2$。若 $|v|=2$，则改选 $D/4<-\operatorname{sgn}(v)x<D/2$，同理。
* 若 $T=2$，则 $u,v$ 都是 $\pm1$。由 $u-\rho v=D c,\ \lambda\nmid c$ 得 (12)。

证毕。这里 $D$ 是奇数，故 $D\ge4\lambda$ 时严格大于 $4\lambda$。

因此对 $\lambda\ge5,\ e\ge2$ 的素数幂，取 $a=0$ 时，全部模 $\lambda Q$ 的单位方向中只有 $2(\lambda-1)$ 个在 (11) 失败。即便是这些例外方向，改取 $a=e-1$，也可由 $\rho\equiv\pm1\bmod\lambda^2$ 使 (11) 成立。允许尺度指数改变后，(8) 单独无法再排除任何单位方向。对 $A=1,B=2$，因为 $2\not\equiv\pm1\bmod\lambda$，固定 $a=0$ 就已经允许全部 $Q$ 个 $\rho\equiv2\bmod\lambda$ 的提升。若 $\lambda=3$，上述分类在 $D\ge27$ 时适用，未用它判定 $D=9$。

### 6.3 真实起点覆盖每个提升

固定 $A=1,\ B=2,\ \lambda\ge5$，对任意 $e\ge1$ 和任意 $d\bmod Q$，指定 $\rho\equiv2+\lambda d\bmod\lambda Q$。以下构造同时保留真实系数和这个提升。若 (11) 在 $a=0$ 有解，还能使实际余数为任一指定解 $(s,t)$，并令整块压缩的相对单位检验在该素数上通过。

令 $L=\operatorname{lcm}(1,\ldots,Q-1)$，取

$$
 W=L/L_*,\qquad g=L_*/\lambda^{e-1},\qquad
 \widetilde L=gW=L/\lambda^{e-1}.
$$

因 $Q$ 为奇数且 $\lambda\ge5$，正偏移包含 $2\lambda^{e-1}$，故 $L_*$ 与 $L$ 的 $\lambda$ 指数都等于 $e-1$。它们也都包含不超过 $Q$ 的最大二幂 $P$。于是 $W$ 为奇数，$\lambda\nmid gW$，且 $P\mid g$。

取 $0<|t|<Q/2,\ \lambda\nmid t$。若只要求方向出现，可任取这样的 $t$。若要满足 (8)，取 (11) 中的 $t$。选充分大的正奇数 $C$ 满足

$$
 C\widetilde L/2\equiv(\rho-1)(t+Q)\pmod{\lambda Q}.
$$

这可行，因为 $\widetilde L/2$ 是单位，且 $\lambda\nmid C$。再取任意大的偶数 $q$，使

$$
 q\equiv C W/(\rho-1)\pmod{\lambda Q},\qquad
 q\equiv1\pmod{CW},\qquad p=q+CW.
$$

由中国剩余定理，这些条件相容。$p,q$ 互素，$p/q\equiv\rho\bmod\lambda Q$，且 $qg/2\equiv t+Q\bmod\lambda Q$。起点由中心式反解，取 $C,q$ 充分大就有 $m-n=C\widetilde L/2\ge k,\ n\ge0$。

同第 3.2 节，除了最高二幂 $P$ 和 $\lambda$ 的幂以外，不超过 $Q$ 的所有素数幂都整除间距。$\lambda$ 的各层因长度为 $Q$，两段命中数相同。由于 $q$ 偶、$P\mid g$ 且间距模 $P$ 为 $P/2$，在最高二进制层只有 $m$ 段多命中一次。由此得到真实系数 $1:2$。

若 $(s,t)$ 满足 (11)，则 $pg/2\equiv \rho(t+Q)\equiv s+2Q\bmod\lambda Q$。故实际余数为 $\delta_m=s,\ \delta_n=t$，且 $H_m\equiv2,\ H_n\equiv1\bmod\lambda$。两段各自唯一的 $Q$ 倍数为 $QH_m,QH_n$，所以它们的最小公倍数在 $\lambda$ 处的指数同为 $e$，并且 $H_m/(2H_n)\in1+\lambda\mathbb Z_{(\lambda)}$。

这说明 (10) 的精确计数能由真实区间实现。在 $e\ge2$ 时，所有指定提升都能同时通过这一素数的真实命中、最小公倍数指数和一位相对单位检验。要得到进一步矛盾，需保留更高位信息，或把同一尺度在其他素数处的条件合并。构造没有保证乘积等式或其他素数处的最小公倍数指数相等。
