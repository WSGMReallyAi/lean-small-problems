# Erdős 677 的本原多项式、整块分解与外部素数

接[固定模数](erdos677-joint-pin.md)、[跨素数尺度](erdos677-linked-scales.md)和[逐位提升](erdos677-next-unit.md)。§2 中用于单根提升的系数存在式 linearTail 已由 [RayTailScale](../LeanSmallProblems/Erdos677/RayTailScale.lean) 证明，见[统一推导](erdos677-unified.md)。指定指数和更强逐项界、其余交叉推论仍按纸笔证明阅读。用到的 Lean 接口分别见 [RayScaledPoly](../LeanSmallProblems/Erdos677/RayScaledPoly.lean)、[RaySplit](../LeanSmallProblems/Erdos677/RaySplit.lean)、[RayBranches](../LeanSmallProblems/Erdos677/RayBranches.lean)。

核心结论是，在 $k\ge4$ 时，本原多项式在原联合模数上自动通过。可继续利用的信息有两类。一类是同一素数的更高精度，另一类是原模数之外的素数。§3 给出前者的统一提升，§4–5 说明两类外部素数如何与之结合。

## 1. 固定数据与碰撞假设

令 $k\ge3$，$A,B,p,q$ 为正整数，$p>q$，$h=\lfloor k/2\rfloor$，$\epsilon=k-2h$。记

$$
\begin{gathered}
 \tau_i=k+1-2i\quad(1\le i\le h),\qquad
 L_*=\operatorname{lcm}_i\tau_i,\quad L_k=\operatorname{lcm}(1,\ldots,k),\quad
 c_i=L_*/\tau_i,\quad H_*=\sum_i c_i^2,\\
 \alpha=Ap^\epsilon,\quad\beta=Bq^\epsilon,\quad
 \Delta=\beta-\alpha>0,\quad r=\gcd(\Delta,\alpha(p^2-q^2)),\\
 J_j=(\beta q^{2j}-\alpha p^{2j})/r,\qquad J=J_0,\quad\gamma=J_1 .
\end{gathered}
$$

各 $J_j$ 都是整数，因为 $p^2-q^2\mid p^{2j}-q^{2j}$。下文用 $G=\texttt{spanCap}(k,A,B,p,q)$。具体地，先检验

$$
 F_*=\gcd(\operatorname{lcm}(p-q,p+q),(AB)^k),\qquad ABF_*\mid 2L_k,
 \qquad AB\mid(1+\epsilon)L_k.
$$

这两个整除对下文真实区间的约分系数和中心方向成立，见 [RayUnitCap](../LeanSmallProblems/Erdos677/RayUnitCap.lean) 的 `span_static` 和 [RayBudget](../LeanSmallProblems/Erdos677/RayBudget.lean) 的 `budget_share`。令

$$
 C'=\gcd\left(L_*,\frac{(1+\epsilon)L_k}{AB},\frac{2L_k}{ABF_*}\right),\quad
 W=\frac G{\gcd(G,L_*)},\quad M=\frac{L_*}{\gcd(G,L_*)},\quad N=W^2 .
$$

由 `unitCap_spec` 及其构造，$G$ 为 $C'$ 乘一个与 $(L_*/C')AB$ 互素的正整数，故 $\gcd(G,L_*)=C'$。直接对这组固定数据有

$$
 \gcd(J,N^2)=N\gcd(H_*,N),\qquad N\mid J,\qquad
 K=M^2J/N,\qquad \delta=\gcd(K,N)=\gcd(H_*,N).
$$

最后一个等式可从第一个等式约去 $N$，再用 $\gcd(M,N)=1$。这些事实都无需先有碰撞。

任取可用 $D$，即 $D$ 为正的无平方因子整数，$D\mid c_i c_j$ 对每个 $i\ne j$ 成立，且 $\gcd(D,KM)=1$。选 $a_0K+b_0 ND^2=\delta$，记

$$
 S=(N/\delta)D^2,\qquad R=a_0\gamma H_*/\delta.
$$

这里 $S$ 包括 $D^2$，和 Lean 中的 `jointMod` 一致。定义

$$
 \mathcal P(X)=\beta\prod_i(q^2G^2-\tau_i^2X)
              -\alpha\prod_i(p^2G^2-\tau_i^2X),\qquad
 P=\mathcal P/\operatorname{cont}(\mathcal P),
$$

其中内容取各系数的正最大公因数。$\mathcal P$ 的最高系数为 $(-1)^h\Delta\prod_i\tau_i^2\ne0$。

**碰撞的额外要求。** 写 $P_z=\prod_{j=1}^k(z+j)$，$M_z=\operatorname{lcm}_{1\le j\le k}(z+j)$。若 $m\ge n+k$，$n\ge0$，约分系数 $A:B=(P_n/M_n):(P_m/M_m)$，且

$$
 2m+k+1=pg,\quad 2n+k+1=qg,\quad M_m=M_n,
$$

则由 `span_necessary`、`scaledPoly_spec` 和 `joint_splits`，$g\mid G$，置 $t=G/g$、$x=t^2$，有 $P(x)=0$、$P(0)\ne0$，且每个可用 $D$ 都满足

$$
 S\mid x(x-R),\qquad S=ab,\quad \gcd(a,b)=1,\quad
 a\mid x,\quad b\mid x-R,\quad \gcd(b,x)=1.                    \tag{1}
$$

实际分解唯一，$a=\gcd(S,x)$，$b=S/a$。固定数据本身不保证 $g\mid G$，也不保证在任意预选尺度上真实系数就是 $A:B$。

## 2. 同模数检验的精确退化

**命题。** 只用 §1 的固定数据，对每个可用 $D$ 有

$$
 \boxed{P(X)\equiv \operatorname{lc}(P)X^{h-1}(X-R)\pmod S,\qquad
        \gcd(\operatorname{lc}(P),S)=1.}                       \tag{2}
$$

这里是逐系数同余。写 $P(X)=\sum_{j=0}^h p_{h-j}X^{h-j}$，还有

$$
 S^{j-1}\mid p_{h-j}\qquad(2\le j\le h).                      \tag{3}
$$

**证明。** 令 $e_j$ 为 $c_1^2,\ldots,c_h^2$ 的第 $j$ 个初等对称式，$e_0=1$。由 $MG=W L_*$ 直接展开

$$
 M^{2h}\mathcal P(X)=r\Big(\prod_i\tau_i^2\Big) F(X),\qquad
 F(X)=\sum_{j=0}^h(-M^2X)^{h-j} N^j e_j J_j.
$$

令 $Q(X)=F(X)/(N\delta)$。由 $\delta\mid K$ 和 $\gcd(\delta,M)=1$ 有 $\delta\mid J/N$。又 $\delta\mid H_*$、$\delta\mid N$，因此 $Q$ 为整系数多项式。每个素因子 $\ell\mid D$ 至多有一个 $c_i$ 不被它整除，$D$ 无平方因子，故 $D^{2(j-1)}\mid e_j$ 对 $j\ge2$ 成立。于是 $Q$ 中第 $j$ 项系数含因子

$$
 \frac{N^{j-1}}{\delta}D^{2(j-1)}=S^{j-1}\delta^{j-2}.
$$

模 $S$ 剩下前两项

$$
 Q(X)\equiv (-M^2X)^{h-1}\left(-\frac K\delta X+\frac{\gamma H_*}\delta\right).
$$

$M$ 和 $K/\delta$ 与 $S$ 都互素。贝祖等式给出 $a_0(K/\delta)\equiv1\pmod S$。特别地 $Q$ 的最高系数是模 $S$ 的单位，故其内容与 $S$ 互素。$Q$ 与 $\mathcal P$ 相差正有理常数，取本原部分都得到 $P$。约去 $Q$ 的内容即证 (2) 和 (3)。

当 $k\ge4$ 时 $h\ge2$，已有 $S\mid x(x-R)$ 就有 $S\mid P(x)$。特别地 $P(0),P(R)$ 都被 $S$ 整除，在 [RayBranches](../LeanSmallProblems/Erdos677/RayBranches.lean) 的同模数多项式族中加入 $P$ 不改变两侧的最大约数。$k=3$ 时 $h=1$，(2) 只留下 $X-R$，不能作上述推断。

## 3. 整块的更高精度

给定 (1) 的分解。若 $a\mid x$，则 (3) 连同前两项给出

$$
 a^{h-1}\mid P(x),\qquad P(aY)/a^{h-1}\in\mathbb Z[Y].
$$

所以零分支在这个精度内自动通过。进一步检查可对约去该因子后的多项式进行。单位分支不同。由 (2) 和 $\gcd(b,R)=1$，

$$
 P'(R)\equiv \operatorname{lc}(P)R^{h-1}\pmod b
$$

是单位。因此从 $y_1=R\bmod b$ 开始，对任意 $j\ge1$，有唯一 $y_j\bmod b^j$ 满足 $y_j\equiv R\pmod b$ 且 $P(y_j)\equiv0\pmod{b^j}$。若 $b>1$，由

$$
 y_{j+1}=y_j+b^j z,\qquad
 z\equiv-\frac{P(y_j)}{b^j}P'(y_j)^{-1}\pmod b                \tag{4}
$$

逐位构造。代入多项式时二阶及更高项都被 $b^{j+1}$ 整除，所以 $b$ 为合数时也成立。模 $1$ 的条件直接略去。真整数根必须在每一位上满足 $x\equiv y_j\pmod{b^j}$。

无需先知道分解即可利用一部分。固定 $T\mid t$ 及一族已知必须在 $x$ 处模 $S$ 消失的整系数多项式，设 $Z$ 和 $U$ 分别为 `zeroSide` 和 `unitSide`。由 `rootSplit.family_iff`、`rootSplit.cover`，对于同一候选 $t\mid G$ 必有

$$
 \operatorname{lcm}(Z,U)=S,\qquad b_0'=S/U\mid a,\qquad b_1'=S/Z\mid b .
$$

要求 $t\mid G$ 时，前一等式只作为必要条件。若只保留 $T\mid t$ 和 $a\mid G^2$，则 [local_square_iff](../LeanSmallProblems/Erdos677/RayLocalSquare.lean) 证明它对局部平方问题为充要条件。若不成立，整组排除。成立时 $b_0',b_1'$ 互素，且 $b_1'\mid U$ 与 $R$ 互素，因为 $U$ 是与 $R$ 互素的约数的最小公倍数。于是可用 $b_1'$ 替代 (4) 的 $b$。任意高度必满足

$$
 x\equiv0\pmod{b_0'},\qquad x\equiv y_j\pmod{(b_1')^j}.       \tag{5}
$$

若另有 $x\equiv z\pmod L$ 且 $\gcd(L,S)=1$，三个条件确定一个模 $L b_0'(b_1')^j$ 的类。只要这个模数大于已知上界 $0<x\le U_x$，就至多有一个整数候选。取该类的最小正代表，若超过 $U_x$ 或不为平方或平方根不整除 $G$，则整组无解。通过这些检验仍须验证其余条件。

## 4. 偶长的不相容族与外部命中

沿用[跨素数尺度 §2–4](erdos677-linked-scales.md) 的两种构造。$k=3P_2/2$，$P_2=2^d$ 为充分大的二幂，$A=1,B=2$，$\nu_2(p-q)=d$，$\nu_2(p+q)=1$。于是 $L_k=P_2 L_*$，$F_*=P_2$，$C'=L_*$，$J=1$。由 $N\mid J$ 知 $W=1$，所以 $G=L_*$，$K=N=M=1$，$S=D^2$。这些结论由固定数据直接给出。

每个 $\tau_i$ 都整除 $G$，且 $\Delta=1$，故约去 $\prod_i\tau_i^2$ 后最高系数已是 $\pm1$。本原多项式恰为

$$
 P(X)=2\prod_i(q^2 c_i^2-X)-\prod_i(p^2 c_i^2-X).
$$

原构造每个真子族的见证 $g_j\mid G$ 均有 $D\mid G/g_j$ 对所有可用 $D$ 成立。确实，$D$ 的各素因子都整除 $G$，而组成 $g_j$ 的每个素数 $v$ 都有两个偏移 $v^{h_0-1},3v^{h_0-1}$ 同时达到该素数最高层，其中 $h_0$ 为原构造的指标总数。因此 $v\nmid D$。此时 $a=S=D^2$，由 (3) 及 §3，这些见证甚至同时通过 $P((G/g_j)^2)\equiv0\pmod{D^{2(h-1)}}$。若 $T$ 和附加多项式族都对某个见证成立，把 $P$ 加入同模数检验不会使它失败。

再看任一指定的奇素数幂 $Q_i=r_i^{d_i}\mid p-q$，$r_i>k$，$\gcd(p,q)=1$。则 $r_i\nmid Gq$，在这个外部模数上

$$
 P(X)\equiv\prod_j(q^2c_j^2-X)\pmod{Q_i}.
$$

这些根模 $r_i$ 互异。若两个正奇偏移模 $r_i$ 相等或互为相反数，则其差或和被 $r_i$ 整除。不同偏移的差的绝对值在 $0$ 和 $r_i$ 之间，和是小于 $2r_i$ 的正偶数，均不可能。因此乘积被 $Q_i$ 整除时必由一项承担整个素数幂。对任意 $gt=G$ 得到

$$
 Q_i\mid P(t^2)
 \quad\Longleftrightarrow\quad
 qg\equiv\pm\tau_j\pmod{Q_i}\ \text{对某个 }j
 \quad\Longleftrightarrow\quad Q_i\mid M_n,                     \tag{6}
$$

最后一步要求 $n=(qg-k-1)/2$ 为非负整数。中间一步利用 $g,G,q,\tau_j$ 都是单位，且正负两因子不能同时被 $r_i$ 整除。由此原文任意大的最小不相容族也能用**同一个本原多项式在不同模数上的取值**表示。任一真子族都有真实区间满足它和全部原联合平方同余，连分数子族还满足平方上界，全族却没有共同的 $g\mid G$。这不与固定 $S$ 的有限见证定理冲突，(6) 中的模数位于 $S$ 之外。

## 5. 奇素数幂长度的非平凡方向

设 $k=Q=\lambda^e$，$\lambda\ge5$ 为素数，$e\ge1$，$A=1,B=2$，$q<p<2q$，$\lambda\nmid pq$，仍假设 §1 的静态整除成立。固定[逐位提升 §3](erdos677-next-unit.md) 的非平凡方向

$$
 \lambda/4<u<\lambda/2,\quad u\in\mathbb Z,\qquad
 \rho=p/q\equiv 2-\lambda/u\pmod{\lambda^2}.
$$

这里 $u$ 是该文的短余数，和互补因子 $t=G/g$ 分开。以下计算在 $\mathbb Z_{(\lambda)}$ 中进行，$\nu=\nu_\lambda$。

### 5.1 静态尺度和本原内容

$F_*$ 为二幂，$\nu(L_k)=e$，正偏移为 $2,4,\ldots,Q-1$，故 $\nu(C')=\nu(L_*)=e-1$。又 $\nu(2q-p)=1$，$\lambda\nmid p(p^2-q^2)$，故 $\nu(J)=1$。由 $W^2\mid J$ 知 $\lambda\nmid W$，所以

$$
 \nu(G)=e-1,\qquad c=G/\lambda^{e-1}\text{ 为单位},\qquad \lambda\nmid S.
$$

最后一项还用到了两个不同的合法偏移 $2\lambda^{e-1},4\lambda^{e-1}$，它们的偏移商都是单位，故 $\lambda\nmid D$。在此没有假定任何尺度已经实现碰撞。

置 $h=(Q-1)/2$，$s_0=(\lambda-1)/2$。有精确内容公式

$$
 \nu(\operatorname{cont}(\mathcal P))=1+2\sum_{i=1}^h\nu(2i)
            =\nu(Q!)-(e-1).                                      \tag{7}
$$

先在局部环中约去各 $(2i)^2$。由于 $G/(2i)$ 在该环内，得到

$$
 2q\prod_{i=1}^h\left(q^2(G/(2i))^2-X\right)
 -p\prod_{i=1}^h\left(p^2(G/(2i))^2-X\right).
$$

模 $\lambda$ 时，除 $i=\lambda^{e-1}j$、$1\le j\le s_0$ 外都只剩 $-X$。其余位置的非零常数构成全部非零平方，各出现一次，乘以 $(p/q)^2$ 后仍然如此。又 $2q\equiv p$，所以两个加权积之差逐系数为零。最高系数 $(-1)^h(2q-p)$ 赋值恰为一，得到首个等号。对 $1\le j\le e$，有 $\lfloor h/\lambda^j\rfloor=(\lambda^{e-j}-1)/2$，按层相加得到第二个等号。

### 5.2 全部单位平方中恰有一个根

**结论。** 在模 $\lambda$ 的全部非零平方中，$P$ 恰有一个根

$$
 X_u=\left(\frac{qc}{2u}\right)^2\pmod\lambda .                 \tag{8}
$$

若 $e=1$，所有 $t\mid G$ 的平方都是单位。若 $e>1$，对于 $gt=G$，此处覆盖 $\nu(g)=e-1$ 的全部候选，暂不涉及 $\nu(g)<e-1$。

**证明。** 每个非零平方都唯一表示为 $X_v=(qc/(2v))^2\bmod\lambda$，$1\le v\le s_0$。写

$$
 \eta_v=\begin{cases}0&4v<\lambda,\\1&4v>\lambda,\end{cases}
 \quad s_v=2v-\eta_v\lambda,\quad C_v=(\rho v-s_v)/\lambda,\quad
 r_n=h+\lambda^{e-1}v,\quad r_m=h+\lambda^{e-1}s_v .
$$

由于 $|s_v|\le s_0$，$r_m,r_n$ 落在 $[0,Q-1]$ 中。以 $Y$ 为变量，令

$$
\begin{aligned}
 E_r(Y)&=\prod_{i=1}^{r}(1+QY/i)\prod_{i=r+1}^{Q-1}(1+Q(Y-1)/i),\\
 F_v(Y)&=(\rho Y+C_v)E_{r_m}(\rho Y+C_v)-2Y E_{r_n}(Y),\\
 g_v(Y)&=2\lambda^{e-1}(v+\lambda Y)/q,\qquad
 X_v(Y)=(G/g_v(Y))^2 .
\end{aligned}
$$

此时 $X_v(0)=X_v$。对形式起点 $z=Q(Y-1)+r$，直接配对给出 $P_z=Q!\,Y E_r(Y)$。取 $n=Q(Y-1)+r_n$、$m=Q(\rho Y+C_v-1)+r_m$，中心分别为 $qg_v(Y),pg_v(Y)$。奇长区间中间单项为中心的一半，其余各对等于中心平方减偏移平方后除以 $4$。因此在有理函数域中有恒等式

$$
 P(X_v(Y))=\omega_v(Y)F_v(Y),\qquad
 \omega_v(Y)=\frac{-2^Q Q!\,G^{Q-1}}
 {\operatorname{cont}(\mathcal P)\,g_v(Y)^Q}.                    \tag{9}
$$

负号来自 $\mathcal P$ 中先取 $B$ 侧。这里并不要求这些形式起点都是真实区间。由 (7)，对任意 $Y\in\mathbb Z_{(\lambda)}$，$\omega_v(Y)$ 是单位，且模 $\lambda$ 恒定。各 $E_r\equiv1\pmod\lambda$，故

$$
 F_v(0)\equiv C_v\equiv\eta_v-v/u\pmod\lambda .
$$

当 $\eta_v=0$ 时不为零，当 $\eta_v=1$ 时恰在 $v=u$ 为零。这就证明了 (8)。

### 5.3 单根判据和全部提升

写 $H_j=\sum_{i=1}^j1/i$，令

$$
 D_u=-1/u+2(H_{s_0+2u-\lambda}-H_{s_0+u})\pmod\lambda .
$$

则 $P'(X_u)\ne0\pmod\lambda$ 当且仅当 $D_u\ne0$。为证此式，在 $E_r$ 中模 $\lambda^2$ 只需保留 $i=\lambda^{e-1}j$ 的一次项。由于 $\sum_{j=1}^{\lambda-1}1/j=0$ 于 $\mathbb F_\lambda$，得到

$$
 E_r(Y)\equiv1+\lambda H_{\lfloor r/\lambda^{e-1}\rfloor}\pmod{\lambda^2}.
$$

代入 $v=u$，$C_u\equiv0\pmod\lambda$，且两个下标的最高位分别为 $s_0+2u-\lambda,s_0+u$，从而

$$
 F_u(Y)\equiv C_u+\lambda D_u Y\pmod{\lambda^2}.
$$

取 $Y=1,0$ 作差。由 (9) 及 $X_u(1)-X_u(0)\equiv-2\lambda X_u/u\pmod{\lambda^2}$，

$$
 -\frac{2X_u}{u}P'(X_u)\equiv\omega_u(0)D_u\pmod\lambda.
$$

因此原文对 $D_u$ 的例外数界直接给出单根结论。对 $\lfloor(\lambda+1)/4\rfloor$ 个通过首位检验的非平凡方向类，至多 $O(\lambda^{2/3})$ 个类在非零平方中的唯一根是重根。若 $D_u=0$ 且 $\nu(C_u)=1$，由上式及 (9) 得 $P(X_u)\not\equiv0\pmod{\lambda^2}$，这时整类都不能提升到第二位。

若 $D_u\ne0$，从 $z_1=X_u\bmod\lambda$ 开始，用 (4) 中 $b=\lambda$、$y_j=z_j$ 的递推，得到每个 $j\ge1$ 下 $P$ 在单位平方中的唯一根 $z_j\bmod\lambda^j$。确实每次唯一提升出的类仍为平方，因为初始平方根是单位，$\lambda$ 为奇素数，平方映射在该根处导数可逆。它和原文的 $Y$ 提升完全对应。对不同的 $Y,Y'$，

$$
 \nu(X_u(Y)-X_u(Y'))=1+\nu(Y-Y')
$$

由两平方作差和 $2u\not\equiv0$ 直接得到。因此 $Y\bmod\lambda^{j-1}$ 与 $X\equiv X_u\bmod\lambda$ 的全部模 $\lambda^j$ 提升双射，(9) 又保留零点精度。正反两种平方根在 $X$ 上只给一个类。

最后，限定 $\nu(g)=e-1$ 且 $D_u\ne0$。因为 $\lambda\nmid S$，故在 §3 式 (5) 中取 $L=\lambda^j$、$z=z_j$ 即可合并。若单位分支另提升到第 $d$ 位，则判定至多一个候选的门槛为

$$
 \lambda^j b_0'(b_1')^d>U_x .
$$

这是一条依赖方向和剩余类的排除或唯一性判据。它没有证明留下的代表必失败，也没有把 $e>1$ 的其他尺度层或一般方向都归入 (8)。原猜想仍未证明。
