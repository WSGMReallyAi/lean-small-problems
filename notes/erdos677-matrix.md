# Erdős 677 从任意因子到整张矩阵

延续[任意因子](erdos677-factors.md)与[互素矩阵](erdos677-packets.md)。这里的联合分布首先指一组整数能否同时实现。第 6 节另给出对数权重的极限。**没有证明一般的 Erdős 677**。下文标明哪些推论还依赖纸笔论证。

## 1. 任意位置、任意素数幂层、任意观测同时取值（Lean）

给定正整数 $N$，任意位置集 $Z$，每格的容量 $c_z\in\mathbb N$（0 表示不限），任意指标集 $\mathcal A$ 和权 $w_{\alpha z}\in\mathbb N$。求两两互素的正整数 $u_z\mid c_z$，满足

$$
\prod_z u_z=N,\qquad
\prod_z\gcd(u_z,w_{\alpha z})=b_\alpha\quad(\alpha\in\mathcal A).
$$

**联合充要条件**为每个 $b_\alpha\mid N$，并且

$$
\boxed{\forall p\mid N\text{ 素数},\quad Q=p^{v_p(N)},\quad
\exists z\in Z,\quad Q\mid c_z,\qquad
\forall\alpha,\quad\gcd(Q,b_\alpha)=\gcd(Q,w_{\alpha z}).}
\tag{1}
$$

一个 $Q$ 必须整体落在一格。读数在该素数上的指数恰为 $\min(v_p(N),v_p(w_{\alpha z}))$，约定 $v_p(0)=+\infty$。反过来每个 $Q$ 选一个合格位置，逐格乘起来即可。关键在于位置的存在量词在所有观测之前。所有非平凡位置至多 $\omega(N)$ 个，空支撑对应 $N=1$。见 [Distribution](../LeanSmallProblems/Erdos677/Distribution.lean) 的 joint_iff 和 [Factors](../LeanSmallProblems/Erdos677/Factors.lean) 的 Fits.support_bound。

* 在集合内取权 0、外取 1 就读出子集乘积。用 $p^a$ 就能截取特定层。所有行、列、矩形、曲线、重叠区域乃至任意维切片可以同时指定。若每个方向给一个分区，则 $Q$ 在每个分区必须恰选一块，所有选中块的交集还须含有容纳 $Q$ 的位置。例如两行两列只在对角两格容纳 $p$，要求总量 $p$ 全在第一行且全在第二列，各自可行，合起来矛盾。
* 有限格集 $S$ 上不指定观测时，可实现的总量恰为 $K(S)=\operatorname{lcm}_{z\in S}c_z$ 的正因子。即使各部分的最大值分别可达，重复使用同一素数仍会冲突。若容量本身两两互素且取满总量，则唯一实现为每格取满。
* 更一般的非负整数指数 $\lambda_{\alpha z}$ 可直接读 $\prod u_z^{\lambda_{\alpha z}}$。此时改为要求目标为正、无 $N$ 外的素因子，并在同一位置满足 $v_p(b_\alpha)=v_p(N)\lambda_{\alpha z}$。这条纸笔推论也可和 (1) 混用。若需要概率分布，须另指定选位概率。例如位置有限时，在所有实现上等概率取样等价于各 $Q$ 在其可选位置上独立均匀选取，因为选择与实现一一对应。原问题没有随机性假设。

**连总量也不指定。** 若只问给定的全部截断读数能否由某个有限整数总量实现，先要求所有目标均为正且有共同的正整数倍。令 $N_0$ 为其最小公倍数，空族取 1。只需对 $N=N_0$ 检查 (1)。必要性由任一实现换成 $u'_z=\gcd(u_z,N_0)$ 得到，因为各格互素，新的总量是 $N_0$，每个读数变成 $\gcd(b_\alpha,N_0)=b_\alpha$。充分性直接成立。这个纸笔推论同时给出最小总量，且不要求观测覆盖整表。

**无限观测。** 固定 $N$，每个 $Q$ 的允许集 $\{z:Q\mid c_z\}$ 紧，每条观测的等式定义闭集。则任意有限批观测同时可行当且仅当全族可行。对每个 $Q$ 应用闭集有限交性质即可，见 [Families](../LeanSmallProblems/Erdos677/Families.lean) 的 compact。离散情形可用每个 $Q$ 只有有限个候选格。仅有每次实现的有限支撑不够。取 $N=p$，位置为自然数且容量均为 $p$，每个有限前缀要求乘积为 1。任何有限批都可把 $p$ 移到更远处，却没有全局解。若行列同时扩张，用同一无限空间、相容的约束和上述紧性才能这样传递。若 $N$ 也变，不能直接套用。

## 2. 真实矩阵、全部列与割（Lean）

令 $[k]=\{1,\ldots,k\}$，$k\ge1$，$m\ge n+k$，$n\ge0$。记 $x_i=m+i,\ y_j=n+j$，$M(a,I)=\operatorname{lcm}_{i\in I}(a+i)$，$M_a=M(a,[k])$，$P_a=\prod_{i=1}^k(a+i)$，$L=L_k=\operatorname{lcm}(1,\ldots,k)$，$F_0=(k-1)!L$。设

$$
g_{ij}=\gcd(x_i,y_j),\quad U_{ij}=g_{ij}/\gcd(g_{ij},L),\quad
K(S)=\operatorname{lcm}_{z\in S}g_z,\quad W(S)=\prod_{z\in S}U_z.
$$

对每个 $p^a>k$，两边各至多一个成员是它的倍数。因此 $U$ 两两互素，保留的指数为 $(v_p(g_z)-v_p(L))_+$，小素数的高次幂也保留。对任意格集、任意矩形，

$$
W(S)=K(S)/\gcd(K(S),L),\qquad
K(I\times J)=\gcd(M(m,I),M(n,J)).
$$

第二式可逐个素数幂在两侧各找一个承载者。空集取 1。若 $M_m=M_n$，取全部列即得 $K(I\times[k])=M(m,I)$，特别地 $K_{x_i}([k])=x_i$。每行原始容量都能达到上限，这仍不保证各行的原始分配互素。全表的约化乘积恰为 $M_m/L$。

以下假定 $M_m=M_n$。记 $W_0=W(I\times J),\ W_+=W(I\times J^c),\ W_-=W(I^c\times J)$，补集都在 $[k]$ 内。令 $l_I=\gcd(M(m,I),L)$，$a_I=\prod_{i\in I}\gcd(x_i,L)$，左段同理记 $l'_J,b_J$。则

$$
M(m,I)=l_I W_+W_0,\qquad M(n,J)=l'_J W_-W_0,
$$
$$
\prod_{i\in I}x_i=R W_0,\qquad \prod_{j\in J}y_j=S W_0,
\qquad R=a_IW_+,\quad S=b_JW_- .
\tag{2}
$$

第一对由全列、全行恒等式得到，第二对逐个成员相乘。$a_I,b_J\le F_0$，因为各自整除全体小因子乘积，后者为 $LP_a/M_a$，而 $P_a\mid(k-1)!M_a$。同一个割有三种排除条件。

1. 子最小公倍数相等当且仅当 $l_I=l'_J$ 且 $W_+=W_-=1$。若存在反例，取最小长度 $k$。任意两个长度相同的非空真子窗口仍然分离，故必须在低层或越界因子上有区别。若窗口长 $t$，则 $L_t$ 整除两窗口的最小公倍数，低层区别只能来自 $t<p^e\le k$。若 $L_t=L$，必有越界格 $U_z>1$。
2. 若 $|I|\ge|J|$，则 $(m+1)^{|I|-|J|}\le R$，由 $W_0\mid\prod_J y_j$ 和 $y_j\le m$ 得出。
3. 若 $|I|=|J|>0$，则 **$R>S$**。每个右段数严格大于每个左段数，在 (2) 消去共同内部乘积即可。若为真子集，补割还给出 $b_J/a_I<W_+/W_-<a_{I^c}/b_{J^c}$。这直接排除了小因子相同且两个方向同时没有越界贡献的配置，不要求子集连续或反例最小。

见 [Matrix](../LeanSmallProblems/Erdos677/Matrix.lean) 的 rectangle、mass_rect、decompose、cut_iff、least、minimal_cut 和 [Profile](../LeanSmallProblems/Erdos677/Profile.lean) 的 split_prod、imbalance、balanced。补割的写法是两次应用 balanced 的纸笔推论。

## 3. 同时对全部割的显式阈值（纸笔）

设 $k\ge2$，$A:B=(P_n/M_n):(P_m/M_m)$ 约成最简正整数比。由[周期系数](erdos677-state.md)，$1\le A<B\le L$，$AP_m=BP_n$。令 $P(Z)=\prod_{i=1}^k(Z+i)$，$M_0=2L(k+1)!$，$C_k=2M_0(k+1)!F_0$。对**所有** $0<|I|=|J|=r<k$，

$$
\boxed{m\le M_0^r\big((k+1)!(R+S)\big)^k\le (C_k W_+)^k.}
\tag{3}
$$

证明。曲线 $F(X,Y)=AP(X)-BP(Y)$ 与
$G(X,Y)=S\prod_I(X+i)-R\prod_J(Y+j)$ 同时过 $(m,n)$。$G$ 非零且次数 $r<k$，由[网格不可约性证明](erdos677-factors.md#4-网格法证明不可约性)，$F$ 与 $G$ 无公共因子。两者关于 $Y$ 的结式是非零整系数多项式，在 $m$ 消失。Sylvester 行列式中 $r$ 行来自 $F$，$k$ 行来自 $G$。按排列展开并用系数绝对值之和的次乘性，其范数至多是各行范数和的乘积，给出第一界。正整数根不超过范数，因为除去最低次幂后该根整除常数项。第二界由 $S<R\le F_0W_+$ 得出。对补割再用一次可把 $W_+$ 换成 $W_-$。

**严格 Hall 条件。** 以行列为两侧顶点，$U_{ij}>1$ 时连边。任意删格集 $D$ 若满足 $m>(C_k W(D))^k$，则剩余图的每个非空真行集 $I$ 至少有 $|I|+1$ 个邻列。否则把邻列补成 $|I|$ 列组成 $J$，所有非平凡的正向越界格都已删除，$W_+\mid W(D)$，与 (3) 矛盾。列侧同理。特别地取 $D=\varnothing$，阈值对数为 $O(k^2\log k)$。这保证连通，且指定任意一行和一列后删去这两个顶点，余图仍有完美匹配，因每个余下行集至多损失一个邻居。故任意剩余边都能扩成完美匹配。此结论排除稀疏割，尚不排除稠密矩阵。

## 4. 任意方向、任意窗口与同一起点（二维定理已用 Lean 验证）

写 $c_i=(-1)^{i-1}\binom{k-1}{i-1}$。将 $(Ac_j,Bc_i)$ 同除以正最大公因数得到 $(a_z,b_z)$。给定整系数仿射式 $Z=am+bn+c$，记

$$
e_z=c-ai-bj,\quad D_z=\gcd(U_z,|ab_z+ba_z|),\quad
V_z=U_zD_z,\quad V_z^\sharp=g_zD_z.
$$

由 $AP_m=BP_n$ 和 [Forms](../LeanSmallProblems/Erdos677/Forms.lean) 的 primitive，
$a_z(x_i/g_z)\equiv b_z(y_j/g_z)\pmod{U_z}$。这条同余**等价于**对全部 $a,b$ 同时有
$\gcd(U_z,|a x_i/g_z+b y_j/g_z|)=D_z$。正向由两对数均约分和 Bézout 恒等式得到，反向只用 $(a,b)=(a_z,-b_z)$。于是 $V_z\mid V_z^\sharp\mid Z-e_z$，且 $V_z\mid U_z^2$。对于任意格集 $S$，

$$
H(Z,S):=\prod_{z\in S}\gcd(V_z,|e_z|)
=\gcd\left(\prod_{z\in S}V_z,|Z|\right).
\tag{4}
$$

保留全部低层时，取 $\operatorname{lcm}_{z\in S}\gcd(V_z^\sharp,|e_z|)$，仍整除 $|Z|$，由逐素数取最大值还等于 $\gcd(\operatorname{lcm}_S V_z^\sharp,|Z|)$。格子即使不在 $ai+bj=c$ 上，也能按 $e_z$ 的素数幂贡献。若 $|x_i+t y_j|=D$ 在 $S$ 上恒定且 $y_j$ 均在窗口 $(u,u+\ell]$，$\ell\le k$，则方向 $(1,t)$ 的 $\prod_S V_z$ 精确等于

$$
W(S)\gcd(W(S),R(D,u,\ell)),\qquad
R(D,u,\ell)=D/\gcd(D,\operatorname{lcm}_{1\le j\le\ell}(u+j)).
$$

见 [Affine](../LeanSmallProblems/Erdos677/Affine.lean) 的 all_directions、full_dvd、full_read、exact_read、window。full_read 形式化到整除为止。

**任意方向族的矛盾判据。** 给定 $r$ 个仿射式，允许重复、重叠、整数负系数。若每格满足

$$
 U_z^q\mid \prod_{\lambda}\gcd(V_{\lambda z},|e_{\lambda z}|),
\tag{5}
$$

则 $W([k]^2)^q\mid\prod_\lambda |Z_\lambda|$。同一结论适用于任意局部格集。全表上若 $0<|Z_\lambda|\le C_\lambda(m+1)$ 且 $r\le kq$，由 $P_m\le F_0W([k]^2)$ 得

$$
\boxed{(m+1)^{kq-r}\le F_0^q\prod_\lambda C_\lambda.}
\tag{6}
$$

可以取 $C_\lambda=|a|+|b|+|c|$。$r<kq$ 时超过右边的 $1/(kq-r)$ 次幂即矛盾。见 [Families](../LeanSmallProblems/Erdos677/Families.lean) 的 cover_dvd、cover_bound、threshold。无限方向族按各素数赋值和的上确界理解 (5)，固定有限矩阵及有限 $q$ 后，每个所需指数只需有限多个贡献，取并集即得有限子族。须对实际选出的子族检查 $r$ 和常数，不能对无限个右端直接相乘。

**高维形式（纸笔）。** 在 $[k]^d$ 上令 $x=M+z$ 为正整数向量，$g_z=\gcd_j x_j$，同样约去与 $L$ 的公因数得 $U_z$。不同格至少一坐标的差非零且绝对值小于 $k$，故仍两两互素。若已知整多项式族 $f$ 满足 $f(M)=f(-z)=0$，按 $g_z$ 展开并除一次，得到
$\nabla f(-z)\cdot(x/g_z)\equiv0\pmod{g_z}$。对任意法向量 $a$，取所有满足 $D\mid U_z$ 且 $a$ 模 $D$ 属于这些梯度所张成模的 $D$ 的最小公倍数 $D_z$。每个这样的 $D$ 都整除 $a\cdot(x/g_z)$，故 $g_zD_z\mid a\cdot x$。以 $e_z=c-a\cdot z$ 重做 (4) 和 (5)。多条方程可描述更低维的平面或直线。无限坐标时可用有限支撑的线性式，固定总整数时用 (1)。高维中若另有 $H^\beta\le F W$ 及 $0<|Z_\lambda|\le C_\lambda H^{b_\lambda}$，同理有 $H^{\beta q-\sum b_\lambda}\le F^q\prod C_\lambda$（$H>0$）。一般高维网格并不自动具有本题的乘积下界。

## 5. 所有几何参数、正反中心与整族线性组合

合法组合恰为 $k\ge1,\ d\ge k,\ X\ge d+k+1$ 且 $X-d-k-1$ 为偶数。唯一还原 $n=(X-d-k-1)/2,\ m=n+d$。仓库已有 $k=1,2,4$ 和 $d=k$ 的排除证明。以下取 $k\ge2,d>k$。起点决定周期系数，固定 $k,d$ 后模 $L_{k-1}$ 的每个起点余数类至多有一个相等解。记

$$
T=\frac L{\gcd(L,\operatorname{lcm}(k,d,X))},\quad AB\mid T,\quad
S=A+B,\quad D=B-A,\quad \epsilon=(-1)^k,
$$
$$
E=E_1=kdS-XD,\qquad F=F_1=kX(B+\epsilon A)-d(B-\epsilon A).
$$

两个首项在相等假设下都为正。写 $G(v)=\gcd(v,M_n)$，$C=\gcd(G(d),G(X))$。按第 4 节的窗口商，对 $|t|<k$ 统一取
$\rho_t=R(d+t,n+\max(0,-t),k-|t|)$，
$\sigma_t=R(X+t,n+\max(0,t),k-|t|)$。
[正反递推](erdos677-reflect.md)给出 $j\ge|t|$ 时 $\rho_t\mid E_j,\ \sigma_t\mid F_j$。将所有与首项有关的整除量合并，约定 $H(Z)$ 取全表，把 $d=m-n,\ X=m+n+k+1$ 展开为仿射式，系数固定在本候选上。

$$
\Omega=\begin{cases} C\rho_0\sigma_0&k\text{ 奇},\\1&k\text{ 偶},\end{cases}
$$
$$
P_*=\operatorname{lcm}\big(C\rho_0\operatorname{lcm}(\rho_{-1},\rho_1),\Omega,H(E)\big),
\quad
Q_*=\operatorname{lcm}\big(C\sigma_0\operatorname{lcm}(\sigma_{-1},\sigma_1),\Omega,H(F)\big).
$$

[Coupled](../LeanSmallProblems/Erdos677/Coupled.lean) 的 both、lower、pencil、odd、even、height 证明了

$$
P_*\mid E,\quad Q_*\mid F,\quad H(uE+vF)\mid |uE+vF|\quad (u,v\in\mathbb Z).
$$

当 $k$ 奇时同时有

$$
 kP_*+Q_*\le(k^2-1)dS,\qquad P_*+kQ_*\le(k^2-1)XD .
$$

当 $k$ 偶时有 $P_*+Q_*\le(X+d)(kS-D)$。这些界来自 $E,F$ 的线性组合。进一步，若 $X\ge kd$，则

$$
\boxed{(X+P_*)^2\le (1+4T)(kd)^2.}
\tag{7}
$$

这是把 $P_*+XD\le kdS$ 平方，用 $S^2=D^2+4AB,\ D\ge1$ 及 $X\ge kd$ 得到的。任一不等式被违反就排除这一组合。无须先知道窗口商时，$X<kd$ 的分支也满足 $X\le kd\sqrt{1+4L}$，故固定 $k,d$ 有 $2n\le kd\sqrt{1+4L}-d-k-1$。这些都是必要条件。给定合法参数后，若需要充要检验，直接使用周期系数的 exact_ratio 即 $AP_m=BP_n$，再检验所指定的其他读数。任意抽象分配通过 (1) 不保证存在这样的起点。

### 统一排除式（Lean）

窗口商也能和任意方向族直接合并，无须假定 (5) 完整覆盖。选任意区域 $\mathcal S$ 和有限方向族，给每个方向一个已知的正因子 $b_\lambda\mid |Z_\lambda|$，各 $Z_\lambda\ne0$。例如取 $E,F$ 的 $P_*,Q_*$，取 $uE+vF$ 的 $\gcd(|u|P_*,|v|Q_*)$，或用 (4) 中区域外的读数与这些因子的最小公倍数。令

$$
h_{\lambda z}=\gcd(V_{\lambda z},|e_{\lambda z}|),\quad
r(x,y)=x/\gcd(x,y),\quad
J_\lambda=r\left(b_\lambda,\prod_{z\in\mathcal S}h_{\lambda z}\right),\quad
D_z'=r\left(U_z^{e(z)},\prod_\lambda h_{\lambda z}\right).
$$

这里 $e(z)$ 为任意非负权重，与线的偏移量 $e_{\lambda z}$ 分开。则

$$
\boxed{\left(\prod_{\mathcal S}U_z^{e(z)}\right)\prod_\lambda J_\lambda
\ \mid\ \left(\prod_{\mathcal S}D_z'\right)\prod_\lambda |Z_\lambda|.}
\tag{7a}
$$

逐格补齐缺少的指数，再逐方向使用
$J_\lambda H(Z_\lambda,\mathcal S)=\operatorname{lcm}(b_\lambda,H(Z_\lambda,\mathcal S))\mid |Z_\lambda|$。这样同一份整除不会被计算两次。若 $e(z)=q$ 且已有 $Y\le C'W(\mathcal S)$，就必须有

$$
Y^q\prod_\lambda J_\lambda\le (C')^q\left(\prod_{\mathcal S} D_z'\right)\prod_\lambda|Z_\lambda|.
\tag{7b}
$$

见 Families 的 combined、obstruction。全表取 $Y=(m+1)^k,\ C'=F_0$。对 $\mathcal S=I\times J^c$，当 $|I|\ge|J|$ 时可取 $Y=(m+1)^{|I|-|J|},\ C'=a_I$。非空等势割可改取 $Y=b_J W_-+1$，仍取 $C'=a_I$。于是即使有格子未覆盖，也可以用两个方向的窗口、中心和越界乘积同时排除候选。还可把 (3) 和 (8) 的纸笔下界代入 (7a) 的大小估计。这些应用保留实际未覆盖部分，若该部分过大，检验可能没有排除力。

## 6. 任意格权、增长行列、极限与阈值

**两侧估计（证书之后的整除步骤已用 Lean 验证）。** 取整数 $s\ge1$ 和每格独立的 $0\le e_z\le s$。设 $t=\sum_z e_z$，
$D(e)=\lceil t/k\rceil+k-1$，$W_e=\prod U_z^{e_z}$。取

$$
w=k(k+1)/2,\quad D_*=ks+k-1,\quad N_*=k^2s+w,\quad C_*=N_*(k+1)^{D_*},
$$
$$
H_*=(2M_0+3)^{s(s+1)} C_*^{2s},\quad B_*=N_*H_*,
\qquad R_*=M_0^{D_*}B_*^k .
$$

在 $M_m=M_n,\ k\ge2,\ m>R_*$ 下，所有格权同时满足

$$
\boxed{W_e\le B_*m^{D(e)},\qquad
(m+1)^{ks}\le F_0^s B_* m^{D(s-e)} W_e.}
\tag{8}
$$

上界还可把 $W_e$ 换成 $\operatorname{lcm}_z(g_z^{e_z})$。这是因为每个 $U_z^{e_z}$ 都整除对应幂，且约化后两两互素。注意上界中对原始幂直接用下面的同一个非零证书，不能由 $W_e$ 的上界倒推更大数的上界。

**证书构造（纸笔）。** 对第 3 节的 $F$，求非零整数多项式 $G$，总次数至多 $D(e)$，$Y$ 次数小于 $k$。在每个 $z=(i,j)$ 要求 $G(X-i,Y-j)-F(X-i,Y-j)Q_z(X,Y)$ 的次数小于 $e_z$ 的项全部为零。辅助多项式次数至多 $e_z-2$，负次数只取零。主未知数
$N=k\lceil t/k\rceil+w$，方程数 $E=\sum_z e_z(e_z+1)/2$，辅助未知数 $E-t$。有 $N-t\ge w,\ E\le s(s+1)w,\ t\le2sw$。主系数取 $[0,H_*]$，辅助系数取 $[0,C_*H_*]$ 中的整数。平移后的主多项式系数范数和至多 $C_*H_*$，各格平移后的 $F$ 的范数和至多 $M_0$，故

$$
(H_*+1)^N(C_*H_*+1)^{E-t}>
((2M_0+3) C_*H_*)^E
$$

由 $H_*^{N-t}\ge (2M_0+3)^E C_*^t$ 得到。取同输出的两组输入之差。若 $G=0$，每格平移后 $F$ 的最低次数是 1，所以每个 $Q_z$ 都只能为零，矛盾。$\|G\|_1\le B_*$，由不可约性和 $Y$ 次数限制，结式非零且范数至多 $R_*$。故 $G(m,n)\ne0$。代入 $(x_i,y_j)$ 得 $g_z^{e_z}\mid G(m,n)$，而 $|G(m,n)|\le B_*m^{D(e)}$，证毕。下界对 $s-e$ 用上界，再用 $W_e W_{s-e}=W([k]^2)^s$。若用很多条线或切片给每格不同的覆盖次数，只需把该次数作为 $e_z$，不必重新计算每一类形状的常数。

[Profile](../LeanSmallProblems/Erdos677/Profile.lean) 的 weighted、dual 证明了给定非零整数证书后 (8) 的两侧推理。power_iff 证明任意格集上 $K(S)^s\mid a$ 等价于逐格 $g_z^s\mid a$，sandwich 对互补格集分别使用证书。[Grid](../LeanSmallProblems/Erdos677/Grid.lean) 和 [Boxes](../LeanSmallProblems/Erdos677/Boxes.lean) 验证了插值矩阵及系数计数的部分步骤。具体曲线因子到网格矩阵的构造、局部多项式展开到线性映射的连接、结式部分仍是纸笔。

**任意格集。** 令 $e=s\,1_S$。取 $s=kh$，整数 $h\ge1$，$t_0=|S|$，得到

$$
 W(S)^{kh}\le K(S)^{kh}\le B_*m^{ht_0+k-1},\qquad
 m^{ht_0}\le F_0^{kh}B_*m^{k-1}W(S)^{kh}.
$$

因而 $W(S)$ 与 $K(S)$ 的以 $m$ 为底的对数到 $t_0/k$ 的距离均不超过

$$
\eta=\frac{k-1}{kh}+\frac{\log B_*}{kh\log m}+\frac{\log F_0}{\log m}.
$$

可取 $S=I\times J$，包括 $|J|=k$ 和 $I=J=[k]$，也可让 $S$ 随参数甚至随矩阵本身变化。取 $h=k$，若
$m>\max(R_*,F_0^{k^2}B_*)$，则单格下界强迫每格 $U_z>1$，至少有 $k^2$ 种不同素因子。此阈值比第 3 节的严格 Hall 阈值大得多。若某格集的约化乘积已知至多为 $R$ 且 $h t_0>k-1$，则必须有 $m^{ht_0-k+1}\le B_*(F_0 R)^{kh}$。这是同一个缺失区域判据。

**极限顺序。** 对固定 $k$，沿假设相等且 $m\to\infty$ 的序列，先固定 $h$ 取上极限，再让 $h\to\infty$。这没有断言这样的序列存在。$\log B_*=O(s^2k\log k)$ 且 $\log R_*=O(s^2k^2\log k)$。所以 $k,h$ 一起增长时，$\log m/(h^2k^4\log k)\to\infty$ 足以保证 $\eta\to0$。固定有限 $m$ 直接令 $h\to\infty$ 会越过适用阈值。

**增长矩阵与无限行列。** 取离散质量 $\mu_{ij}=\log U_{ij}/(k\log m)$。直接用 (8)，允许 $s$ 与 $k$ 没有整除关系，把取整误差并入 $k$，则

$$
\sup_{S\subseteq[k]^2}\left|\mu(S)-|S|/k^2\right|
\le\delta=\frac1s+\frac{\log B_*}{ks\log m}+\frac{\log F_0}{k\log m}.
$$

分别取正负偏差集，得到 $\sum|\mu_{ij}-1/k^2|\le2\delta$。这控制一切绝对值不超过 1 的权函数，包括随 $k$ 改变的方向分区和联合投影。若 $k\to\infty$ 且 $\log m/(k^2\log k)\to\infty$，可让 $s\to\infty$ 足够慢使 $\delta\to0$。总质量趋于 1，最终可归一化为概率。映到 $(i/k,j/k)$ 后，由一致误差和黎曼和，在紧方形上弱收敛至面积测度。离散测度与连续面积测度之间没有全变差收敛。在不缩放的离散 $\mathbb N^2$ 上，每个有限集的质量趋零，整族不紧。一般可分完备度量空间中，要得到弱收敛子列可要求归一化测度一致紧，即每个 $\varepsilon>0$ 有同一紧集承载至少 $1-\varepsilon$ 的质量。要得到全序列极限还需确定子列极限唯一。这与固定 $N$ 的有限支撑定理是两种不同的极限。

## 7. 哪条路线仍可能给出矛盾

后续见[不等的最小公倍数、删格与变化总量](erdos677-wide.md)。其中第 1、2 节给出了等势割比较的等价条件与局部条件同时通过的构造，说明需要保留全表大小信息。

固定 $k,A,B$ 和有限个固定的仿射式，假设有相等解且 $m\to\infty$。由第 6 节每格 $U_z\to\infty$。若 $e_{\lambda z}\ne0$，这条线在该格的贡献有固定上界。若 $e_{\lambda z}=0$，它贡献一份 $U_z$，只有 $a b_z+b a_z=0$ 才可能再贡献无界的第二份。该等式正是直线在 $(-i,-j)$ 与 $F=0$ 相切的条件，因为 $P'(-i)=(k-1)!/c_i$。非零常数式贡献有界，非恒定直线代入不可约曲线得到次数至多 $k$ 的非零单变量多项式，切点至少计两次。故每条固定直线在整表上至多提供 $k$ 份无界贡献。如果固定 $q\ge1$ 且 (5) 始终成立，那么每格至少需要 $q$ 份，故 $rk\ge qk^2$。这解释了只靠固定直线族为何难以使 (6) 的指数严格为正。它不限制随起点变化的方向，也没有排除有限高度。

当前具体缺口是如何从真实周期系数和窗口商推出某一割必违反 (2)、(3)，或某一组合必违反 (6)、(7)、(7b) 或 (8)。严格 Hall 条件和接近均匀的对数分布可以同时成立，单凭它们没有全局矛盾。本文未做候选枚举、独立复核或原创性认定。
