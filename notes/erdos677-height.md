# Erdős 677 从局部构造到真实高度

后续见[不等首项与任意尺度](erdos677-carry.md)。其中给出更小的放大阈值、全尺度因子限制与弱幂界下的代表元判据。

承接[割、删格与局部构造](erdos677-wide.md)和[区域检验](erdos677-signal.md)。本轮得到一族**无条件排除**和一组适用于任意矩阵的**充要判据**。仍未证明一般猜想。下列标有 Lean 定理名的结论已形式化，应用示例与参数选取另行说明。

固定 $k>0$，$m\ge n+k$，$m,n$ 为非负整数，$[k]=\{1,\ldots,k\}$。记

$$
x_i=m+i,\quad y_j=n+j,\quad L=\operatorname{lcm}(1,\ldots,k),\quad F=(k-1)!,
\quad M_a=\operatorname{lcm}_{i\in[k]}(a+i),\quad P_a=\prod_{i\in[k]}(a+i).
$$

令 $\lambda_a=P_a/M_a$，$A:B=\lambda_n:\lambda_m$ 化为互素正整数。$\lambda_a$ 可由区间长度和起点模 $L_{k-1}$ 的余数计算，见 Period.loss、periodic、recover。定义

$$
g_{ij}=\gcd(x_i,y_j),\quad U_{ij}=\frac{g_{ij}}{\gcd(g_{ij},L)},\quad
W(S)=\prod_{z\in S}U_z,\quad W=W([k]^2).
$$

已有结论给出 $U_z$ 两两互素，$LW=\gcd(M_m,M_n)$，$AB\mid L$。区间相等指 $M_m=M_n$，等价于 $A P_m=B P_n$，此时 $A<B$。以下小写 $u$ 表示指定的目标矩阵，与真实 $U$ 区分。

## 1. 同一尺度上的行列余量必须有一处过大

令 $R_i=\prod_j U_{ij}$，$S_j=\prod_i U_{ij}$，这里表示行列乘积，与前篇的缺额乘积 $R_I,S_J$ 区分。任取正整数尺度 $Z$ 和正整数 $r_i,s_j$，只要求

$$
\prod_i r_i=\prod_j s_j,\qquad Zr_i\le R_i,\qquad Zs_j\le S_j .
$$

**定理。** 若区间相等，则

$$
\boxed{\quad L\max\{\max_i(R_i-Zr_i),\max_j(S_j-Zs_j)\}+k>Z.\quad} \tag{1}
$$

证明。记 $a_i=\gcd(x_i,L)$，$b_j=\gcd(y_j,L)$。相等时由单行、单列分解得 $x_i=a_i R_i,\ y_j=b_j S_j$。若 (1) 失败，则

$$
0\le (m+k)-Za_i r_i=a_i(R_i-Zr_i)+k-i<Z .
$$

于是全部 $a_i r_i$ 等于 $c=\lfloor(m+k)/Z\rfloor$，同理全部 $b_j s_j$ 等于 $f=\lfloor(n+k)/Z\rfloor$。两者均为正。由 $AP_m=BP_n$ 约去 $W$ 得 $A\prod a_i=B\prod b_j$，再乘共同首项积便有

$$
A c^k=B f^k .
$$

取 $p\mid B$，因为 $B>A\ge1$，这样的素数存在。$p\nmid A$，故 $k\mid v_p(B)$。但 $0<v_p(B)\le v_p(L)=\lfloor\log_p k\rfloor<k$，矛盾。这里始终保留两侧首项的乘积相同，仅知道各行各列分别接近某个整数倍不够。

见 [Leading](../LeanSmallProblems/Erdos677/Leading.lean) 的 no_power、edges、low_ratio、extract、leading。取 $Z$ 为所有行列乘积的最小值并令 $r_i=s_j=1$，可得最大值与最小值之差必须大于 $(Z-k)/L$。这个推论无需预设任何线性放大形式。

## 2. 整族排除与严格的最小起点界

任意给定整数 $d_{ij}\ge1,\ e_{ij}\ge0$，令

$$
D_*=\max\left\{\max_i\prod_j(d_{ij}+e_{ij}),\
                  \max_j\prod_i(d_{ij}+e_{ij})\right\}.
$$

**定理。** 对任意 $t\ge LD_*$，只要真实矩阵满足 $U_{ij}=t d_{ij}+e_{ij}$，必有 $M_m\ne M_n$。不要求先通过某个割、格子检验或指定窗口。

证明。取 $Z=t^k$，$r_i=\prod_j d_{ij},\ s_j=\prod_i d_{ij}$。两侧总积相同。对任意一行或一列，把乘积写成 $R=\prod(t d+e)$，首项系数为 $r=\prod d$，$E=\prod(d+e)$。展开时非首项的次数至多 $k-1$，系数均非负，故

$$
0\le R-t^k r\le t^{k-1}(E-r).
$$

由 $LE\le t$，$L\ge k$，$r\ge1$，有 $L(R-t^k r)+k\le t^k$，与 (1) 冲突。Lean 用有限积归纳证明同一估计，避免展开 $2^k$ 项。

**若还要求格子同余通过**，设 $A<B$，$S$ 中每格通过且 $t^{|S|}\ge32^k$，则

$$
\boxed{(m+1)^k>FLW.} \tag{2}
$$

因为 $W(S)\ge t^{|S|}$，若 (2) 不成立，第 5 节的区域判据会推出相等。见 [Scale](../LeanSmallProblems/Erdos677/Scale.lean) 的 expansion、scaled_line、scale_exclude、scale_strict。

**对前篇构造的直接结论。** 前篇第 2.3 节取 $e_{ij}=1$。可在原来要求的公倍数中任取 $t\ge LD_*$。当 $k\ge3$ 时 $t\ge L2^k\ge 32$，故任意一整行通过已足够用 (2)。固定这张表后，无论另外要求哪些割、图、周期和窗口，只要候选集非空且保留上述通过条件，其最小右起点 $H_{\min}$ 也满足 (2)。这排除了同一矩阵的**全部**低处实现，包含与前篇所选中国剩余代表元不同的实现。前篇的任意高局部构造仍然成立。

这个结论的限制很重要。阈值含 $d,e$，不能先从任意矩阵反求它们，再默认参数达到阈值。稀疏矩阵、余项较大的矩阵仍须另行研究。

## 3. 给定任意互素矩阵，在高度内恢复真实起点

取任意正、两两互素的指定矩阵 $u$，$W_u=\prod u_{ij}$。定义 $m_0,n_0\in[0,W_u)$ 为以下两组中国剩余方程的代表元

$$
m_0\equiv-i\pmod{u_{ij}},\qquad n_0\equiv-j\pmod{u_{ij}}.
$$

模数等于 1 也允许。令 $\mathcal P(m,n)$ 包含所有其余要求，例如固定某个左起点、限制高度、周期系数、割、支撑图及删格、格子同余的通过层级、正反窗口商和联合整除。它可以是任意指标族的全称合取，必须在同一对起点上成立。

* **只给上限 $m\le H$。** 所有真实实现恰由 $m=m_0+W_u a,\ n=n_0+W_u b$ 中满足 $n+k\le m\le H$、$U(m,n)=u$ 和 $\mathcal P$ 的项给出，$0\le a,b\le\lfloor H/W_u\rfloor$。若代表元已大于上限直接无解。格子同余只保证原始公因数含指定模数，须重新核验除去低层后的值。
* **加入全表乘积界 $P_m\le FLW_u$。** 此时只有 $a=b=0$ 可能。存在实现当且仅当 $n_0+k\le m_0$、$U(m_0,n_0)=u$、$P_{m_0}\le FLW_u$ 和 $\mathcal P(m_0,n_0)$ 同时成立。该对起点就是逆向构造。若分离、真实矩阵或附加条件任一未通过，其他满足目标的分离实现全部有 $P_m>FLW_u$。

第二条的关键是

$$
P_m=F(m+k)\binom{m+k-1}{k-1},\qquad
\binom{m+k-1}{k-1}\ge\binom{2k-1}{k-1}\ge L .
$$

因而 $W_u\ge m+k>m\ge n$。最后一个二项式估计由 $2L_k\le\binom{2k}{k}$ 得到。对 $k$ 强归纳，用 $L_k\mid L_{\lceil k/2\rceil}\binom{k}{\lfloor k/2\rfloor}$，再用 $\binom{2k}{k}=\sum_i\binom{k}{i}^2$，偶数取中央一项，奇数取中央两项，$k=1$ 直接成立。

见 [Height](../LeanSmallProblems/Erdos677/Height.lean) 的 double_lcm、period_bound，[Decode](../LeanSmallProblems/Erdos677/Decode.lean) 的 Plan.decode_iff、unique、feasible、reject 和 [Range](../LeanSmallProblems/Erdos677/Range.lean) 的 finite_height。任意多条件的逻辑等价不承诺任意谓词可计算。若固定 $u$ 且加入全表界，每个有限子族有实现就能推出整个族有实现，因为唯一候选相同。只有有限高度时也可用有限候选集的有限交性质。撤去两种限制后没有这一步保证。

## 4. 双侧乘积决定整张表是否恰好实现

对任意 $m,n$，只要求逐格下界

$$
\gcd(g_{ij},L)\,u_{ij}\mid g_{ij} \qquad\text{即}\quad u_{ij}\mid U_{ij}.
$$

这时有一条同时决定两侧和所有格子的判据

$$
\boxed{P_mP_n<2\lambda_m\lambda_n(LW_u)^2
\quad\Longleftrightarrow\quad U=u\ \text{且}\ M_m=M_n.} \tag{3}
$$

证明。$LW_u\mid\gcd(M_m,M_n)$，故左右两个商都是正整数。约掉损耗后不等式说两商之积小于 2，因此都为 1。此时 $W=W_u$，逐格整除迫使逐格相等。反向直接代回。特别地，对真实矩阵，(3) 左边的比值恰等于前篇两侧缺额乘积 $R_{[k]}S_{[k]}$（以 $\lambda_m\lambda_n(LW)^2$ 为分母），由前篇公式 (1) 和 $\prod a_i=L\lambda_m,\prod b_j=L\lambda_n$ 得到。

令 $C(u)$ 表示解码出的起点满足分离、逐格下界和 (3) 的左式。则存在实现 $u$ 且满足 $\mathcal P$ 的反例，**当且仅当** $C(u)\land\mathcal P(m_0,n_0)$。其必要性用相等时 $P_m\le FLW$，再用第 3 节。于是猜想等价于对所有 $k>0$ 和所有计划矩阵 $u$ 排除 $C(u)$。见 [Sharp](../LeanSmallProblems/Erdos677/Sharp.lean) 的 Plan.sharp、inverse、obstruction。这里消除了未知起点和直接比较两段最小公倍数的步骤，矩阵仍有无穷多种。

## 5. 较弱幂界、局部通过量与最小起点

令 $c_i=(-1)^{i-1}\binom{k-1}{i-1}$。把 $(c_jx_i,c_i y_j)$ 同除以两坐标绝对值的最大公因数得 $(v_z,w_z)$。通过指 $U_z\mid A v_z-B w_z$。对任意格集 $S$ 定义 $Q_S=\prod_{z\in S}\gcd(U_z,|A v_z-B w_z|)$。

在 $A<B$ 和 $(m+1)^k\le FLW$ 下，只要

$$
Q_S (m+1)^k\ge BL(m+k)^k ,
$$

就有 $M_m=M_n$。事实上 $B P_m\le B(m+k)^k\le F W Q_S$，已有 Signal.lift_score 即可提升为等式。这个判据允许部分素数幂通过。

若 $W(S)\ge2^k LB$，则

$$
M_m=M_n\iff A<B,\quad S\text{ 内全部通过},\quad (m+1)^k\le FLW. \tag{4}
$$

充分性用 $m+k\le 2(m+1)$ 和 $Q_S=W(S)$。必要性来自相等时的局部检验和全表乘积界。以下两种情况尤其方便。

1. $W(S)\ge32^k$ 保证达到门槛，因为 $B\le L\le4^k$。例如 $3k$ 个不小于 4 的格子足够。对固定 $u,S$ 满足该条件，右侧三个要求与第 3 节的分离、实现及任意 $\mathcal P$ 联合可行，当且仅当 $C(u)\land\mathcal P(m_0,n_0)$。所以若解码不通过，所有满足其余要求的实现都有严格幂界，非空时最小起点也如此。若另有一格被要求失败，则直接排除，因为相等必使全部格子通过。
2. $S=[k]^2$ 且 $m+1\ge128k$。若幂界成立，则 $W\ge32^k$，因为 $F L\le k^k4^k$。所以 (4) 仍成立。固定左起点和总量，在符合指定条件的最小右起点 $H$ 上若有 $H+1\ge128k$、$A<B$ 和全表通过，则 $(H+1)^k>FLW$ **等价于** $M_H\ne M_n$。任意更高起点若满足同一总量的弱幂界，最小起点也满足。若 $W$ 随候选改变，不能直接用这个单调性。

见 [Gate](../LeanSmallProblems/Erdos677/Gate.lean) 的 lift_power、region_iff、tall_iff、strict_iff、minimum_iff 和 [Range](../LeanSmallProblems/Erdos677/Range.lean) 的 dense、weak_inverse、strict_family。**未证明所有可能配置均有严格幂界。** 对小高度、小通过量的情形也不能从 (4) 略去门槛。第 3 节的 $P_m\le FLW$ 比弱幂界强，排除前者本身不足以排除后者。

## 6. 正反窗口与任意多个同余的共同高度区间

任选窗口格集 $S$，左侧成员 $y_j$ 恰好覆盖 $y+1,\ldots,y+l$。窗口内每格可满足 $x_i-y_j=D$ 或 $x_i+y_j=D$，共用 $D>0$。记

$$
G=\gcd(D,M_{y,l}),\qquad q=D/G,\qquad C=qW(S)
$$

其中 $M_{y,l}$ 为该左子段的最小公倍数，$q$ 是正向 $\rho_\delta$ 或反向 $\sigma_\nu$ 所用的约化商。每个格子的公因数是 $\gcd(D,y_j)$，它们的最小公倍数恰为 $G$。由区域乘积公式得

$$
\boxed{D=C\gcd(G,L),\qquad C\mid D\mid LC,\qquad C\le D\le LC.} \tag{5}
$$

因此固定左子段、$C$ 和 $D\bmod L$ 后，$D$ 唯一。见 [WindowHeight](../LeanSmallProblems/Erdos677/WindowHeight.lean) 的 window_exact、window_height、window_bounds、window_rigid。

**共同应用的纸笔推论。** 固定 $n$ 后，对正向偏移 $\delta=i-j$ 和反向偏移 $\nu=i+j-k-1$，分别写 $\beta=-n+\delta$ 和 $\beta=n+k+1+\nu$。每个窗口有 $D=m+\beta$。预先指定各 $C_\alpha$ 时，全部窗口与外部上限 $H$ 强迫

$$
\max\{n+k,\max_\alpha(C_\alpha-\beta_\alpha)\}
\le m\le
\min\{H,\min_\alpha(LC_\alpha-\beta_\alpha)\},\qquad
m\equiv-\beta_\alpha\pmod {C_\alpha}.
$$

对任意两个窗口必须有 $\gcd(C_\alpha,C_\gamma)\mid\beta_\alpha-\beta_\gamma$。给定 $m\bmod L$ 后，每个窗口的 (5) 都给出一个具体起点，任何两个不同的输出立即矛盾。实际商和真实格子乘积要分别复核，仅保留 $C$ 可能丢掉这两项信息。

还可以把周期、各格的必要同余及固定系数下的递推首项整除都写成 $q_i\mid a_i m+b_i$，其中 $q_i>0$，系数可有符号。先固定会随起点改变的模数和系数，最后回代检查。单式可解当且仅当 $\gcd(q_i,|a_i|)\mid b_i$。约去公因子得周期 $h_i=q_i/\gcd(q_i,|a_i|)$，$h_i=1$ 时无剩余限制。有限族可由广义中国剩余定理求共同解，所需条件为各代表元之差被对应周期的最大公因数整除。

[Lock](../LeanSmallProblems/Erdos677/Lock.lean) 的 Test.congruent、joint_iff、minimum、bounded 从任一已知共同解 $r$ 出发，证明整族的精确周期 $h=\operatorname{lcm}_i h_i$ 和不低于下限 $b$ 的第一解 $H_0=b+((r-b)\bmod h)$。若上限 $a<H_0+h$，满足全部同余及任意额外条件的有界实现存在，当且仅当 $H_0\le a$ 且额外条件在 $H_0$ 成立。若上限更大，所有待验起点为不超过 $a$ 的 $H_0+jh$。没有共同解时无候选。第一同余解未必是所有条件的最小解。

## 7. 两个递推首项的加权高度界

取 $k\ge2$，$d=m-n>k$，$X=m+n+k+1$，$\epsilon=(-1)^k$，$D=B-A$，$S=A+B$。本节 $D,S$ 只表示系数差、和。记 $T=L/\gcd(L,\operatorname{lcm}(k,d,X))$。由前篇 Coupled.lower，若相等则两个首项满足

$$
P_*\le E_1=kd S-XD,\qquad
Q_*\le F_1=kX(B+\epsilon A)-d(B-\epsilon A),
$$

其中 $P_*,Q_*$ 为 [Coupled](../LeanSmallProblems/Erdos677/Coupled.lean) 的 needE、needF，包含正反中心因子、邻窗商、共享项和全表仿射整除。取非负整数 $u,v$，定义 $R=uP_*+vQ_*$，写 $uE_1+vF_1=pS-qD$，具体为

$$
p+q=u(kd+X)+v\epsilon(kX+d),\qquad
p-q=u(kd-X)+v(kX-d).
$$

若 $q\ge0$，$0\le r\le D$，且 $p^2\le q^2$ 或 $r=D$，则

$$
\boxed{(R+qr)^2\le (r^2+4T)p^2.} \tag{6}
$$

因为 $R+qD\le pS$，$S^2=D^2+4AB\le D^2+4T$。从 $D$ 降到 $r$ 时，左侧比右侧多减少 $2Rq(D-r)+(q^2-p^2)(D^2-r^2)\ge0$。取 $(u,v,r)=(1,0,1)$ 且 $X\ge kd$ 恢复原界。若已知 $D$ 可取 $r=D$，无需 $X\ge kd$。见 [Blend](../LeanSmallProblems/Erdos677/Blend.lean) 的 quadratic、blend。必要时可先用 (5) 统一起点，再将所有适用权重的 (6) 并入 $\mathcal P$。条件式 (6) 不声称单独足以判定相等。

## 8. 证据范围和未完问题

十个新模块已用 Lake 定向构建，57 项公开引理和定理逐一检查公理，均只用标准公理，无新增占位证明。原始 Erdos677.lean 的 erdos_677 仍含 sorry，未用于上述结果。Lean LSP MCP 的 lean_diagnostic_messages 对十个文件均返回空诊断，lmcp 在返回结果后的清理阶段报告事件循环已关闭。未运行候选枚举，未做独立复核或优先权认定。

下一步最直接的目标是处理 (1) 所留下的较大余项。对给定 $Z$，可尝试从行列乘积分别向下取整，再验证两侧取整后的乘积是否相同。若不同，必须控制这个乘积比如何改变 $A c^k=B f^k$，不能省略它。另一条路线是利用多个窗口的 (5) 迫使同一余数给出不相容的起点。两条路线都还没有覆盖所有矩阵。
