# Erdős 677 不等首项、任意尺度与单格的有限候选

承接[上一轮高度判据](erdos677-height.md)。**一般猜想仍开放。** 本轮有两种不同的消元。一种保留任意余量的进位，得到适用于所有矩阵的恒等式和排除条件。另一种把一行一列写成多项式，消去起点，把任意正整数参数限制在一个有限集合。集合随输入多项式改变。

## 1. 对象与记号

固定 $k>0$，$m,n\in\mathbb N$，$m\ge n+k$。记 $I=[k]=\{1,\ldots,k\}$，
$x_i=m+i,\ y_j=n+j$，$M_m=\operatorname{lcm}_i x_i$，$P_m=\prod_i x_i$，左段同理。令

$$
L=\operatorname{lcm}(1,\ldots,k),\qquad F=(k-1)!,\qquad
A:B=(P_n/M_n):(P_m/M_m)
$$

取既约正整数比。记 $a_i=\gcd(x_i,L),\ b_j=\gcd(y_j,L)$，
$g_{ij}=\gcd(x_i,y_j),\ U_{ij}=g_{ij}/\gcd(g_{ij},L)$。令
$R_i=\prod_j U_{ij},\ S_j=\prod_i U_{ij},\ W=\prod_i R_i=\prod_j S_j$。
在本篇 $R_i,S_j$ 表示行列乘积。小写 $u$ 指预先指定的正整数互素表。

已有定理给出 $AB\mid L$，$LW=\gcd(M_m,M_n)$。若 $M_m=M_n$，则

$$
A<B,\quad A P_m=B P_n,\quad
x_i=a_i R_i,\quad y_j=b_j S_j,\quad A\prod_i a_i=B\prod_j b_j. \tag{1}
$$

## 2. 任意余量、首项总积与尺度

取任意 $Z\ge1$ 和非负整数 $r_i,s_j$，要求
$R_i=Zr_i+\alpha_i,\ S_j=Zs_j+\beta_j$，余量非负，允许超过 $Z$。定义

$$
C=\lfloor(m+k)/Z\rfloor,\quad D=\lfloor(n+k)/Z\rfloor,\quad
c_i=\left\lfloor\frac{a_i\alpha_i+k-i}{Z}\right\rfloor,\quad
f_j=\left\lfloor\frac{b_j\beta_j+k-j}{Z}\right\rfloor .
$$

由 (1) 分别整除取商，得到 $a_i r_i=C-c_i,\ b_j s_j=D-f_j$。写 $R=\prod_i r_i,\ S=\prod_j s_j$。所有潜在反例都必须满足

$$
\boxed{A S\prod_i(C-c_i)=B R\prod_j(D-f_j).} \tag{2}
$$

即使余量过大，也能保留每个实际进位。若首项全正且两侧分别只有一个进位值 $c,f$，则 $(C-c)^k AS=(D-f)^k BR$，两底数均为正。所以对每个素数 $p$，

$$
v_p(AS)\equiv v_p(BR)\pmod k. \tag{3}
$$

由此得到不等首项版的余量障碍。若某个素数违反 (3)，则任一反例都有

$$
L\max\{\max_i\alpha_i,\max_j\beta_j\}+k>Z .
$$

否则所有进位为零。更强地，此时至少一侧有两个不同的进位，故同一侧的 $a_i\alpha_i-i$ 或 $b_j\beta_j-j$ 至少有两个数相差不小于 $Z$，因为它们分别同余于 $m$ 或 $n$ 模 $Z$。最后这个差值推论为纸笔推导。$R=S$ 时取 $p\mid B$ 就违反 (3)。若 $R\ne S$，首项总积的素数指数可以抵消系数差，不能直接沿用上一轮反证。若有首项为零，(2) 可能退化，不能做除法。

**怎样选尺度。** 对固定正首项，单行的零进位充分条件恰可改写成以下区间约束

$$
Z r_i\le R_i,\quad L(R_i-Zr_i)+k\le Z
\iff
\left\lceil\frac{L R_i+k}{Lr_i+1}\right\rceil
\le Z\le\left\lfloor\frac{R_i}{r_i}\right\rfloor .
$$

列同理。若窗口另给一组允许的尺度，先取其中符合所有右端上界的最大者。它同时最有利于全部左端下界，故只需检验这一个值。若没有符合右端上界的尺度，该方法没有证书。取有限集合没有损失，因为任一正首项已经给出有限上限。此处保证选法的完备性，未证明每张矩阵都存在可用尺度。

见 [Carry](../LeanSmallProblems/Erdos677/Carry.lean) 的 digit、digits、ratio_power、power_residue 和 [Select](../LeanSmallProblems/Erdos677/Select.lean) 的 choose_scale、no_carry、residue_test。

### 正反窗口对余量的限制

以下使用规范余量 $\alpha_i=R_i\bmod Z,\ \beta_j=S_j\bmod Z$。由各格两两互素，$\gcd(R_i,S_j)=U_{ij}$。若 $Z\mid x_i-y_j$，则 $a_i\alpha_i\equiv b_j\beta_j\bmod Z$。若 $Z\mid x_i+y_j$ 且 $Z\nmid U_{ij}$，则

$$
\boxed{Z\le a_i\alpha_i+b_j\beta_j\le L(\alpha_i+\beta_j).} \tag{4}
$$

因为中间量为 $Z$ 的倍数，若为零则 $Z$ 同时整除两个边际，矛盾。这比只用 $Z>U_{ij}$ 更一般，且完全不需要首项总积假设。见 [WindowCarry](../LeanSmallProblems/Erdos677/WindowCarry.lean)。

**纸笔应用。** 对一条反向窗口 $x_i+y_j=D_0$，可直接取上一轮的 $Z=q W(\text{窗口})$，因为 $Z\mid D_0$。若该窗口至少有两个非平凡格子，则 $Z$ 大于窗口内任一格子的值，(4) 在整条窗口同时成立。对正向窗口取相应的和差因子得同余。若要求多个窗口强迫同一尺度，可在各和差的最大公因数的正因子中用上面的最大值判据。例如同一行或列反复出现时，不能为它独立指定多个不同余量。若最大公因数太小，窗口未必提供有效尺度。

## 3. 共同放大族的更小阈值和任意参数的有限限制

### 3.1 显式阈值下降

对于 $U_{ij}=t d_{ij}+e_{ij}$，$d_{ij}\ge1,e_{ij}\ge0$，设每条行或列 $J$ 的
$D_J=\prod_J d,\ E_J=\prod_J(d+e)$。现在只需

$$
\boxed{t\ge k+L\max_J(E_J-D_J)} \tag{5}
$$

就能排除相等。因为非最高次项之和至多为 $t^{k-1}(E_J-D_J)$，乘 $L$ 再加 $k$ 后不超过 $t^k$，使用上一轮首项定理即可。新阈值至多为旧的 $L\max_J E_J$，因为 $L D_J\ge k$。全部截距为 1 时，斜率的最高次数从 $k$ 降到 $k-1$。见 [Scale](../LeanSmallProblems/Erdos677/Scale.lean) 的 tighter_line、tighter。

### 3.2 所有正参数都适用的因子限制

设一行和一列的乘积分别是 $P(t),Q(t)$，其中 $P,Q\in\mathbb Z[T]$ 次数均为正。其余格子不必都依赖这个参数。对 $a,b,A,B\mid L$，设

$$
p(T)=aP(T)-i,\quad q(T)=bQ(T)-j,\qquad
H(T)= A\prod_{\ell=1}^k(p(T)+\ell)-B\prod_{\ell=1}^k(q(T)+\ell).
$$

在真实反例中取 $a=a_i,b=b_j$ 和真实系数，必有 $H(t)=0$。但 $H$ 不可能是零多项式。若恒等为零，两边最高次系数绝对值相等，便有
$A|\operatorname{lc}p|^k=B|\operatorname{lc}q|^k$，与 $A<B,\gcd(A,B)=1,AB\mid L$ 矛盾。

记 $\operatorname{tc} H$ 为去掉所有零低次项后的第一个非零系数。整数根 $t>0$ 必整除 $|\operatorname{tc}H|$。取所有四元组的正因子集合之并，忽略恒零的 $H$（Lean 中零的 divisors 为空），得到仅由 $k,i,j,P,Q$ 决定的有限集 $\mathcal D_{ij}(P,Q)$。于是

$$
M_m=M_n\quad\Longrightarrow\quad t\in\mathcal D_{ij}(P,Q).
$$

这覆盖 $t$ 在 (5) 以下的情况。若每格为整数多项式 $P_{ij}(t)$，任意非常数格子的行列乘积都非常数，因为实际取值为正，不存在零多项式因子。可同时取所有这些格子对应集合的交集。对固定的多项式族，交集中的正参数再按第 4 节检验正性、互素性和行列等式，可精确判定该族是否有反例。整个参数族已经降到有限判据，但没有证明每个族的交集均为空。

**任意矩阵的单格版。** 取 $t=U_{ij}$，
$P(T)=T\prod_{\ell\ne j}U_{i\ell}$，
$Q(T)=T\prod_{\ell\ne i}U_{\ell j}$。
这样只看同一行列的其余 $2k-2$ 格就能得到当前格的有限候选集，无需给全表共同参数。各格仍相互依赖，不能由逐格有限推出全体矩阵有限。

见 [Path](../LeanSmallProblems/Erdos677/Path.lean) 的 root_dvd、nonzero、parameter、margins 和 [Restriction](../LeanSmallProblems/Erdos677/Restriction.lean) 的 allowed、restrict、family、single。这里未枚举参数、因子或矩阵。

## 4. 任意互素表的精确检验和起点个数

记指定表 $u$ 的行列乘积为 $\widehat R_i,\widehat S_j$，总积为 $W_u$。对**任意**起点，两段相等且真实矩阵恰为 $u$，当且仅当以下 $2k$ 个等式成立

$$
\boxed{m+i=\gcd(m+i,L)\widehat R_i,\qquad
n+j=\gcd(n+j,L)\widehat S_j.} \tag{6}
$$

反向证明用单段恒等式 $M_m=L\prod_i(x_i/\gcd(x_i,L))$，它来自把同一段同时放在左右两侧。故 (6) 给出两段的最小公倍数都是 $LW_u$，此时真实矩阵与目标表的行列乘积相同。对两张表各用 $\gcd(R_i,S_j)=U_{ij}$ 即逐格恢复。

对指定表先用上一轮中国剩余解码得到 $m_0,n_0\in[0,W_u)$。相等时 $m+k\le W_u$，所以只需在这对代表元上检验分离、(6) 和任意附加谓词 $\mathcal P$。这消除了直接重算全表的步骤。见 [Reconstruct](../LeanSmallProblems/Erdos677/Reconstruct.lean) 的 entry、line_product、recover_iff、direct。

**没有相等或全表大小条件时**，任何真实实现仍有 $m=m_0+W_u a,\ n=n_0+W_u b$。若 $n+k\le m\le H$，则 $0\le b\le a\le q=\lfloor H/W_u\rfloor$，所以至多有

$$
\frac{(q+1)(q+2)}2
$$

对起点。给定任意附加条件，保留三角形中满足分离、高度、真实矩阵和附加条件的项即可。撤掉高度后，若有一次真实实现，固定 $n$，沿 $P_n^2$ 周期能得到无穷多个右起点，甚至都违反全表大小界。这里没有断言任意额外非周期谓词也会保留。见 [Count](../LeanSmallProblems/Erdos677/Count.lean) 的 count、infinite。

对可判定的附加要求，上述有限判据可作为算法。任意逻辑谓词则只有充要条件，不能一概要求算法决定。例如给定一个已知可行的有限高度局部实例，把附加谓词取为某段程序是否停机，统一决定存在性就能决定停机问题。

## 5. 严格高度界、空集和未通过的格子

记 $B_0=FLW$，以下弱幂界指 $(m+1)^k\le B_0$。固定 $u$，令 $\mathcal P$ 为任意联合条件。高度最小值只在至少有一对满足分离、真实矩阵和 $\mathcal P$ 的起点时定义。

**短区间定理。** 弱幂界本身就推出

$$
\boxed{m<\max(16k,W).} \tag{7}
$$

因为 $FL\le (16k)^{k-1}$。$k=1$ 单独成立，$k\ge2$ 用 $L\le4^k\le16^{k-1}$ 与 $F\le k^{k-1}$。故一旦 $W\ge16k$，即使没有通过任何格子检验，满足弱幂界的实现也只能是解码的一对。若 $W<16k$，全部例外都在 $m<16k$。结合第 4 节的三角形可得有限判据，适用于全部指定表。

**最小高度。** 目标族非空时，$(H_{\min}+1)^k>FLW_u$ 当且仅当上述候选范围内没有满足弱幂界及所有要求的实现。若目标族为空，全称严格不等式为真，不能给不存在的最小起点赋值。见 [Short](../LeanSmallProblems/Erdos677/Short.lean) 的 cutoff、short、weak_direct 和 [Count](../LeanSmallProblems/Erdos677/Count.lean) 的 all_strict。

**通过量。** 对任意格集 $J$，用[前篇第 5 节](erdos677-height.md)的 $Q_J$ 表示实际通过的素数幂乘积，令 $C_*=\max(A,B)$。本轮不要求 $A<B$，也不要求区域中每一格完全通过。若

$$
Q_J(m+1)^k>C_*L(m+k)^k, \tag{8}
$$

则弱幂界足以推出相等。由 Signal.score_mod，$AP_m,BP_n$ 模 $FWQ_J$ 同余，而弱幂界和 (8) 保证它们都严格小于此模数。若有任何格子失败，必有严格幂界或者 $Q_J(m+1)^k\le C_*L(m+k)^k$。因而在已有独立排除证书的情形，只要 (8) 成立即可推出严格幂界。例如可用 (5)、单格因子集合不含指定值或任一窗口必要条件失败。没有 (8) 时仍可使用 (7)，不能由一次失败单独推出严格幂界。

**高处的精确结论。** 若 $m+1\ge65k$，则

$$
M_m=M_n\iff\text{全部格子通过且 }(m+1)^k\le FLW.
$$

全表通过给出 $Q=W$。由 $C_*\le L\le4^k$ 和 $64k(m+k)<(m+1)^2$ 可得
$F C_*L^2(m+k)^k<(m+1)^{2k}$，再用弱幂界得到 (8)。见 [ScoreHeight](../LeanSmallProblems/Erdos677/ScoreHeight.lean) 的 promote、failure、high 和 [Short](../LeanSmallProblems/Erdos677/Short.lean) 的 split。对全部格子通过的目标族，弱幂界有实现当且仅当解码后满足分离、(6) 及附加条件，或者在 $m+1<65k$ 的短区间已有满足全部要求和弱幂界的实例。前一项不需额外高度下限。

## 6. 余因子最优值

在[邻项素数幂检验](erdos677-lift.md)中，令 $N\ge1$，给定非负整数代价 $w(p,e)$，定义

$$
c_w(N)=\min_{p\text{ 素},\ e\ge0,\ p^e\mid N}\frac{N}{p^e}w(p,e).
$$

指数零处理 $N=1$。$w=1$ 时，就是除去最大素数幂后的余因子，$N=1$ 时取 1。对两邻项的最佳共同上限恰为
$C_0(Y)=\max(c_1(Y-1),c_1(Y+1))$。在 $k\ge2,\ d=m-n\ge k,\ X=m+n+k+1$，取 $Y=d$ 或偶数 $k$ 下的 $Y=X$，高度上界成为
$X\le32Z_0^2 C_0(Y)^2 L^9$，其中 $Y=d$ 时 $Z_0=2Lk$，否则为 1。这里最优指给定邻项下可选素数幂的最小共同余因子，不声称常数 32 或 $L$ 的指数最优。

更精确地，取 $w=1$ 当 $e=1$ 或 $p>2L^2$，其余取 $2L^3$。写 $H=L^3(m+n+2k)$，则某邻项 $N$ 含满足原大素数幂条件的幂，当且仅当 $N^2>c_w(N)^2 H$。因此相等时至少一邻项满足反向弱不等式。见 [Optimum](../LeanSmallProblems/Erdos677/Optimum.lean) 的 best_iff、both_iff、optimal_height、trigger、weighted_alternative。

不存在针对任意正整数邻项的统一有限常数。取 $Y-1=N(N+1)$，由互素性，任一素数幂只能落在一个因子里，除去后至少还剩 $N$。这是一般输入的纸笔反例，不蕴含存在这种形式的真实反例。

## 7. 结式与有效列数的 Lean 进展

用 $F_0=A\prod_{\ell=1}^k(X+\ell)-B\prod_{\ell=1}^k(Y+\ell)$，在 $\mathbb Z[X][Y]$ 构造
$R(X)=\operatorname{Res}_Y(F_0,G)$。以下步骤已验证。

1. 区间相等推出 $F_0(m,n)=0$。若 $F_0$ 在 $\mathbb Q(X)[Y]$ 不可约，$G\ne0$ 且 $\deg_Y G<\deg_Y F_0$，则映入分式域后的两个多项式互素，结式非零。
2. Sylvester 结式的贝祖恒等式推出，共同零点必使 $R(m)=0$，所以 $m>0$ 时 $m\mid|\operatorname{tc}R|$。直接检验 $m\nmid|\operatorname{tc}R|$ 就足以排除共同零点，可替代不可约性加大高度的路线。$R=0$ 时不能通过这个检验。
3. 令 $G$ 总次数至多 $D$、系数绝对值之和至多 $B_*$。若 $m,n\le x,\ x>0$，则 $|G(m,n)|\le B_*x^D$。若某格有整数多项式恒等式

$$
G=F_0 Q+\sum_{\ell=0}^{s}(X+i)^\ell(Y+j)^{s-\ell}T_\ell,
$$

则 $g_{ij}^s\mid G(m,n)$。该条件可以逐格取不同阶数。上述结果一起生成原来的 Factors.Cert 或 MatrixLaw.witness。

4. 对任意列集及其补集有相应证书时，令 $x=m+i,\ r=|J|,\ s=kh$。单行容量 $K_x(J)=\operatorname{lcm}_{y\in J}\gcd(x,y)$ 满足
$K_x(J)^{kh}\le B_*x^{hr+k-1}$ 及 $x^{hr}\le B_*x^{k-1}K_x(J)^{kh}$。有效列数可以随样本改变。

见 [Resultant](../LeanSmallProblems/Erdos677/Resultant.lean) 的 value、on_curve、res_ne、obstruction、avoid_dvd、avoid 和 [Jets](../LeanSmallProblems/Erdos677/Jets.lean) 的 estimate、jet_dvd、from_irred、row_cert、matrix_cert、effective。**尚未完成**[原纸笔推导](erdos677-factors.md)中一般曲线不可约性的完整形式化、从系数盒自动构造全部局部恒等式、统一的结式范数上界。这里不把证书的存在当作已证明的普遍事实。

## 8. 先取内极限

若对每个 $\varepsilon>0$，外层最终对所有 $h$ 有 $|f(m,h)|<\varepsilon$，则对任意非退化内滤子，外层的 $\liminf_h f(m,h)$ 与 $\limsup_h f(m,h)$ 都趋零。无需假设普通内极限存在。最坏有界权的精确大小为 $\sum_z|a_z|$，取符号权达到，故这也是一致趋零的充要控制量。见 [Envelopes](../LeanSmallProblems/Erdos677/Envelopes.lean) 的 oscillation、worst。

若要求普通迭代极限无条件存在，这个要求不成立。纸笔例子 $f(m,h)=(-1)^h/(m+1)$ 对 $h$ 一致趋零，但每个固定 $m$ 的内极限都不存在。若连一致性也去掉，$f(m,h)=\mathbf 1_{h\ge m}$ 的两种迭代极限分别为 0 和 1。原问题中把高度条件直接去掉所需的算术一致估计仍未知。

## 9. 验证和研究边界

定向构建 14 个模块，含更新后的 Scale。逐项核验 63 个引理与定理的公理，其中 59 项为本轮新增。只使用标准公理。Lean LSP MCP 的 lean_diagnostic_messages 对 14 个文件均返回空诊断，lmcp 返回后清理时报事件循环关闭。未运行参数或候选枚举，未做独立复核或优先权认定。主文件原有的 erdos_677 仍含占位证明，未用于本轮结果。

现在要排除的是同时满足 (6)、全部格子的单格因子约束、全部窗口余量关系的互素表。由 (6) 本身已等价于真实实现且相等，其他必要条件能否更早产生矛盾，还需要独立论证。特别是不能由逐格候选有限推定整张表有限，也不能将一般严格高度界用作证明自己的前提。
