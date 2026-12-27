# Erdős 677 的任意两段与缺额下界

[平方和定理](erdos677-energy.md)可以去掉单向整除条件。精度的变化只由一个数控制。本文为纸笔证明。

设 $k\ge2,\ m\ge n+k,\ n\ge0$ 为任意整数。记 $H=\log m$，$L=L_k$，$M_x=\operatorname{lcm}(x+1,\ldots,x+k)$，$P(x)=\prod_{i=1}^k(x+i)$。令
$$
 G=\gcd(M_m,M_n),\quad V=M_m/G,\quad D=M_n/G,\qquad
 a=1+\frac{\log V}k,\quad H'=H/a .
$$
这里 $V$ 是右段缺少左段支持的因子。对 $z=(i,j)\in[k]^2$ 写 $g_z=\gcd(m+i,n+j),\ U_z=g_z/\gcd(g_z,L)$。任取 $U_z\le W_z\le g_z$。

**定理。** 有绝对常数 $C$ 使
$$
 \boxed{\quad \mathcal E(W)=\sum_z\left(\log W_z-\frac Hk\right)^2
       \le CkH(k+\log V).\quad}                                      \tag{1}
$$
因此 $\log V\ge \mathcal E(W)/(CkH)-k$。若从镜像内容 $E_z=g_zg_{\bar z}$ 得到 $\tfrac12\log E_z$，也可直接代入该下界。对数平方和足够大就强迫右段有真实缺额。只要 $H/(k^2+k\log V)\to\infty$，即使没有整除关系，空格比例仍趋于零。

## 1. 恢复两个基础输入

每段均有 $L\mid M_x$。由[互素分解](erdos677-packets.md)及 $\operatorname{lcm}_z g_z=G$，有
$$
 L\prod U_z=G,\qquad M_m=VL\prod U_z,\qquad
 kH-O(k\log(2k))-\log V\le\sum\log U_z\le 2kH .                     \tag{2}
$$
由 $P(x)T_x=(k-1)!M_x,\ T_x\mid L$，可将 $A:B=D T_m:V T_n$ 约成既约比，得
$$
 1\le A<B,\quad A P(m)=B P(n),\quad B\mid LV,\quad\log B=O(ak).
$$
若先指定任意乘积方程 $A P(m)=B P(n)$，反向有 $V\mid B T_m$，因为 $A M_m T_n=B M_n T_m$ 且 $(V,D)=1$。所以 $k+\log V$ 与 $k+\log B$ 在既约时相差至多绝对常数倍。特别是 $B\le\exp(O(k))$ 的乘积解都满足原阶平方和界，无需知道两段最小公倍数孰大。

这里的 $A:B$ 是乘积比 $P(n):P(m)$。[镜像笔记](erdos677-mirror.md) 对严格五系数分支使用的实际周期损耗比是 $T_m:T_n$。两比相同当且仅当 $D=V=1$。故即使两边都能取到小系数，也不可在失败候选上直接互换。

[JetDefect](../LeanSmallProblems/Erdos677/JetDefect.lean) 的 `total`、`reduced_ratio` 分别证明精确的共同部分分解与既约乘积比的整除上界。其 `cost` 把[局部首项总量](erdos677-first-coefficient.md)中的高度不等式推广到右端额外乘以 $V$ 的任意两段版本。以下解析部分未形式化。

以下把对数质量与所有对数大小估计都除以 $a$，目标是证明
$$
 \sum_z\left(\frac{\log U_z}{a}-\frac{H'}k\right)^2\ll k^2H'.          \tag{3}
$$
乘回 $a^2$，再用[平方和 §2 式 (5)](erdos677-energy.md)补回任意低层即得 (1)。下面逐项检查改变假设所影响的步骤。

## 2. 高处 $H'\ge C_0 k^2$

沿用[平方和 §1](erdos677-energy.md)。交数上界与绝对不可约性只需 $0<A<B$，没有变化。局部整基换元的系数由 $\exp(O(k))$ 增到 $\exp(O(ak))$，因为初始线性项去掉公共因子后至多为 $B2^k$。同一形式递推给出每阶 $h\ge1$ 代价 $O(akh)$。分块基的系数代价不会增加。因此对数高度 $J$、次数 $D_0$ 的非零分块式若在大点为零，用 (2) 除以 $a$ 得
$$
 kH'-O(k\log(2k))-k
 \le k^2 J/a+O(k^2(D_0+k)).
$$
这就给出 (4) 的对应版本，条件改为 $H'\ge C_1k(k+J/a+D_0)$。

对 $Q=\sum e_z^2\le c^2 H'$，上侧每行在除以 $a$ 前的代价为 $O(ak(h+1))$。取 $\log b_0\asymp a(1+Q/k)$，即得到相同的次数和 $J/a$ 界。实际点的局部参数赋值仍等于 $\nu_p(U_z)$，因为采用整可逆换元。

下侧改用 $q=(LV)^3$，$t=T/q$，仍取 $T(X)=\binom{X+k}k$。由于 $B\mid LV$ 且 $C_i\mid L$，两个反演右端 $q/C_i^2,qA/(BC_i^2)$ 仍为整数。逆矩阵第 $h$ 项代价 $O(ak(h+1))$。取 $J_0=C_4 a(k+Q/k)$，各输入盒的边长改为 $\lfloor\exp(J_0-C_3 akv)\rfloor$。同一计数给出非零主部，实际最大极点阶 $s\le J_0/(C_3 ak)$，清分母后 $J/a\ll k+Q/k$。

**分母核对。** 令 $l'=\nu_p(LV)$。若 $b=\nu_p(T(m))>3l'$，由 $T(m)\mid M_m$ 和 (2)，存在唯一格满足 $\nu_p(U_z)\ge b-l'>2l'$。因此两个缩放坐标都在 $p\mathbb Z_p$，且 $0<\nu_p(t(m))=b-3l'\le\nu_p(U_z)$。若 $b\le3l'$，直接用 $q/T(m)$ 的整性。故分母仍整除 $\prod U_z^{e_z}$，并未把 $V$ 按每格重复计入。

两侧的实绝对值估计除以 $a$ 后，用 $\log(2m)/a\le H'+\log2$、$\log T(m)/a\ge kH'-k\log k$，得到
$$
 \left|\sum_z e_z\left(\frac{\log U_z}{a}-\frac{H'}k\right)\right|\ll kH'.
$$
按偏差选阶，(2) 保证取整损失至多 $2kH'$，这就证明了高处的 (3)。

## 3. 中低高度 $H'\le C_0 k^2$

沿用[中低高度证明](erdos677-low-energy.md)的阈值和分组，全部 $H$ 换成 $H'$，$x_z=(\log U_z/a-H'/k)_+$。有 $x_z\le H'$ 和 $\sum x_z\le2kH'$。只需复核其 (2) 的分层计数和 (5) 的插值界。

**分层。** 若 $x_z>\lambda$ 且 $t=\lceil H'/\lambda\rceil$，则 $U_z^t>m$。原分层计数所需的 $4t\le k,\ 1000t^2\log(ek/t)\le H$ 已由对 $H'$ 的条件保证。若区间下端 $\lambda_0=A_0\sqrt{H'\log(2+k/\sqrt{H'})}$ 大于 $H'$，无需计数。否则可取 $A_0$ 足够大使 $H'\gg\log(2k)$，且下界常数可任意增大，因 $H'\ge k$ 时显然对充分大的 $k$ 成立，$H'<k$ 时用 $\lambda_0\le H'$。有界的 $k$ 在此处直接用 $x_z\le H'\le C_0k^2$。

[分层计数 §2](erdos677-multiscale.md)中仅过大点直线的比例界用到单向整除。若本原方向为 $(u,v),\ 1\le v<u\le k$，每个不被 $u$ 整除的右段项 $x$ 都满足 $\gcd(x,M_n)\mid L_{2uk}$。因此 $x\mid V L_{2uk}$，因为 $x/\gcd(x,M_n)\mid V$。至少有 $\lfloor k/2\rfloor$ 个这样的项。将它们的最小公倍数取一次，由[行损失界](erdos677-cuts.md)得
$$
 \lfloor k/2\rfloor H\le \log((k-1)!)+\log V+2uk\log4.
$$
因 $\log V\le ak$ 且 $H=aH'$，上式给 $u\gg H$。故所需计数界仍成立，末项 $k/H$ 可放宽为 $k/H'$。

**低次插值。** 只有第一阈值 $T_0=Ck^2/\sqrt{H'}<H'$ 时才需要本步。此时 $H'\gg k^{4/3}$。设 $\xi=(A/B)^{1/k}$。若次数小于 $k$，[分数次幂余项 §2 式 (6)](erdos677-fractional-tail.md)给 $\log(n+1)\ll k\log(2k)+ak$，再由 $m\le B^{1/k}(n+k)$ 得 $H'\ll k\log(2k)$，矛盾。故次数为 $k$。即使 $\xi$ 很小，仍有 $|n-\xi m|\le k$，且 $0<\xi<1$。

取 $R=H'/k,\ D_0=\lfloor\beta R\rfloor,\ J=aR/4$，用所引笔记中按最高次归一化的二项式基。结式下界的对数为
$$
 -kJ-O(ak D_0+k\log(2k)),
$$
因为 $B^{\deg P_*}$ 的对数至多 $O(ak D_0)$。归一化误差对数至多 $-H+J+O(\log(2k))$，这里的乘积用 $|\xi|\le1$ 作绝对误差估计，无需下界。取 $\beta$ 充分小仍保证非零。格上第零项代价不变，第 $h\ge1$ 项代价至多 $O(a(D_0+kh))$。因此抽屉计数两侧的对数统一除以 $a$ 后，原来的两个预算条件足够，给出
$$
 \sum_z e_z\log U_z/a\le 2D_0H'.
$$
余下的分组、示性函数与取整只涉及 $H',x_z,\log U_z/a$，故逐式得到 (3)。这完成所有高度的证明。

## 4. 用于三行候选时的界限

若只知道一组候选的两段公因数、镜像读数或线性观测，分别用平方和、镜像平均或[联合权重式 (6)](erdos677-energy.md)可得 $k+\log V$ 的下界。它们给出了具有同一精度损失的三个版本。一旦该下界严格超过 $k$，就足以否定单向整除。反过来，平方和小并不能保证 $V=1$，这一估计没有恢复整除的充要条件。

与[严格五系数的缺额二择一](erdos677-mirror.md)相结合，在其真实周期、高度及精度假设下，排除 $V=1$ 之后，两侧各须有至少十种严格超额素数。此处仍需一个能强迫三行唯一候选违反质量约束或直接违反最高幂整除的独立论证。
