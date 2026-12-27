# Erdős 677 的任意高度平方和定理

设 $k\ge2,\ n\ge0,\ m\ge n+k$ 为整数，$H=\log m$，$M_a=\operatorname{lcm}(a+1,\ldots,a+k)$，$L=\operatorname{lcm}(1,\ldots,k)$。只假定 $M_m\mid M_n$。写
$$
 z=(i,j)\in[k]^2,\quad g_z=\gcd(m+i,n+j),\quad U_z=g_z/\gcd(g_z,L).
$$

**定理（纸笔）。** 存在绝对常数 $C$，在任意高度，对任意逐格选取的实数 $U_z\le V_z\le g_z$，有
$$
 \boxed{\displaystyle \mathcal E(V)=
 \sum_z\left(\log V_z-\frac Hk\right)^2\le Ck^2 H.}                     \tag{1}
$$
等价地，对同一张表的任意实权重 $w$ 同时有
$$
 \left|\sum_z w_z\log V_z-\frac Hk\sum_z w_z\right|
 \le \sqrt C\,k\sqrt{H\sum_z w_z^2}.                                  \tag{2}
$$
正向是 Cauchy–Schwarz，反向取偏差本身为权重。权重可以看完矩阵再选。任意多个观测都针对同一有限网格，包含无限指标族，不要求权重跨指标可和。若还要对观测求和，需另给收敛或有限支撑条件。

## 1. 高处的整数阶数定理

先设 $H\ge C_0 k^2$，$C_0$ 是充分大的绝对常数。记 $d_z=\log U_z-H/k$。对任意非负整数 $e_z$ 记
$$
 r=\sum_z e_z,\qquad Q=\sum_z e_z^2 .
$$
存在绝对常数 $c>0$，使
$$
 \boxed{Q\le c^2H\quad\Longrightarrow\quad
 \left|\sum_z e_z d_z\right|\ll kH.}                                \tag{3}
$$
不限制支撑，不要求各格同阶。证明使用两种矩阵。正阶消失的条件按行计算系数大小，负阶主部则按列改变整数盒的边长。

### 共用的非零性

沿用[格集质量 §1](erdos677-joint-mass.md) 的
$B_a(X)=\binom{X+k}a,\ T=B_k(X)$，有 $T(m)\mid M_m$ 及 $A T(m)=B B_k(n)$，$1\le A<B\le L,\ B\mid L$，取既约比。对非零式
$$
 G=\sum_{\ell\ge0,\ 0\le a,b<k}c_{\ell ab}T^\ell B_a(X)B_b(Y),
 \qquad c_{\ell ab}\in\mathbb Z
$$
只用有限项，设 $D=\deg G,\ J=\log(2+\max|c_{\ell ab}|)$。不同指标给出不同的最高次单项式。该笔记证明
$$
 H\ge C_1 k(k+J+D)\quad\Longrightarrow\quad G(m,n)\ne0.              \tag{4}
$$
具体地，若大点消失，则[格上首个非零系数](erdos677-first-coefficient.md)被 $U_z$ 整除，[交数预算 §1](erdos677-extra-rows.md) 将其对数控制在 $J+O(D+k+kr_z)$，$\sum r_z\le kD$。这迫使 $kH-O(k\log(2k))\le k^2 J+O(k^2(D+k))$。由此取得的 $C_1$ 与 $C_0,c$ 无关。

### 上侧，沿曲线消去前若干项

令 $u=\lceil r/k^2\rceil$，取 $0\le\ell\le u$，共 $N=(u+1)k^2\ge r+k^2$ 个系数。在每格用[交数预算 §1](erdos677-extra-rows.md) 的整系数参数，令前 $e_z$ 个系数消失，共 $r$ 个整数线性条件。第 $h$ 项从 $h=0$ 起算。因 $T$ 无常数项，只有 $\ell\le h$ 的列有贡献。每行至多 $(h+1)k^2$ 个非零项，绝对值至多 $\exp(O(k(h+1)))$，由所引分块估计对单项取次数 $(h+2)k$ 即得。

每个未知数取 $0,\ldots,b_0$，$b_0\ge1$。输出数的对数至多
$$
 r\log b_0+O\left(k\sum_z\sum_{0\le h<e_z}(h+1)\right)
 \le r\log b_0+O(kQ).
$$
取 $\log b_0\asymp 1+Q/k$，常数充分大，两组不同输入同值。取差得所需非零 $G$，有 $J\ll 1+Q/k$，$D\le (u+2)k\le\sqrt Q+3k$。先取 $c$ 充分小再取 $C_0$ 充分大，(4) 适用。

对每个 $p\mid U_z$，实际点位于相应整系数分支，参数赋值正是 $\nu_p(U_z)$。由消失阶及 $U_z$ 两两互素，
$$
 \prod_z U_z^{e_z}\mid G(m,n).
$$
又 $D\le r/k+3k$，故
$$
 \sum_z e_z\log U_z\le\log|G(m,n)|
 \le D(H+\log 2)+J+\log N\le rH/k+O(kH).
$$

### 下侧，用同一曲线的主部逆插值

若 $r<2k^2$，直接用 $rH/k\le 2kH$。否则令
$$
 r_0=\lfloor r/k^2\rfloor-1,\qquad q=L^3,\qquad t=T/q.
$$
由[格集质量 §2](erdos677-joint-mass.md)，在乘积曲线上用 $t$ 为所有格的局部参数，令 $X_i(t),Y_j(t)$ 为相应分支。矩阵 $E(t)_{z,ab}=B_a(X_i(t))B_b(Y_j(t))$ 与其逆都是整系数级数矩阵，且逆矩阵的 $h$ 次系数绝对值至多 $\exp(C_2 k(h+1))$。

给每格指定 Laurent 主部 $b_z(t)=\sum_{v=1}^{e_z} b_{z,v}t^{-v}$，列向量记为 $b(t)$。令
$$
 \sum_{w\ge1} c_w t^{-w}=[E(t)^{-1}b(t)]_{<0}.
$$
要强制 $c_1,\ldots,c_{r_0}$ 全零，共 $r_0 k^2\le r-k^2$ 个方程。取绝对常数 $C_3>C_2+1$，再取充分大的 $C_4$，令
$$
 J_0=C_4(k+Q/k),\qquad
 0\le b_{z,v}\le \left\lfloor\exp(J_0-C_3kv)\right\rfloor .
$$
允许有的坐标只能取零。输入数的对数至少为
$$
 rJ_0-C_3 k\sum_z e_z(e_z+1)/2\ge rJ_0-C_3kQ.
$$
每个 $c_w$ 的条目绝对值至多 $r\exp(J_0)$，因为从 $v\ge w$ 引入的增长至多为 $\exp(C_2 k(v-w+1))$。所以所指定输出数的对数至多 $r_0 k^2(J_0+\log(3r))$。用 $r\le k\sqrt Q,\ r\le Q$ 得 $r\log(3r)\ll kQ$。故输入严格更多。取差得到非零 $b$，其主部向量变换后仍非零，因为乘回 $E$ 再取负次部分即恢复 $b$。

设 $s$ 是差向量 $b$ 中实际出现的最高极点阶。上述盒自动给出 $1\le s\le J_0/(C_3 k)$。这一步同时限制了随后清分母的次数，无需预先限制 $\max e_z$。取
$$
 R(X,Y)=\sum_{w=r_0+1}^{s}(q/T)^w\sum_{a,b}(c_w)_{ab} B_a(X)B_b(Y).
$$
$T^s R$ 非零且属于 (4) 的分块形式，$D\le (s+2)k,\ J\ll J_0+\log(3r)+ks\ll k+Q/k$。这里用 $\log(3r)\ll k+Q/k$。仍可先取 $c$ 充分小，再取 $C_0$ 充分大，保证 (4)，故 $R(m,n)\ne0$。

**分母只取实际格的阶数。** 对任意素数 $p$ 写 $l=\nu_p(L)$。若 $\nu_p(T(m))\le3l$，则 $q/T(m)$ 是 $p$ 进整数。否则由 $T(m)\mid M_m=L\prod U_z$，存在唯一的格 $z$ 满足
$$
 \nu_p(g_z)=l+\nu_p(U_z)\ge\nu_p(T(m))>3l,\qquad
 0<\nu_p(t(m))\le\nu_p(U_z).
$$
此处直接知道 $t(m)\in p\mathbb Z_p$，所以所引 §2 中用来保证这一点的充分条件 $\nu_p(g_z)>4l$ 可省。其两个缩放坐标的分母 $LC_i,LC_j$ 均整除 $L^2$，坐标同在 $p\mathbb Z_p$ 内，单射性给出正确分支。在此分支上 $R$ 的负次部分恰为 $b_z$，其余为收敛的整系数级数。因此 $R(m,n)$ 的既约分母整除 $\prod_z U_z^{e_z}$。

用 $\log T(m)\ge kH-k\log k$ 及 $r_0+1=\lfloor r/k^2\rfloor\le s$，得
$$
 \begin{aligned}
 -\sum_z e_z\log U_z &\le\log|R(m,n)|\\
 &\le 2k(H+\log2)-(r_0+1)\log T(m)+O(J_0+ks+\log(3r))\\
 &\le -rH/k+O(kH).
 \end{aligned}
$$
这里 $sk\log k\ll(k+Q/k)\log k\ll kH$。两侧合并即为 (3)。

## 2. 去掉阶数、支撑及高度限制

**自适应阶数。** 取 $x_z=(\pm d_z)_+$，两种符号分别处理。写 $V=(\sum_z x_z^2)^{1/2}$，若非零，选
$$
 e_z=\left\lfloor c\sqrt H\,x_z/V\right\rfloor .
$$
则 $Q\le c^2 H$。由 $L\prod U_z=M_m\le(2m)^k$ 及 $U_z\ge1$，两种情形都满足 $\sum x_z\le2kH$，故 (3) 给出
$$
 c\sqrt H\,V\le \sum_z e_z x_z+\sum_z x_z\ll kH.
$$
平方后相加即为 (1) 的 $U$ 版本。整个证明只需对同一张表选择两组有限阶数。反向由 (1) 对 $e$ 作 Cauchy–Schwarz 立即得 (3)，并得到任意 $Q$ 的界 $O(k\sqrt{HQ})$。

**中低高度。** 一旦高处证明中的绝对常数 $C_0$ 固定，[中低高度证明](erdos677-low-energy.md) 覆盖 $H\le C_0 k^2$。该证明的依赖顺序为分层计数控制小偏差、缩放最高次项和一元结式保证低次插值非零、将零阶和高阶的代价分开、最后对大偏差分配不同阶数。其常数仅依赖 $C_0$，在此也是绝对常数。两部分都只需单向整除。

**补回小素数的全部低层。** 其实对任意两个长度 $k$ 的正整数区间都有
$$
 \sum_z\log^2\gcd(g_z,L)\ll k^2.                                   \tag{5}
$$
为证，令 $d,e$ 为不超过 $k$ 的素数幂，权重 $\Lambda(p^a)=\log p$。展开平方，令 $l=\operatorname{lcm}(d,e)$，则同一格两次命中的格数至多 $(1+k/l)^2\le 2+2k^2/l^2$。常数项合计至多 $2(\log L)^2\ll k^2$。其余项中不同底素数的和除以 $2k^2$ 后至多 $(\sum_{j\ge2}\log j/j^2)^2$，同底的至多
$$
 \sum_p(\log p)^2\sum_{a\ge1}(2a-1)p^{-2a}<\infty.
$$
因此 (5) 成立。用 $0\le\log(V_z/U_z)\le\log\gcd(g_z,L)$ 及 $H\ge\log2$ 即得完整的 (1)。这一步允许各格任意保留部分低层，且不要求各格使用同一截断。

## 3. 联合约束与排除条件

**相对误差和占用率。** 对任意 $\epsilon>0$，
$$
 \#\{z:|\log U_z-H/k|\ge\epsilon H/k\}\le Ck^4/(\epsilon^2 H).
$$
空格 $U_z=1$ 至多 $Ck^4/H$ 个。因不同格互素，再去掉至多 $\pi(k)$ 格，剩下每格可选互不相同的 $p>k$。因此沿 $k\to\infty,\ H/k^2\to\infty$ 的序列，几乎全部格含有这样的素数，且几乎全部格满足 $U_z=m^{(1+o(1))/k}$。若 $H/k^4\to\infty$，则每格都满足同一渐近式，包括未截断的 $g_z$。隐常数还未显式化。

**不同方向的共同约束。** 写 $d_z(V)=\log V_z-H/k$。对任意实向量族 $w_\alpha$，令 $b_\alpha=\sum_z w_{\alpha z}d_z(V)$。则每个有限子族和每一组实数 $c_\alpha$ 满足
$$
 \left(\sum_\alpha c_\alpha b_\alpha\right)^2
 \le Ck^2 H\sum_{\alpha,\beta}c_\alpha c_\beta
       \sum_z w_{\alpha z}w_{\beta z}.                               \tag{6}
$$
这恰好刻画只保留 (1) 后的观测可行性。给定抽象读数满足 (6)，零向量的每个表示都读作零，故得到观测张成空间上范数至多 $\sqrt C k\sqrt H$ 的线性泛函。由有限维内积表示定理，该空间内存在唯一表示向量，正是所有实偏差解中范数最小者。无限多个观测也成立，因为张成空间至多 $k^2$ 维。这里未要求还原的向量来自正整数区间。

当各权重为格集的示性函数时，右端只需交集大小。对不交非空的组 $S_\alpha$，取 $c_\alpha=b_\alpha/|S_\alpha|$ 得
$$
 \sum_\alpha\frac{(\sum_{z\in S_\alpha} d_z(V))^2}{|S_\alpha|}\le Ck^2 H .
$$
因此行列、窗口、任意删格和任意多方向都可同时使用。对[三行恢复](erdos677-mirror.md) 的镜像内容 $E_z=g_zg_{\bar z}$，取 $\log E_z/2$ 作读数，平方和仍然满足 (1)，因为与镜像取平均不增二范数。

**逐格上限和下限。** 若一组辅助关系同时给出 $0<a_z\le V_z\le b_z$，则必有
$$
 \boxed{\sum_z\left((\log a_z-H/k)_+^2+(H/k-\log b_z)_+^2\right)\le Ck^2H.} \tag{7}
$$
例如对 $U_z$，可用不同辅助式在同一格的非零首项公因数作 $b_z$，也可以合并[局部指数上限](erdos677-cell-jet.md)。未读到额外信息的格取 $a_z=1,b_z=m$ 即可。若有 $s>0$ 格对某个 $\eta>0$ 满足 $b_z\le m^{(1-\eta)/k}$，则 $H\le Ck^4/(\eta^2s)$。即使各格亏损幅度不同，(7) 也能把它们加在一起。

## 4. 把逐格可选值与方向读数放在同一判据里

给每格指定允许偏差的非空紧集 $K_z\subset\mathbb R$，例如对 $U_z$ 的有限候选取对数再减去 $H/k$。要求同一实表 $x$ 有 $x_z\in K_z$，满足读数 $\sum_z w_{\alpha z}x_z=b_\alpha$，且 $\sum x_z^2\le B_0$。实际应用先取 $B_0=Ck^2H$，也可用[任意两段的缺额界](erdos677-energy-defect.md)。对任意有限支撑的实系数 $c_\alpha$，令 $t_z=\sum_\alpha c_\alpha w_{\alpha z}$。则
$$
 \boxed{\quad 2\sum_\alpha c_\alpha b_\alpha
 +\sum_z\big(\operatorname{dist}(t_z,K_z)^2-t_z^2\big)\le B_0.\quad}      \tag{8}
$$
这是逐格将 $x_z^2$ 写成 $2t_z x_z+(x_z-t_z)^2-t_z^2$。取 $c=0$ 得 (7) 的区间版本。丢掉非负距离项，再沿每个方向优化倍数，得到 (6)。若只知每个读数在某区间，取 $c_\alpha b_\alpha$ 在该区间的下界仍给必要条件。联用不同观测前必须确认它们是对同一个 $x$ 的读数，尤其不可把原始公因数的对数直接当作截断后的读数。

**精确范围。** 对任意非空紧集 $K_z$，(8) 对所有 $c$ 成立当且仅当每格能选一个支撑在 $K_z$ 上的概率分布，使均值满足全部线性读数，且各格二阶矩之和不超过 $B_0$。每格至多三个支撑点即可。若各 $K_z$ 都是闭区间，直接取均值本身，得到实际实表的充要条件。

证明。先取有限组读数，令 $W$ 为行向量 $w_\alpha$ 组成的矩阵。每格取
$(y_z,q_z)\in\operatorname{conv}\{(u,u^2):u\in K_z\}$，由平面 Carathéodory 定理可取至多三点，且这是紧集。把所有
$(Wy,\sum q_z)$ 加上最后一维非负射线，得到闭凸集。若 $(b,B_0)$ 在外，严格分离给出一个线性泛函，在该点严格小于在此集上的下确界。末坐标系数非负。若为零，用原紧集上末坐标有界，可稍加一个正数而保持严格。归一后该泛函形如 $(v,q)\mapsto q-2c\cdot v$。在每格取下确界即得 (8) 严格失败。反向由配方后取期望。对任意多读数，各有限组满足时，所有约束都是同一有限个紧凸集之积中的闭条件，有限交性质给出同一组解。区间情形用 $y_z^2\le q_z$ 即可。

当 $K_z=[l_z,u_z]$，若找到 $c$ 使 $y_z=\min(u_z,\max(l_z,t_z))$ 满足线性读数，则 $y$ 的平方和最小，且任一可行 $x$ 满足
$$
 \sum_z y_z^2+\sum_z(x_z-y_z)^2\le\sum_z x_z^2 .
$$
因为逐格 $(y_z-t_z)(x_z-y_z)\ge0$，而 $\sum_z t_z(x_z-y_z)=0$。故这样的截断解唯一。

**不同方法的严格差别。** 取任意参数 $h>0$，要求 $x_1=h,\ x_2\in[-h,h],\ x_1+x_2=0$。逐格最低平方和为 $h^2$，只看线性读数为零。联合最低值为 $2h^2$，(8) 取总和读数的系数 $-h$ 即达等号。相反，若一格仅允许 $\{-h,h\}$ 且线性读数指定为零，等权分布在 $B_0=h^2$ 下通过 (8)，却没有单值解。因此整格的可实现性还要保留离散条件。这里是抽象反例，并未构造 Erdős 问题的碰撞。

## 5. 方法比较、验证和原题

* [全表交数](erdos677-extra-rows.md)先让大点处为零，再由分支上的首个非零项给上限。[格集质量](erdos677-joint-mass.md)利用同一个交数预算反证另一类辅助式在大点非零，然后用局部零点和极点分别控制上下侧。两者共享由乘积等式给出的光滑局部分支。下侧还要反演所有格的局部取值矩阵。
* 单独知道每个 $S$ 的读数误差为 $O(\sqrt{|S|})$，一般推不出绝对常数的平方和界。抽象向量 $v_j=j^{-1/2}$ 在任意 $S$ 上的和不超过 $2\sqrt{|S|}$，平方和随维数对数增长。减去均值后，子集界仍为 $O(\sqrt{|S|})$，平方和只减少至多 4。为此这里在插值时就允许每个格各选阶数。
* [文献核对 §2](erdos677-literature.md)所列 Kapre 命题 5 与逐格插值思路有重合，其满次数、给定误差和高度阈值须一并保留。此处从两种高度机制直接证明绝对常数的平方和，未调用其有限搜索或判定优先权。
* [JetMass](../LeanSmallProblems/Erdos677/JetMass.lean) 核验从整阶检验到正负偏差平方和的传递、实权重、例外数及空格数。[JetRead](../LeanSmallProblems/Erdos677/JetRead.lean) 核验 (8) 的必要方向、区间截断与已找到截断解时的最优性。两者没有预设主猜想成立。构造 (3)、估计 (5)、中低高度的结式与分层、闭凸分离的充分方向等均为纸笔推导。
* 真碰撞首先要满足 (1)。三行读数给出镜像和，对每一对格可将联合允许集合限制为与该和一致的真实分解，再与行列、局部指数与真实周期共用。若各镜像对的可行偏差为 $(s_z/2\pm t,s_z/2\mp t)$，其中 $s_z$ 是这对的偏差总和，则其平方和精确为 $s_z^2/2+2t^2$。只看镜像平均会漏掉后一项。下一步需要从独立的整除关系迫使这些不对称项或镜像平均项的总量严格越界，或直接排除所有可能的分解。下节针对指定乘积和逐素数约束给出精确最小值。当前未证明首例必失败。

## 6. 镜像两格保留整数条件后的精确最小值

取截断后的 $U_z$，设已知每个双点轨道的乘积 $P_o=U_zU_{\bar z}$ 和单点轨道的 $U_z$，可从[镜像恢复 §2](erdos677-mirror.md) 直接得到。要求所有这些不同轨道的正整数两两互素。把其中每个素数的全幂 $Q=p^e$ 视为不可拆的一项。在此基础上允许加入[矩阵分配 §1](erdos677-matrix.md) 中的任意容量、截断公因数读数和整数幂乘积等式。对每个 $Q$ 同时检验所有读数，保留合格的位置。目标含有总量外素数或某个 $Q$ 无合格位置时立刻无解，以下假设这些检验均通过。

双点轨道选定一个顺序。令 $A_o,B_o$ 分别为被迫落在第一、第二格的 $Q$ 之积，$F_o$ 为可任选方向的 $Q$ 之积，空积取一。由逐素数分配定理，**所有**可行分解恰为
$$
 (U_z,U_{\bar z})=(A_o d,B_oF_o/d),\qquad d\mid F_o,\quad (d,F_o/d)=1.
$$
各轨道的选择相互独立。令
$$
 s_o=\log P_o-2H/k,\qquad
 \delta_o=\min_{d\mid F_o,\ (d,F_o/d)=1}\left|\log\frac{A_o d^2}{B_o F_o}\right|.
$$
则精确的最小平方和为
$$
 \boxed{\displaystyle \sum_{o:\,|o|=2}\frac{s_o^2+\delta_o^2}{2}
 +\sum_{z=\bar z}(\log U_z-H/k)^2.}                                   \tag{9}
$$
配方后逐轨取最小即可，任取各轨道的极小因子即为实现。因而对这类指定数据，(9) 不超过给定预算就是包含整数条件的充要判据。另加任意实线性约束、限制整张表必须来自同一对起点或只给观测区间时，独立选取未必成立。

无需计算最近因子也能得到严格增强。若 $Q_o$ 是该轨道最大的全幂（无素数时取一），则
$$
 \delta_o\ge\max\left(0,\ 2\log Q_o-\log P_o,
      |\log A_o-\log B_o|-\log F_o\right).
$$
两个非平凡下界中，第一个来自两格中有一格至少是 $Q_o$，第二个来自所有自由因子总共只能校正 $\log F_o$。特别地，若 $P_o$ 仅含一个素数，就必有一格空。在抽象分配中若 $\log P_o=2H/k$，只看镜像总和的代价为零，但这个素数幂不可拆时，两格合计代价为 $2(H/k)^2$。这是两种检验严格不同的原因。在 $M_m\mid M_n$ 下，至多 $Ck^4/H$ 个双点轨道的乘积为一或仅含一个素数。

还有一个只读右段的版本。若 $M_m\mid M_n$，取 $Q$ 遍历 $M_m/L$ 中各素数的最高幂，令 $h=H/k$。则
$$
 \sum_Q(\log Q-h)_+^2\le\sum_z(\log U_z-h)_+^2\le C k^2H .           \tag{10}
$$
因为同一格的各项 $(\log Q-h)_+$ 之和不超过该格的正偏差。于是只要右段自身的大素数幂违反 (10)，所有左起点都可同时排除。若把 $\prod Q$ 换成任意已知的 $G/L$，同样推导适用，右端换成[任意两段的缺额界](erdos677-energy-defect.md)。这仍留下最高幂都较小且可均衡分配的情形。

### 单侧检验可以直接使用全部最高幂

[JetPeak](../LeanSmallProblems/Erdos677/JetPeak.lean) 的 `right_only` 核验 (10) 的第一步。对 $p\mid M_m$ 写 $q_p=p^{\nu_p(M_m)}$。截去 $L$ 前后，对数差向量为 $(\nu_p(L)\log p)_p$，二范数至多 $\log L=O(k)$。函数 $x\mapsto(x-h)_+$ 为 1-Lipschitz，故原始全部最高幂也有
$$
 \sum_{p\mid M_m}(\log q_p-h)_+^2\ll k^2H .
$$
对任意 $\epsilon>0$，令 $R_\epsilon$ 为 $M_m$ 中所有 $q_p>m^{(1+\epsilon)/k}$ 的完整素数幂之积。若 $x>(1+\epsilon)h$，则 $x/(x-h)^2\le(1+\epsilon)/(\epsilon^2 h)$。于是得到与起点无关的上界
$$
 \boxed{\log R_\epsilon\ll (1+\epsilon)k^3/\epsilon^2 .}                \tag{11}
$$
只需右段，且单向整除已足够。若门槛 $m^{(1+\epsilon)/k}>k$，每个超过门槛的幂在右段也只落入一项。对真碰撞，同一批幂在左段也逐个只有一个落点。若 $H/k^4\to\infty$，对每个固定的 $\epsilon>0$，(11) 迫使 $R_\epsilon=1$。较低时仍能约束所有大幂的总量。有了 (11) 后，若要仅靠这一条件解决原题，还需证明所有剩余右段都含有足量的超额幂，或对大幂稀少的情形另立矛盾。
