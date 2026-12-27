# 多电荷旋转解的比较函数、矩阵障碍与分组估计

后续的[零电荷场能量投影](rotation-drop.md)利用极小性，在第 6 节给出违反本文必要条件 (N) 仍可得到正则性的非零电荷开集。

[多条强耦合行的联合估计](rotation-vector.md)把中心势用于整组独立场，§§10–11 说明怎样接回本文第 7 节的分组估计。

## 1. 两个问题和一条向量不等式

沿用[直接法](rotation-direct.md)中的四维定常轴对称模型
$$
 16\pi\mathcal L=\mathcal R-\tfrac12|d\sigma|^2-\sum_i e^{-\alpha_i\cdot\sigma}F_i^2 .
$$
无轴子、标量势和磁单极。耦合矩阵 $A$ 的行是 $\alpha_i$，$G=AA^{\mathsf T}$，$g_i=1+G_{ii}$。独立实电荷 $Q_i$、有限实角动量 $J$ 和非极端视界轴段长 $h>0$ 是联合目标，质量随解确定。场数均可任意有限。文中正则性结论针对前稿容许类的极小映射，依赖前稿，尚待独立复核。

**问题一。** [上轮](rotation-joint.md)解决了单行六参数函数族。若允许一般 $C^2$ 函数 $P(x_1,y_1,\ldots,x_n,y_n,z)$，包括任意中心势依赖，能否对所有矩阵得到同类比较？

**必要条件。** 若 $P$ 至多对数增长、随归一化势向量的模趋于无穷而趋于正无穷，并通过所有一阶数据的次调和测试，则对每个 $u\in\mathbb R^n$，
$$
 \boxed{\quad \sum_i (1+|\alpha_i|^2)u_i^2
 \le 2\big(\|u\|_1^2+\|A^{\mathsf T}u\|_2^2\big).\quad}\tag{N}
$$
若还要求统一控制电磁能量，所有 $u\ne0$ 必须严格小于右端，此时无需假设趋于正无穷。任意三行已可能出现每两行通过、三行联合失败。对一类限制在子空间上的问题，§5 给出充要条件。

**问题二。** 哪些过去无法处理的矩阵仍能得到普通外轴正则性？§§6–8 把一组势放进同一个对数，组内各场仍独立。能处理任意多组相近的耦合行，并同时允许一行长度接近 $\sqrt7$。§9 给出静态时另一种组合方法。

**边界。** (N) 检验一种证明方法。即使它失败，给定数据仍可能通过降维构造获得正则解。本文没有提高单行六参数阈值，也没有对单行的一般函数给出上界。

## 2. 让中心势恰好退出一组测试

在一段普通外轴附近，减去规定的势常数。依[对数比较稿 §2](rotation-twist.md)，$w=(\log X,\sigma)/2$，$x_i,y_i$ 是归一化电磁势，$z$ 是归一化中心势。$p_i,q_i,Z$ 表示对应的一阶微分分量。要求
$$
 P\le C[1+\log(1+\sum_i(x_i^2+y_i^2)+z^2)],\qquad
 \Delta P\ge\kappa\sum_i(p_i^2+q_i^2),\quad \kappa\ge0 .
$$
$\Delta$ 表示用原方程消去二阶导数后，一个正交方向对三维 Laplace 表达式的贡献。要求对每个势值及所有一阶数据成立。含 $2Z^2$ 的更强右端也蕴含这个要求。

取任意非空行子集，每行只留一种势及其微分。正号留电势，负号留磁势。写 $\epsilon_i=\pm1$、$a_i=(1,-\epsilon_i\alpha_i)$。其余势及电磁微分全置零，再取 $z=Z=0$。每行总有一侧为零，故 $dz=0$ 且 $\Delta z=0$，被去掉的电磁分量的一阶和 Laplace 项也为零。这就解释了为什么允许 $P$ 任意混合所有变量仍可检验此限制。

对留下的势取正值 $e^{s_i}$，微分记作 $P_i$，令 $A_i=a_i\cdot dw$。记 $K_{ij}=a_i\cdot a_j$，$K_{ii}=g_i$，$K^0$ 为去掉对角线的矩阵。§§2–3 先假设 $a_i$ 线性无关，因此 $A_i$ 可自由指定。限制后的函数写作 $f(s)$。由场方程，
$$
 d_i=ds_i=e^{-s_i}P_i-A_i,\qquad
 \Delta s_i=A_i^2-d_i^2+\sum_j K_{ij}P_j^2.
$$
所以 $D^2f[d,d]+\sum_i f_i\Delta s_i\ge\kappa\sum_i P_i^2$，$f_i=\partial_i f$。令所有 $P_i=0$ 得到 $f$ 联合凸。沿任一坐标趋向负无穷，连续性给出有限极限，故 $f_i\ge0$。沿全一向量趋向正无穷，对数上界给出
$$
 M=\sup_s\sum_i f_i(s)<\infty .
$$
若要求势发散时 $P$ 趋于正无穷，则 $M>0$。

## 3. 用弯曲坐标线控制所有偏导

固定 $j$，只令 $P_j$ 可能非零，取 $t=s_j$，
$$
 b=\frac{2}{1+g_j e^{2t}},\quad P_j=b e^t d_j,\qquad
 R(t)=\frac{\log(1+g_j e^{2t})}{g_j}.
$$
此时 $A_j=(b-1)d_j$，$\Delta s_j=0$，$P_j^2=R''(t)d_j^2$。其余 $\Delta s_i=K_{ij}P_j^2$。于是任取 $d$ 都有
$$
 D^2 f[d,d]\ge\left(\kappa-\sum_i K^0_{ij} f_i\right)R''(s_j)d_j^2 .
$$
**换元。** 记 $k=K^0_{\cdot j}$。因为 $k_j=0$，函数
$$
 r\longmapsto f(r+kR(r_j))-\kappa R(r_j)
$$
是凸的。沿直线取二阶导数，额外项刚好消去上述右端，变换的逆为 $r=s-kR(s_j)$。这一步保留了全部受测方向。

在基点 $s^0$ 置 $\lambda=\nabla f(s^0)$，$D_j=\kappa-k\cdot\lambda$，$t_0=s^0_j$。将新函数的支撑平面写回原变量，
$$
 f(s)\ge f(s^0)+\lambda\cdot(s-s^0)+
 D_j\,[R(s_j)-R(t_0)-R'(t_0)(s_j-t_0)] .
$$
当 $s=s^0-T e_j$，左端有界，得 $\lambda_j\ge D_j R'(t_0)$。当 $s=s^0+T\mathbf1$，左端不超过 $f(s^0)+MT$，得 $M-\sum_i\lambda_i\ge D_j(2/g_j-R'(t_0))$。用了 $R(-T)=O(1)$ 及 $R(T)=2T/g_j+O(1)$。相加即得
$$
 \boxed{(H\lambda)_j+g_j(M-\sum_i\lambda_i)\ge2\kappa,\qquad
 H=\operatorname{diag}(g_i)+2K^0=2K-\operatorname{diag}(g_i).}\tag{1}
$$
取总斜率趋向 $M$ 的序列。非负偏导有界，故有共同收敛子列。极限 $\lambda_*$ 满足 $\sum_i\lambda_{*i}=M$、$\lambda_*\ge0$ 和 $H\lambda_*\ge2\kappa\mathbf1$。这给出了同一组权重，无须假设每个偏导在同一点取到各自上确界。

## 4. 从有限斜率到任意实矩阵的必要条件

**去掉线性无关假设。** 固定符号。假如有非负非零向量使 $v^{\mathsf T}Hv<0$，在单纯形 $v_i\ge0,\sum_i v_i=1$ 上取最小值 $m<0$。在要求 $\kappa>0$ 的情形，只要存在非负非零向量使该二次型非正，就同样得到 $m\le0$。以下将所有矩阵限制在极小点的正支撑上。

支撑内沿 $e_i-e_j$ 的双向一阶变分给 $Hv=m\mathbf1$。而且这里 $a_i$ 必线性无关。否则取非零 $b$ 满足 $\sum b_i a_i=0$，由第一分量知 $\sum b_i=0$。于是 $v\pm\tau b$ 在小 $\tau$ 下都可行，但
$$
 b^{\mathsf T}Hb=2\Big|\sum b_i a_i\Big|^2-\sum g_i b_i^2<0
$$
违反极小性。因此可以用 §3。两边加权得到
$$
 2\kappa\le v^{\mathsf T}H\lambda_* = m M.
$$
当 $\kappa=0$ 且 $M>0,m<0$ 时矛盾。当 $\kappa>0,m\le0$ 时也矛盾。

**合并符号。** 对任意实向量 $u$，令 $v_i=|u_i|$，$\epsilon_i v_i=u_i$。则
$$
 v^{\mathsf T}Hv=
 2\left[\left(\sum_i|u_i|\right)^2+
 \left|\sum_i u_i\alpha_i\right|^2\right]-\sum_i g_i u_i^2 .
$$
这就证明了 (N)，也包括任意行子集和全部符号。若允许 $P$ 在某些子空间上为常数，弱检验的矛盾只会迫使相应支撑上的 $M=0$，不能再推出全空间的 (N)。

**两行投影。** 只留两行并取较不利符号，得到
$$
 2(|G_{ij}|-1)_+\le\sqrt{g_i g_j}.
$$
因此高度平行的两条长行就可以妨碍这种全数据检验。例如两行完全相同、长度为 2 时，左端是 6，右端是 5。另一方面，[上轮 §9](rotation-joint.md)可将这两行化为一行，按任意电荷比例恢复物理解。这个例子明确分开了函数的存在和解的构造。

## 5. 一类子问题的完整分类

固定每行只保留一种势的子空间，且 $K_{ij}\le0$ 对所有 $i\ne j$ 成立。此处允许任意有限行数。下列三条等价。

1. 存在至多对数增长的 $C^2$ 函数，对该子空间所有一阶数据满足 $\Delta P\ge\sum_i P_i^2$。
2. $H$ 正定。
3. 存在 $c\ge0$ 使 $Hc\ge\mathbf1$。此时可直接取
$$
 P=\sum_i c_i\log(1+g_i x_i^2),
$$
其中 $x_i$ 统一指所留的那种势。

**证明。** 由 §4，第一条要求非负非零向量上的二次型严格正。非正的非对角元保证将任何实向量换成逐项绝对值只会使二次型下降，故第二条成立。若第二条成立，在整个欧氏空间极小化 $c^{\mathsf T}Hc/2-\sum_i c_i$。取绝对值不会增加目标，唯一极小点便非负且满足 $Hc=\mathbf1$。反过来用[静态平方公式](rotation-section.md)，每一项的 Laplace 表达式至少为
$$
 g_i P_i^2+\frac{2g_i x_i^2}{1+g_i x_i^2}\sum_{j\ne i}K_{ij}P_j^2 .
$$
分数在 $[0,2]$，故第三条给出第一条。对弱检验，若还要求势发散时函数趋于正无穷，条件相应为 $H$ 半正定。的确每个连通块若奇异，取非零核向量的绝对值仍在核里，连通性及非正的非对角元使它处处正。正定块用上面的解。合并即得 $c>0,Hc\ge0$。

**任意行数的联合障碍。** 对 $n\ge2$ 取正单纯形行 $\alpha_i=\sqrt{nr/(n-1)}(e_i-\mathbf1/n)$，$r\ge n-1$。全留电势时对角元为 $1+r$，非对角元 $K_{ij}=1-r/(n-1)$。$H$ 的最小特征值是 $2n-1-r$。故该子问题强检验恰为 $r<2n-1$，弱检验允许等号。取 $n=3,r=12$，每两行最小特征值为 3，三行合在一起为 $-7$。由 §4 也排除了完整旋转系统中满足 §1 弱要求的函数。

## 6. 把一组独立势放到同一个对数里

下面回到电、磁和扭转都存在的系统。将若干行编为一组 $C$。组内仍允许不同的耦合、独立的场和独立的电荷。对 $j\in C$ 选择系数 $a_j>0$，要求某个 $\delta>0$ 满足
$$
 \boxed{\quad a_j\le1+G_{ij},\qquad a_j+2-2G_{ij}\ge\delta
 \qquad(i,j\in C).\quad}\tag{P}
$$
包括 $i=j$。若 $m_j=\min_{i\in C}G_{ij}$，$M_j=\max_{i\in C}G_{ij}$，只需 $m_j>-1$ 且 $2M_j<3+m_j$，即可选 $a_j=1+m_j$ 并取有限组内的最小余量。不同组间先要求 $|G_{ij}|\le1$。

记 $\langle x,p\rangle_a=\sum_C a_i x_i p_i$，$D=\langle x,x\rangle_a$，$W=1+D$，$L=\langle x,p\rangle_a$。令 $X'_i=x_i A_i$，$m_i'=p_i-2X'_i$。单方向下，
$$
 \begin{aligned}
 dW&=L+\langle x,m'\rangle_a,\\
 \Delta W&\ge\|p\|_a^2+\|m'\|_a^2+4 Z\langle x,q\rangle_a\\
 &\quad+2\sum_{i\in C}a_i x_i^2
 \left[\sum_{j\in C}((1+G_{ij})p_j^2+(1-G_{ij})q_j^2)+2Z^2\right].
 \end{aligned}
$$
这里只丢弃了非负的组外贡献。由 (P) 第一式，含 $p_j^2$ 的双和连同外因子 2 至少为 $2D\|p\|_a^2$。又有
$$
 \begin{aligned}
 W(\|m'\|_a^2+L^2)-(dW)^2
 &=\|m'-Lx\|_a^2+D\|m'\|_a^2-\langle x,m'\rangle_a^2\\
 &\ge\|m'-Lx\|_a^2 .
 \end{aligned}
$$
用 $L^2\le D\|p\|_a^2$，可在 $\Delta\log W$ 中保留完整的 $\|p\|_a^2$ 和一个控制 $X'$ 的余项。整个计算只用了有限和与加权 Cauchy 不等式。

## 7. 对偶配对和局部余量

把磁侧将提供的 $\|q\|_a^2$ 分配到电侧。精确恒等式为
$$
 \begin{aligned}
 &W\|q\|_a^2+4Z\langle x,q\rangle_a+
 \sum_i a_i x_i^2[2\sum_j(1-G_{ij})q_j^2+4Z^2]\\
 &\qquad=\|q+2xZ\|_a^2+
 \sum_i a_i x_i^2\sum_j(a_j+2-2G_{ij})q_j^2 .
 \end{aligned}
$$
由 (P) 第二式，最后一项至少为 $\delta D\sum_C q_j^2$。记
$$
 \mathcal R(x,m',p,q,Z)=\frac{\|m'-Lx\|_a^2}{W^2}
 +\frac{\|q+2xZ\|_a^2+\delta D\sum_C q_j^2}{W}.
$$
由 §6，$\Delta\log W\ge \|p\|_a^2-\|q\|_a^2+\mathcal R$。取对偶变换 $x\leftrightarrow y,p\leftrightarrow q,Z\mapsto-Z$，$X'_i$ 换为 $Y'_i=y_i B_i$，记对偶余项为 $\mathcal R^*$。相加得到
$$
 \boxed{\quad
 \Delta[\log(1+\|x\|_a^2)+\log(1+\|y\|_a^2)]
 \ge\mathcal R+\mathcal R^*\ge0 .\quad}\tag{2}
$$
这个逐方向代数不等式的任意有限求和形式见 [RotationFacePool.paired](../LeanSmallProblems/BlackHoles/RotationFacePool.lean)。

**回收弱行估计。** 对所有组把括号内的函数求和，记 $F$，逐方向记 $f=\Delta F$。由[上轮 §4](rotation-joint.md)的切片与截断论证，$F$ 跨轴弱次调和，在较小圆柱有界。各 $x_i,y_i$ 均局部有界。令 $E=\sum (p_i^2+q_i^2)$、$S^2=\sum(x_i^2+y_i^2)$，求和限于这些组。由 (2)，
$$
 \begin{aligned}
 &\sum[(q_i+2x_i Z)^2+(p_i-2y_i Z)^2+x_i^2 q_i^2+y_i^2 p_i^2]\le C f,\\
 &\sum[(X'_i)^2+(Y'_i)^2]\le C(f+E).
 \end{aligned}
$$
第二式用 $2X'_i=p_i-Lx_i-(m'_i-Lx_i)$，局部有界性保证 $L^2\le C E$。各组有限，常数可依赖该矩阵、场数及局部界。

## 8. 同时容纳一个更强的行

在 §6 各组之外，可以再有第 0 行，满足
$$
 3\le G_{00}<7,\qquad |G_{0i}|\le1\quad(i\ne0).
$$
因此之前丢弃的组外项仍非负。若没有第 0 行，可在本节估计里取辅助零场，令 $g_0=4$，其贡献只是中心势函数。该选择等价于补一维恒零标量和一个零电荷零场，耦合方向与原行正交。

记 $D_0=\sum(y_i p_i-x_i q_i)$，$R_0=\sum[X'_i q_i-Y'_i p_i+Z(x_i p_i+y_i q_i)]$，仍只对各组求和。由 §7，
$$
 S^4Z^2+S^2E+D_0^2\le C f,\qquad E+|R_0|\le\varepsilon Z^2+C_\varepsilon f .
$$
具体地，用 $2x_i^2 Z=x_i(q_i+2x_i Z)-x_i q_i$ 及对偶式控制四次项，再用 $E\le C(f+S^2Z^2)$ 及 $S^2 Z^2\le C\sqrt f\,|Z|$。最后用 $|R_0|\le C(f+E)+S\sqrt E\,|Z|$。

因此可逐项应用[联合比较稿 §8](rotation-joint.md)的 $Z\mapsto Z+D_0$ 平移。令 $\Phi$ 为该稿第 0 行和全体中心势组成的双对数函数，令 $g_0=1+G_{00}$。用足够大的常数 $b$ 得
$$
 \Delta(\Phi+bF)\ge\frac{2-g_0/4}{8}
 (p_0^2+q_0^2+2Z^2+E).
$$
再按该稿 §4 跨轴，即得普通外轴正则性。若仅有一行且无其他组，仍允许 $G_{00}=7$。

**任意行数的例子。** 取互相正交的单位向量 $e_0,e_*,e_1,\ldots,e_n$，令
$$
 \alpha_0=\sqrt6\,e_0,\qquad \alpha_i=\sqrt2\,e_*+\tfrac12e_i
 \quad(1\le i\le n).
$$
组内对角为 $9/4$，非对角为 2，取 $a_j=3,\delta=1/2$ 即可。$n\ge2$ 时旧条件 (M) 的弱行预算失败。新估计允许任意 $h>0$，$Q_i,J$ 可同时取任意有限实数。各行线性无关，无须同一电荷比例。

## 9. 静态问题也可以在组间分配权重

仅取 $J=0$。按[外区稿 §7](rotation-section.md)的极小性论证，磁侧及扭转微分消失。组内只需 $0<a_j\le1+G_{ij}$ 对每个 $i,j$ 成立，组间可以有负的 $1+G_{ij}$。对组 $C$ 及组外行 $j$ 定义
$$
 d_{Cj}=\max_{i\in C}(-1-G_{ij})_+ .
$$
从 §6 保留组外项，因 $\sum_C a_i x_i^2/W<1$，得
$$
 \Delta\log W_C\ \ge\ \sum_{j\in C}a_j p_j^2-2\sum_{j\notin C} d_{Cj}p_j^2 .
$$
所以取每组一个非负权重 $b_C$，只要
$$
 b_{C(j)}a_j\ge1+2\sum_{C\ne C(j)}b_C d_{Cj}
$$
就能用 $\sum b_C\log W_C$ 控制全部电场能量，继而应用同一跨轴判据。全部为单元素组时恢复旧条件 (B)。

**有负交叉项的例子。** 取 $\alpha_0=-(5/3)e_*$，$\alpha_i=(3/2)e_*+(1/2)e_i$，$1\le i\le n$。第 0 行自成一组，取 $a_0=34/9$。其余为一组，取 $a_i=13/4$。两组间 $1+G_{0i}=-3/2$，都取权重 4，则 $4a_0\ge13$ 且 $4a_i=13$。这覆盖任意有限 $n$。

若用原来逐行 (B)，必须有 $(34/9)c_0\ge1+3\sum_i c_i$，$(7/2)c_i\ge1+3c_0$。两式要求 $(34/9)(7/2)>9n$，从 $n=2$ 起即失败。这里共同上界来自一个对数内的权重总和，减少的是负项估计的重复次数，各个电荷没有合并。

**四维应用。** 按[外区稿 §8](rotation-section.md)的开放性证明，这些静态点还给出固定数据附近的小旋转邻域。该邻域没有统一的显式半径。§8 的旋转结论则对任意有限 $J$ 使用同一矩阵判据。

## 10. 可以据此主张什么

**正向结果。** 在 §§6–8 的矩阵条件下，普通外轴不再需要额外小量。联合[直接法](rotation-direct.md)、[边界稿](rotation-edge.md)、[视界两极](rotation-rod.md)、[四维重建](rotation-spacetime.md)及[外区稿](rotation-section.md)的证明草稿，可以处理这些矩阵下的任意独立实电荷、任意有限实角动量和任意正视界段长。质量、视界面积和角速度由解给出。范围仍为前稿所述外区及所选未来端。未取得最大延拓、通用闭式解或一般高维解。

**反向结果。** (N) 对所有实向量同时成立是特定全数据比较方法的必要条件。§5 的分类针对只留一侧势且交叉项非正的子系统。在完整模型中，满足 (N) 是否足以构造一般比较函数仍未解决。特别是单行时 (N) 对所有耦合都成立，故它不能推断单行阈值。§4 的相同行例子提示可继续研究极小映射实际占据的一阶数据子集，以及保留原电荷信息的降维构造。

**形式化边界。** 本文有四个 Lean 模块，共 22 项定理。

| 模块 | 已核验的部分 |
| --- | --- |
| [FaceProbe](../LeanSmallProblems/BlackHoles/RotationFaceProbe.lean) | 变换函数的导数、单方向测试、上下界和两条射线给出的斜率限制 |
| [FaceSlope](../LeanSmallProblems/BlackHoles/RotationFaceSlope.lean) | 给定射线条件后任意有限列估计、非负权重、负块矛盾和对数构造 |
| [FaceCone](../LeanSmallProblems/BlackHoles/RotationFaceCone.lean) | 一维支撑、换元代数、对偶矛盾、符号合并及等内积二次型估计 |
| [FacePool](../LeanSmallProblems/BlackHoles/RotationFacePool.lean) | 任意有限组加权平方、组内参数、单侧余量与电磁配对 |

从 $C^2$ 假设推导支撑射线、单纯形极小化、正定与半正定分类的线性代数、具体例子和全部物理应用仍含纸笔步骤。Lean 中的 Near 是有明确前提的斜率条件。为与 §3 对齐，可取 $s^0-t_0 e_j$ 为两条射线的共同起点，支撑平面仍在 $s^0$ 取。此时 $R$ 的自变量正好是 $-T$ 和 $T$，常数项由起点平移吸收。能量表达式也从消去二阶导数后的形式开始。

随附包中包含 Lean MCP 的 lean_diagnostic_messages 诊断、lean_verify 抽核及逐条公理报告。在包根目录运行以下命令可复核。

~~~text
lake build
lake env lean checks/face-axioms.lean
~~~

本文及前稿均待独立复核，尚未认定文献优先权。
