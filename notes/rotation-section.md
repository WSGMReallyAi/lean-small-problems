# 有限旋转的普通外轴、矩阵判据与未来视界

**后续研究。** [有限旋转的对数比较](rotation-twist.md)去掉了全靶非正曲率要求，覆盖任意多条长度为 √3 的正交耦合行以及一部分交叉内积绝对值超过一的矩阵。

## 1. 已覆盖的联合参数

沿用[变分稿](rotation-direct.md)的四维定常轴对称模型，拉氏量为
$$
 16\pi\mathcal L=\mathcal R-\tfrac12|d\sigma|^2-
                  \sum_i e^{-\alpha_i\cdot\sigma}F_i^2 .
$$
无轴子、标量势或磁单极。指定任意有限个实电荷 $Q_i$、任意有限个标量、实耦合矩阵 $A$（第 $i$ 行为 $\alpha_i$）、角动量 $J$ 和轴段长 $h>0$。质量和角速度由解给出。研究前稿容许类的任一全局极小映射。记 $G=AA^{\mathsf T}$，$D_i=3-G_{ii}$。

**定理 A（纸笔证明，依赖前稿，待复核）。** 若
$$
 \boxed{\begin{aligned}
 D_i&\ge0 &&(\text{所有 }i),\\
 |G_{ij}|&\le1,\qquad (1+|G_{ij}|)^2\le D_iD_j &&(i\ne j),
 \end{aligned}}\tag{A}
$$
则对每一组 $h,Q,J$，普通外轴处处正则。结合[端点稿](rotation-rod.md)得到整个渐近平坦外区和解析的分叉视界邻域。特别地，任意行数和列数下，每行长度至多一就足够。只有一行时允许长度至 $\sqrt3$。多行时也允许部分行长大于一。常数采用本模型的标量归一化。

**定理 B。** §7 给出另一组不限制行长的静态条件。§8 证明在所有极小映射均正则的数据附近，正则性对数据扰动保持。特别地，满足静态条件时可以保持 $h,Q,A$，容许一段非零旋转。区间大小可依赖全部数据。

**因果结论。** §§9–10 单独分析任一满足前稿重建及远端估计的正则外区。外区全局双曲。在接上未来内侧薄层的时空内，相对所构造的 $C^1$ 未来零无穷远，未来视界是逃逸区域的边界。§12 另给出先合并标签再恢复电荷的构造。未研究最大延拓。条件 (A) 对曲率公式中的一个余项是充要的，对物理可解性只给充分条件。

## 2. 把轴上的问题换成靶空间比较

在不碰视界段的普通外轴小圆柱，用 Weyl 坐标 $(\rho,z)$，将 $\chi_i,Y$ 减去本段轴常数，$\psi_i$ 已有零迹。写
$$
 u=\log X=2\log\rho+v,\quad
 w=(u/2,\sigma/2),\quad e=(1,0),\quad a_i=(1,-\alpha_i),\quad b_i=(1,\alpha_i).
$$
这里 $v=x+g$，$g=\log(r/(r-h))$ 在该圆柱光滑调和。开半平面中，约化场是辅助欧氏三空间中的轴对称调和映射 $\Phi$。靶空间的正交单位余标架为
$$
 dw,\qquad e^{-a_i\cdot w}d\chi_i,\qquad e^{-b_i\cdot w}d\psi_i,\qquad
 -\tfrac12e^{-2e\cdot w}(dY-4\sum_i\psi_i d\chi_i).
$$
负号固定中心方向。靶空间坐标遍及欧氏空间，单连通且完备。沿有限长度曲线先控制 $w$，再控制 $\chi,\psi$，最后控制 $Y$，故闭距离球紧。令 $\Phi_0$ 的 $w=e\log\rho$，其余为零。这条平直子空间内的参考映射也调和。

**新的比较量。** 设靶空间截面曲率非正。则在轴外
$$
 B=\operatorname{dist}(\Phi,\Phi_0)\ge |v|/2,\qquad \Delta_3 B\ge0.
$$
下界来自投影至 $w$ 的长度。上式用 Cartan–Hadamard 定理及第二变分。两条测地线对应点的距离为凸函数，故乘积靶上的距离凸。可先用光滑的 $\sqrt{B^2+\epsilon^2}$，它沿测地线仍凸，复合调和映射后 Laplace 算子为 Hessian 的非负收缩。令 $\epsilon\downarrow0$ 即可。

关键是证明跨轴后仍为弱次调和。若成立，局部 $L^1$ 界和次平均不等式便给出 $v$ 的局部上界。这个比较量只服务于正则性，不负责恢复每个场。§§3–5 检查曲率，§6 处理跨轴。

## 3. 截面曲率的逐项分解

令 $X_i,Y_i,T$ 表示三个方向的对偶标架，本节 $Y_i$ 是标架向量。平直向量 $H$ 与它们的括号分别为 $a_i(H)X_i,b_i(H)Y_i,2e(H)T$，另有 $[X_i,Y_j]=2\delta_{ij}T$。其余独立括号为零。对
$$
 U=(H,x,y,t),\qquad V=(K,m,n,s)
$$
写 $h_0=e(H),\,k_0=e(K),\,C=h_0s-k_0t$，
$d_i=x_i n_i-y_i m_i,\ \omega=\sum_i d_i$。由 Koszul 公式，$\nabla_U V$ 的四组分量为
$$
 \begin{aligned}
 &\sum_i(x_i m_i a_i+y_i n_i b_i)+2ts e,\\
 &-a_i(K)x_i+t n_i+s y_i,\qquad
 -b_i(K)y_i-t m_i-s x_i,\\
 &-2k_0t+\omega .
 \end{aligned}
$$
记 $A_i=a_i(H)m_i-a_i(K)x_i,\ B_i=b_i(H)n_i-b_i(K)y_i$，
$P_i=y_i s-n_i t,\ N_i=x_i s-m_i t$。以 $[p,q]=p_1q_2-p_2q_1$，置 $p_i=(x_i,m_i), q_i=(y_i,n_i)$。定义
$$
 \begin{aligned}
 Z_{ij}={}&(1+G_{ij})([p_i,p_j]^2+[q_i,q_j]^2)\\
 &+(1-G_{ij})([p_i,q_j]^2+[q_i,p_j]^2).
 \end{aligned}
$$
采用 $R(U,V)=[\nabla_U,\nabla_V]-\nabla_{[U,V]}$。所需的是通常截面曲率分子的负值。计算得
$$
 \boxed{\begin{aligned}
 \langle R(U,V)U,V\rangle={}&\sum_i[(A_i-P_i)^2+(B_i+N_i)^2]\\
 &+(2C+\omega)^2+\mathcal H,\\
 \mathcal H={}&\tfrac12\sum_{i,j}Z_{ij}+2\omega^2 .
 \end{aligned}}
$$
为核对符号，展开 $\langle\nabla_U U,\nabla_V V\rangle-\langle\nabla_V U,\nabla_U V\rangle-\langle\nabla_{[U,V]}U,V\rangle$。平直分量的前两项给半个双和及 $2\sum(P_i^2+N_i^2)$。后一个和与横向分量及横向括号合成第一行再减 $4C\omega$。中心分量及中心括号给 $4C^2+8C\omega+3\omega^2$。

## 4. 用二阶子式控制任意多行

令 $k_i=\sqrt{D_i}$。在 (A) 下，对 $i\ne j$，
$$
 1+|G_{ij}|\le k_i k_j\le (D_i+D_j)/2\le3-|G_{ij}|.
$$
末步由 $2|G_{ij}|\le G_{ii}+G_{jj}$。考虑交叉子式矩阵
$$
 B_{ij}=\begin{pmatrix}
 [p_i,p_j]&[p_i,q_j]\\{}[q_i,p_j]&[q_i,q_j]
 \end{pmatrix},\qquad \det B_{ij}=d_i d_j .
$$
行列式恒等式由展开得出。矩阵元素平方和至少为行列式绝对值的两倍。由 $1-|G_{ij}|\ge0$，
$$
 Z_{ij}\ge 2(1-|G_{ij}|)|d_i d_j| .
$$
若 $d_i d_j\ge0$，使用 $k_i k_j$ 的上界。若 $d_i d_j<0$，使用下界。两种情形均给
$$
 Z_{ij}+4d_i d_j\ \ge\ 2 k_i k_j d_i d_j .
$$
对角情形 $Z_{ii}=2(1-G_{ii})d_i^2$，上式恰取等号。对有序对求和便得
$$
 \boxed{\quad\mathcal H\ge\left(\sum_i k_i d_i\right)^2\ge0.\quad}
$$
如此将任意多行的截面估计化为逐对检验，常数无场数损失。若每行长度至多一，则 $|G_{ij}|\le1$ 且 $D_i\ge2$，自动满足全部条件。若两行正交且长度平方分别为 $5/2$ 和 $1$，则乘积为 $1$，也通过检验。

**与旧结果的关系。** 这一步只使用靶空间几何，不依赖耦合展开、基点电荷方向或极小解唯一性。能量极小性在存在性及后续的边界判据中使用。无论旋转和电荷多大，(A) 都不变。

## 5. 矩阵条件究竟在哪一层必要

**余项的充要条件。** 假定所有横向向量都给 $\mathcal H\ge0$。只留一行，得 $D_i\ge0$。对两个不同标签，平面 $X_i,X_j$ 和 $X_i,Y_j$ 分别给 $1+G_{ij},1-G_{ij}$。故 $|G_{ij}|\le1$。

给定 $u,v\ge0$，令 $p_i=(\sqrt u,0),q_i=(0,\sqrt u)$。当 $G_{ij}\ge0$，取 $p_j=(\sqrt v,0),q_j=(0,-\sqrt v)$。当 $G_{ij}<0$，取 $p_j=(0,\sqrt v),q_j=(\sqrt v,0)$。其余全零。于是 $d_i=u,d_j=-v$，且
$$
 \mathcal H=D_i u^2+D_j v^2-2(1+|G_{ij}|)uv .
$$
此式对全部非负 $u,v$ 非负恰要求 (A) 的乘积条件。若 $D_i>0$，可取 $u=1+|G_{ij}|,v=D_i$ 验证必要性。若 $D_i=0$，取 $v=1$ 再令 $u$ 增大。§4 已给反向。

**完整曲率。** $|G_{ij}|\le1$ 的测试平面使其余平方为零。对单行，取 $U=X_i+e/\sqrt2,\ V=Y_i-T/\sqrt2$ 得 $D_i$，故行长限制也必要。若违反乘积条件的两行线性独立，可以让上面的负余项直接成为负的完整表达式。取 $K=0,t=0,s=1$，指定
$$
 e(H)=-(u-v)/2,\qquad b_i(H)=-1 .
$$
再按 $G_{ij}\ge0$ 或 $<0$ 分别令 $b_j(H)=1$ 或 $a_j(H)=1$。独立性保证能同时指定。代入 §3 各平方全消失。因此若各不同标签对应的行两两线性独立，(A) 也精确刻画非正截面曲率。对相关行的乘积条件，本文只主张余项层面的必要性。

**逻辑边界。** 有正曲率平面仅说明不能直接套用全靶的非正曲率比较。§7 展示另一种方法，即使某行很长也可取得正则性。

## 6. 距离函数穿过未知的轴点

取紧外轴段的小圆柱，令 $t=\log(\rho_0/\rho)$。对几乎每个固定 $z$，令 $E(z)$ 为沿 $t\ge0$ 的径向能量积分，平直部分用 $\tilde w=w-e\log\rho$ 代替 $w$，其余按 §2 余标架作用在 $\partial_t$ 上取平方。由 $dV=\rho d\rho dz$ 得 $\int E(z)dz<\infty$。三个势的零迹沿此切片成立，用[边界稿 §3](rotation-edge.md)的截面依测度收敛和下述尾部绝对可积性即可识别。

平直部分满足 $|\tilde w|\le C+\sqrt{tE(z)}$。任一电磁分量 $f$ 记对应协向量为 $a$。从 $t$ 向无穷远积分，用 Cauchy 不等式及两点间平直增量界，得
$$
 e^{-a\cdot w(t)}|f(t)|
 \le \sqrt{E(z)}
 \left(\int_0^\infty e^{-2l+2|a|\sqrt{l E(z)}}dl\right)^{1/2}
 \le \sqrt{E(z)}\,e^{|a|^2E(z)/2}.
$$
同理处理中心项。因 $a_i+b_i=2e$，先用上界控制归一化的 $\psi_i$，再对 $\psi_i\,d\chi_i$ 及中心余标架积分，得到 $e^{-2e\cdot w}|Y|\le C(1+E)e^{CE}$。

在靶中先将 $w$ 沿 $e$ 增加 $C'(1+E)$，使新权下的三个势均有界。保持该 $w$ 将势沿直线降到零，中心交叉项由同一乘积关系控制，路长有界。最后沿平直方向到参考点。故
$$
 B\le C(1+E(z)+\sqrt{t E(z)}),\qquad \int B(t,z)\,dz\le C'(1+\sqrt t).
$$
取轴对称非负测试函数 $\phi$，乘光滑截断 $\eta(t/L)$，在 $t\le L$ 取一、$t\ge2L$ 取零。对 $\Delta_3$，截断的二阶项为 $\eta''/(L^2\rho^2)$，积分误差 $O(L^{-1/2})$。交叉项多出指数衰减，主项由支配收敛取极限。一般测试函数可绕轴平均。故 $B$ 跨轴弱次调和。由 §2 得 $v$ 有局部上界。$-\Delta_3v=F\ge0$ 的球面均值公式遂给 $\int_{B_R}F/|\xi-P|\,dV<\infty$，对每个轴心 $P$ 成立。用[边界稿 §§8–11](rotation-edge.md)完成解析提升。

## 7. 另一组允许任意大行长的条件

设 $J=0$。删除磁势和扭转势可使对应能量为零，极小性迫使它们恒为零。再删除零电荷行的电势。只在带电标签中令
$$
 g_i=1+G_{ii},\qquad K_{ij}=1+G_{ij}\ (i\ne j),\qquad K_{ii}=0 .
$$
假定存在 $c_i\ge0$ 使
$$
 \boxed{\quad g_j c_j\ge1+2\sum_i c_i\max(0,-K_{ij})\quad\text{对所有 }j.\quad}\tag{B}
$$
若不同带电行间内积至少为 $-1$，取 $c_i=1/g_i$ 即可，行长不受限。两个相反等长的带电行在长度平方小于三时也满足 (B)。

**直接构造次调和函数。** 仍在普通外轴旁使用已减去轴值的势，令 $u_i=a_i\cdot w,\ p_i=e^{-u_i}d\chi_i,\ s_i=e^{-u_i}\chi_i$，$E_i=|p_i|^2$。由开域方程，
$$
 -\Delta_3 u_i=g_i E_i+\sum_j K_{ij}E_j,\qquad
 \Delta_3 s_i=s_i(|du_i|^2-\Delta_3 u_i).
$$
记 $L_i=\log(1+g_i s_i^2)$，$\lambda_i=2g_i s_i^2/(1+g_i s_i^2)\in[0,2]$。链式法则给出
$$
 \Delta_3 L_i=g_i E_i+\lambda_i\sum_jK_{ij}E_j+
 \frac{g_i|(1-g_i s_i^2)p_i-2s_i\,du_i|^2}{(1+g_i s_i^2)^2}.
$$
因 $-\Delta_3(v/2)=\sum_i E_i$，(B) 保证 $v/2+\sum c_i L_i$ 次调和。它控制 $v/2$，其绝对值也满足 §6 的积分增长界。故同样排除全部普通外轴坏点。

**例。** 任意矩阵只要至多一行带电，静态时均有此结论。加入非零旋转后不能再随意删除零电荷行。下一节直接在完整场空间内作极限。

## 8. 正则数据附近的开放性

固定有限标签数，取 $h=1$（电荷和角动量分别除以 $h,h^2$）。若基点 $(Q,J,A)$ 的所有极小映射均处处正则，则附近每组数据的所有极小映射也处处正则。可固定标量维数，或用[变分稿 §9](rotation-direct.md)的行空间等距识别，把矩阵换成 $G^{1/2}$，统一在标签数维的标量空间内工作。正交方向在极小解中为零，矩阵平方根对半正定矩阵连续。

**紧性与无能量损失。** 设数据趋向基点，选任意极小映射。试探上界一致。按变分稿 §§3–4 抽取弱极限，轴值随数据收敛。局部指数估计只需行长有界，故每一项加权微分的弱极限仍可在开域识别。反向从基点的一个正则极小映射出发，保留 $x,\sigma,\psi$，添加
$$
 \delta\chi_i=(Q'_i-Q_i)y,\qquad \delta Y=2(J'-J)(3y-y^3).
$$
因 $\sigma,x$ 有界，指数权的比一致趋于一。新增电项受 $C|\delta Q|^2/r^2$ 控制。由 $\psi_i=(1-y^2)b_i$ 且 $b_i$ 有界，新增扭转微分的加权平方受 $C(|\delta J|^2+|\delta Q|^2)(1-y^2)/r^4$ 控制。故能量趋于基点最小值。结合弱下半连续性，极限也是极小映射，整组加权微分在直和 $L^2$ 中范数收敛，因而强收敛。

**排除漂移坏点。** 若有坏点序列，远端由[边界稿 §§12–14](rotation-edge.md)的共同小能量阈值和一致总能量界排除。取子列使坏点趋于有限轴点或端点。极限映射正则，在该中心某个固定小球内能量密度比可任意小。局部变量的改动只加固定光滑梯度，强收敛传递该球的严格小量条件。边界稿 §§8–9 的邻球改善及端点向普通轴切换给一个共同正则邻域，与坏点趋向中心矛盾。

故 (B) 下存在 $\delta>0$，使 $|J|/h^2<\delta$ 可行。这个结论没有显式半径。对固定标签数的紧基点族可取共同邻域，不推出跨无界矩阵族的共同旋转半径。

## 9. 从整条外轴到全局双曲外区

下文仅需[重建稿 §§5–8](rotation-spacetime.md)的度规、端点和远端性质。写 $S=\sin^2\theta,\ \Delta=r(r-h),\ L=r^2e^x,\ C=r^2e^f$。外区
$$
 g_4=-\frac{\Delta}{L}d\tau^2+\frac{C^2}{L}
 \left(\frac{dr^2}{\Delta}+d\theta^2\right)+SL(d\phi-Wd\tau)^2
$$
在两轴按笛卡尔角坐标理解。本文 §6 或 §7 的结论与[端点稿 §§3–5](rotation-rod.md)给出的两极正则、轴无锥缺陷共同保证这些坐标适用。

**外区时间。** $g^{\tau\tau}=-L/\Delta<0$，取 $\tau$ 增大为未来。因果曲线满足 $C|dr|\le\Delta\,d\tau$。$C/r^2$ 在整个闭外区有正下界，故在有限 $\tau$ 内既不能到达 $r=h$，也不能到达无穷远。若 $\tau$ 有有限未来上界，曲线尾部留在紧径向带内。以 $\tau$ 参数化，正定空间度规、位移向量和 lapse 在紧带内给出一致速度界，含两极。曲线有端点，可以延长。过去同理。因此每个 $\tau$ 切片均为 Cauchy 面，开外区全局双曲。

**接上未来内侧。** 令 $l=r-h,\ \kappa=h/(2C_H)$，取 $v_+=\tau+\log l/(2\kappa)$ 与 $\phi'=\phi-W_H\tau$。前两项中的时间径向块变为
$$
 -\frac{\Delta}{L}dv_+^2+\frac r{\kappa L}dv_+dr+
 \frac{C^2/r-r/(4\kappa^2)}{Ll}dr^2 .
$$
角向项含 $(W_H-W)(dv_+-dr/(2\kappa l))$。由 $C(h,y)=C_H$ 与 $W(h,y)=W_H$ 可解析除去 $l$。规范场按重建稿减常势。由球面紧性和定常性可同时接上 $h-\epsilon<r\le h$、全部 $v_+\in\mathbb R$。在未来支 $\nabla r=(2\kappa L/h)\partial_{v_+}$ 指向未来，方向由外侧与未来向量 $\partial_\tau+W\partial_\phi$ 的连续极限确定。内侧 $g^{rr}=L\Delta/C^2<0$，故内侧未来因果曲线的 $r$ 严格减小。

## 10. 构造未来零无穷远并检验逃逸

置 $\lambda=1/r$。远端令 $d\tau=du+\beta+(C/\Delta)dr$。具体取 $\tau=u+H$，其中 $H_r=C/\Delta$。因 $f=x+O(r^{-2})$，$x=m_1/r+O(r^{-2}\log r)$，可取
$$
 H=r+(h+m_1)\log r-\int_r^\infty
 \left(\frac{C(R,\theta)}{\Delta(R)}-1-\frac{h+m_1}R\right)dR .
$$
故 $\beta=d_{S^2}H=O(\lambda|\log\lambda|)$。下列余项均允许角导数和 $\lambda\partial_\lambda$，见[边界稿 §12](rotation-edge.md)与重建稿 §7。记 $a=C/L,\ D=\lambda^2\Delta/L,\ B=\lambda^2 C^2/L,\ P=\lambda^2 L,\ k=WC/(\Delta\lambda^2)$。消去径向平方，得
$$
 \lambda^2g_4=-D(du+\beta)^2+2a(du+\beta)d\lambda+
 B\,d\theta^2+P S[d\phi-W(du+\beta)+k\,d\lambda]^2 .
$$
其中 $D=O(\lambda^2),\, W=O(\lambda^3),\, k=2J\lambda+O(\lambda^{7/4})$。$a,B,P$ 有常数和线性展开，余项为 $O(\lambda^2|\log\lambda|)$。轴上 $B=P$，差在除以 $S$ 后仍有相应角导数估计。

为使延拓达 $C^1$，令旧角坐标沿 $\lambda$ 从恒等映射流动，速度取 $-(a/B)\operatorname{grad}_{S^2}H-k\partial_\phi$。它在两极光滑。角变换与恒等之差为 $O(\lambda^2|\log\lambda|)$。代回时 $k$ 抵消，$2a\beta\,d\lambda$ 与 $B\,d\theta^2$ 的交叉项抵消。其余涉及 $\beta$ 的项至少含 $\beta^2,D\beta$ 或 $W\beta$，连同一次径向导数均趋零。角雅可比有连续的一阶导数。边界度规为 $2du\,d\lambda+d\Omega^2$，故 $\lambda=0$ 为 $C^1$ 共形延拓中的零超曲面 $\mathscr I^+$。

## 11. 事件视界的范围与验证清单

**逃逸判定。** 任一外点可取固定极角，沿 $r$ 增大令
$$
 \frac{d\tau}{dr}=\frac C\Delta+\frac1{r^2},\qquad
 \frac{d\phi}{dr}=W\frac{d\tau}{dr}.
$$
代回度规严格类时。在 §10 的远端 $du/dr=1/r^2$，角速度可积，曲线到达有限 $u$ 的 $\mathscr I^+$，以 $\lambda$ 为参数时 $du/d\lambda=-1$，角向导数趋零。两极可直接取轴线。内侧点由 §9 不能逃逸。未来支上的点也不能向外穿出，因任何未来类时初段均进入内侧。若有因果曲线由视界到外区，先到外区某点再接一小段类时曲线，光滑物理时空中的推移引理会给出由视界到外区的类时曲线，矛盾。

所以对 §9 所选的单个外区加未来内侧薄层 $\mathcal M$，
$$
 J^-(\mathscr I^+)\cap\mathcal M=\{r>h\},\qquad
 \partial_{\mathcal M}\big(J^-(\mathscr I^+)\cap\mathcal M\big)=\{r=h\}.
$$
这里使用允许曲线在共形边界结束的因果过去。只断言相对该未来端的事件视界，没有证明最大延拓、内部完备、光滑共形无穷远或其它渐近端的结论。分叉面另由重建稿的双零坐标给出。

**Lean 范围。** 六个模块共 34 项。矩阵是实际行 Gram 矩阵这一输入、几何和 PDE 部分仍需纸笔证明。

- [标架](../LeanSmallProblems/BlackHoles/RotationAxisCurvature.lean)、[子式](../LeanSmallProblems/BlackHoles/RotationAxisMinors.lean)、[合并](../LeanSmallProblems/BlackHoles/RotationAxisComparison.lean)核验分块展开、任意有限指标下的余项界、完整代数式非负和若干极限步骤。
- [静态比较](../LeanSmallProblems/BlackHoles/RotationAxisBarrier.lean)核验对数导数、平方恒等式与加权合并。[因果估计](../LeanSmallProblems/BlackHoles/RotationAxisCausal.lean)核验速度界、逃逸不等式与坐标代数。[电荷恢复](../LeanSmallProblems/BlackHoles/RotationAxisLift.lean)核验 §12 的归一化、二次收缩、标量源和投影检验。
- 尚需独立复核前稿的存在性、边界小能量判据和重建，本文的几何识别、截断、紧性和共形延拓。没有作文献优先权判断。一般矩阵与大旋转同时指定仍未解决。

## 12. 用更少的场求解，再恢复全部电荷

为了构造一个正则解，可以先删掉不带电的行，最后补零场。这不要求原问题所有极小映射都采用这种截断。对其余行取分组 $I_g$。定义
$$
 q_g=\sqrt{\sum_{i\in I_g}Q_i^2},\qquad v_i=Q_i/q_g,\qquad
 \beta_g=\sum_{i\in I_g} v_i^2\alpha_i .
$$
令 $V$ 为所有 $\beta_g$ 的线性张成。要求对每一组
$$
 \boxed{\quad(\alpha_i-\beta_g)\perp V\qquad(i\in I_g).\quad}\tag{C}
$$
这只需用内积检验。同组耦合完全相同时自动满足。允许同组行具有不同的正交分量。用矩阵的行 $\beta_g$、电荷 $q_g$、原 $h,J$ 解较小的问题，标量取值于 $V$。若缩小后的矩阵满足 (A)，可取任意有限 $J$。也可用 (B) 及其小旋转邻域，或其它已知正则解。

**反向恢复。** 保持度规与标量，令每个原规范场强 $F_i=v_i F_g$。因 (C)，原指数 $\alpha_i\cdot\sigma=\beta_g\cdot\sigma$。因此 Maxwell 方程逐行保持，电荷为 $v_i q_g=Q_i$。应力张量和扭转组合在组内收缩出 $\sum v_i^2=1$。标量方程有额外系数 $\alpha_i$，恰好收缩出 $\beta_g$，故 $V^\perp$ 方程的源也为零。这样同时恢复每个带符号电荷，不改变 $J$、质量、视界或因果性质。若全部电荷为零，可直接取真空 Kerr 与零物质场。

**例。** 若所有带电行具有同一耦合，行长至 $\sqrt3$ 都可处理，允许任意电荷分配。更一般地，可在不同的有效行 $\beta_g$ 上添加任意大的 $V^\perp$ 分量，只要它们在各组内按 $Q_i^2$ 加权平均为零。这允许原带电行无界且保留非平凡的有效耦合。此时更改电荷比例需重新检查 (C)。这里证明的是从较小模型到原模型的实现方法，没有把整个原解空间与较小模型等同。
