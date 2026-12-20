# 有限旋转 Kerr 背景上的多电荷局部分支

[后续证明稿](rotation-bridge.md)允许出发点同时带电和快速旋转，说明平衡条件下怎样把本文的小电荷分支接到静态多电荷分支上。

## 1. 从旋转黑洞出发

上次从静止黑洞出发，同时加一点电荷和一点旋转。这次先选定一个已经旋转的真空 Kerr 黑洞，保持它的视界轴段长和角动量，再加小电荷。只要背景未达到极端极限，起始自旋可以很大。电荷可以独立选取，也可以让它们对标量的作用几乎完全抵消。

**结论范围。** 本文从[上轮 §3.1 的约化边值问题](rotation-coupling.md)出发，给出数学证明稿和 Lean 验证范围。四维理论为
$$
\mathcal L=\mathcal R-\tfrac12|\partial\boldsymbol\sigma|^2-
\sum_i e^{-\boldsymbol\alpha_i\cdot\boldsymbol\sigma}F_i^2 .
$$
规范场和标量场各有任意有限个。固定任意实指数耦合矩阵，行向量记为 $\boldsymbol\alpha_i$。固定无穷远标量为零，磁单极为零。令
$$
\mathbf B(Q)=\sum_i Q_i^2\boldsymbol\alpha_i,\qquad
M>0,\quad |a|<M,\quad J=Ma,\quad
h=2\sqrt{M^2-a^2},\quad P=M+h/2 .
$$
M 与 a 是**未加电荷的背景参数**。加电荷时固定 h 和 J，ADM 质量可变。坐标 $r\ge h,\ y=\cos\theta$，用背景的 Boyer–Lindquist 径向坐标 $R=r+P-h$，于是
$$
\Delta=r(r-h)=R^2-2MR+a^2,\quad
S=1-y^2,\qquad\Sigma=R^2+a^2y^2 .
$$

**定理一（局部存在性）。** 对每个这样的 Kerr 背景，约化系统在 $Q=0$ 附近有局部唯一的实解析解，允许角动量在 J 附近同时变化。沿固定参数方向的递推在一段正半径内收敛。函数空间为前文的加权 $C^{m+2,\eta}$，$0<\eta<1$，固定有限阶，以下涉及边界取导时可取 $m\ge 10$。半径依赖背景、耦合和空间，不声称在趋近极端时一致。

**定理二（近乎抵消的电荷也适用）。** 保持 J 固定。存在与电荷方向和位置无关的 $C,\epsilon>0$，对 $\|Q\|<\epsilon$ 及所有 $r\ge h,\ |y|\le1$，
$$
\boxed{\left|\boldsymbol\sigma(Q;r,y)+
 \frac{R}{M\Sigma}\mathbf B(Q)\right|
 \le C\|Q\|^2|\mathbf B(Q)|\,\frac h r.}
$$
电荷、标量的有限维范数可取欧氏范数。若 $\mathbf B=0$，解是上次的常标量 Kerr–Newman 嵌入。若 $\mathbf B\ne0$，进一步缩小同一个 $\epsilon$ 后，
$$
\boxed{\mathbf B(Q)\cdot\boldsymbol\sigma(Q;r,y)<0}
\qquad(h\le r<\infty,\ -1\le y\le1).
$$
因此标量向量在任何有限点都不为零。无穷远极限仍然是零。此处只判断在 $\mathbf B$ 上的投影，不要求各个分量同号或整个向量严格平行。

**为什么要保留平衡因子。** 仅有通常的 $O(\|Q\|^4)$ 余项不能判定几乎抵消时的符号，因为这时 $|\mathbf B(Q)|$ 可以比 $\|Q\|^4$ 还小。上式的误差有相同的平衡因子，并与主项一起向无穷远衰减。

## 2. 线性化的有界逆

### 2.1 保留一个三角项

记 $X=g_{\phi\phi}=S L,\ L=r^2 e^x$，使用上轮的势
$$
\chi_i=Q_i y+S c_i,\qquad\psi_i=S b_i,\qquad
Y=2J(3y-y^3)+S^2 d .
$$
令 $s\ge0$ 满足 $r=h(1+\cosh s)/2$，衰减权 $W=r^{-8/15}$。沿用[加权空间和对角同构证明](rotation-convergence.md) §2、§4.1。对 $s,\theta$ 分别取偶函数，角度周期延拓。在 $Z$ 中把 $(J,Q)$ 和 $(x,\boldsymbol\sigma,c,b,d)/W$ 一并作为未知量。残差 F 首块返回参数，其余为除权后的方程。它是 [RotationCoupling.eqs](../LeanSmallProblems/BlackHoles/RotationCoupling.lean) 的具体实例，对整个空间实解析。

设 k 是 [Kerr–Newman 公式](rotation-coupling.md) §5 在 $Q=0$ 的值。此时 $x_0,d_0$ 一般不为零，$c_0,b_0,\boldsymbol\sigma_0$ 为零。$x_0=O(r^{-1}),d_0=O(r^{-2})$，各阶圆柱导数有相同的界。平移到 $F(k+z)-F(k)$，记其在零点的导数为 A。用如下比较算子 T。参数块为恒等，四类场的对角块在除权前为
$$
\begin{array}{c|c}
x,\sigma_j & \mathcal L_2\\
c_i,b_i &\mathcal L_4-2-2\tanh(s/2)\partial_s\\
d &\mathcal L_6-4-4\tanh(s/2)\partial_s
\end{array}
\quad
\mathcal L_j=\partial_r(\Delta\partial_r)+S\partial_y^2-jy\partial_y .
$$
另保留扭转行从 $\delta x$ 来的一项
$$
-2N_0\partial_y\delta x,\qquad N_0=6J+S d_{0,y}-4yd_0 .
$$
轴上 $\partial_y$ 可能损失两阶。$N_0$ 在无穷远还趋于 $6J$，所以这项不能靠衰减当成紧项。前文的端点除法保证它有界。先解其余行再解 d，得到 T 的有界逆。

为核对 $A-T$ 的紧性，先删去参数列的有限秩项。引力行的扭转变化带 $L^{-2}$ 和衰减项，角向一阶导数带 S。电磁两行中漂移变化来自 $x_{0,s}$ 与 $S x_{0,y}$，交叉项带 $L^{-1}$ 及 $S\partial_y$ 或普通 s 导数。标量行没有额外项。扭转行余下的是 $x_{0,s}\partial_s\delta d$、$d_{0,s}\partial_s\delta x$ 和 $x_{0,y}(S\partial_y-4y)\delta d$ 的倍数。除权后新增的零阶项同样衰减。所有这些系数及所需导数在圆柱尾部一致趋零，$S\partial_y=-\sin\theta\,\partial_\theta$ 只损失一阶。截断到有限圆柱后由紧嵌入得紧性，尾部算子范数趋零。故 $T-A$ 紧。

### 2.2 把旋转交叉项配成平方和

取 $Az=0$。参数行给出 $\delta J=\delta Q=0$。在开区域用 $\nabla f=(\sqrt\Delta f_r,\sqrt S f_y)$，点积按这两个分量计算，$\mathcal L=\mathcal L_2$。设
$$
\begin{gathered}
u=\log X_0,\quad p=\nabla u,\quad q=e^{-u}\nabla Y_0,\quad
v=\delta x,\quad w=e^{-u}\delta Y,\\
e_i=e^{-u/2}\delta\chi_i,\quad b'_i=e^{-u/2}\delta\psi_i,\quad U=\delta\boldsymbol\sigma .
\end{gathered}
$$
此处 $b'_i$ 是归一化磁扰动。真空背景满足 $\mathcal L u=-|q|^2$、$\mathcal L Y_0=2p\cdot\nabla Y_0$。扭转中的电磁乘积在中性点没有一阶项。由 $\delta q=\nabla w+wp-vq$ 得
$$
\mathcal L v=-2q\cdot(\nabla w+wp-vq),\qquad
\mathcal L w=(|p|^2+|q|^2)w+2q\cdot\nabla v .
$$
从而
$$
\tfrac12\mathcal L(v^2+w^2)
=|\nabla v+wq|^2+|\nabla w-vq|^2+|wp-vq|^2 .
$$
电磁方程线性化为 $\mathcal L\delta\chi_i=p\cdot\nabla\delta\chi_i+q\cdot\nabla\delta\psi_i$，交换两势时交叉项改负号。略去下标，令 $b=b'_i$、$D=|p|^2/4+|q|^2/2$，代入归一化得到
$$
\mathcal L e=D e+q\cdot(\nabla b+bp/2),\qquad
\mathcal L b=D b-q\cdot(\nabla e+ep/2).
$$
所以
$$
\tfrac12\mathcal L(e^2+b^2)=|\nabla e-bq/2|^2+|\nabla b+eq/2|^2
+\tfrac14(|p|^2+|q|^2)(e^2+b^2).
$$
标量满足 $\mathcal L U=0$。相加得
$$
D_0=v^2+w^2+4\sum_i(e_i^2+(b'_i)^2)+|U|^2\ge0,\qquad \mathcal L D_0\ge0 .
$$
这一步只在真空背景使用，未要求一般耦合的整个靶空间具有非正曲率。

### 2.3 端点与零核

$w=S\delta d/L$，$e_i^2=S(\delta c_i)^2/L$，$(b'_i)^2=S(\delta b_i)^2/L$。故平方后的 $D_0$ 在轴和视界正则，$S D_{0,y}$ 在两轴消失，$\Delta D_{0,r}$ 在视界消失。尽管 p 在轴旁有极点，开区间上的平方和等于连续的 $\mathcal L D_0/2$，端点取值不影响积分。令
$$
m(r)=\int_{-1}^1 D_0\,dy,\qquad F_0=\Delta m'(r).
$$
则 $F_0'=\int_{-1}^1\mathcal L D_0\,dy\ge0$。$F_0(h)=0$ 给出 $m'\ge0$，同时 $m\ge0$ 且 $m(\infty)=0$。故 m 恒零。由连续性各点的 $D_0$ 为零，开区域所有归一化因子严格正，再用连续性恢复所有原场均为零。

这验证了 [RotationJacobi.branch](../LeanSmallProblems/BlackHoles/RotationJacobi.lean) 的 `flux`、`faithful` 和上述 `hc` 输入。Fredholm 择一定理给出 A 的有界逆。解析逆函数定理作用于平移残差即得定理一，沿方向的收敛和几何截断误差由 [RotationConvergence](../LeanSmallProblems/BlackHoles/RotationConvergence.lean) 给出。

## 3. 在自旋上不截断的二阶项

设 $\boldsymbol\sigma_2$ 表示电荷的二次齐次项。对任意 Q，先把上轮的 Kerr–Newman 式子作为试探场，标量取零。总电荷平方 $q_c^2=\sum_i Q_i^2$，保持 h 与 J 固定，试探场参数 $M_Q,a_Q,R_Q$ 按上轮 §5 选取。它们在电荷中为偶函数，零阶分别是 $M,a,R$。所有引力、电磁及扭转方程都满足，只有标量方程可能有残差。该残差二阶起步，所以解析解的一阶场和试探场相同。

具体地，记
$$
\Pi(a,R,y)=R^4-6a^2 R^2y^2+a^4y^4,\qquad
T_Q=\frac{\Pi(a_Q,R_Q,y)}{(R_Q^2+a_Q^2 y^2)^3}.
$$
将[上轮的四个电磁分子](rotation-coupling.md)代入电能减磁能，结果恰为 $Q_i^2 T_Q$，见 `maxwell_source`。于是真实标量场的二次方程和解为
$$
\mathcal L\boldsymbol\sigma_2=2\mathbf B(Q)T_0,\qquad
\boxed{\boldsymbol\sigma_2=-\frac{R}{M\Sigma}\mathbf B(Q).}
$$
[RotationScalar.equation](../LeanSmallProblems/BlackHoles/RotationScalar.lean) 用实际的两次求导验证该式。此解在视界正则并在无穷远衰减，差满足标量齐次方程，故唯一。$a=0$ 时 $h=2M,\ R=r$，恢复上轮的 $-2\mathbf B/(hr)$。

**两个可检验的后果。** 若 $\mathbf B\ne0$，视界两极相对赤道的二阶幅度比是
$$
\frac{P}{2M}=\frac{1+\sqrt{1-a^2/M^2}}2 .
$$
例如 $|a|/M=0.8$ 时为 $0.8$。另一方面，源的标量因子 $\Pi$ 在视界或外部某处变负，当且仅当 $|a|/M>1/\sqrt 2$。证明用 $\Pi(a,P,1)=4P^2(M^2-2a^2)$ 和 $P^4\Pi(a,R,y)\ge R^4\Pi(a,P,1)$，见 `source_threshold`。等号时极点的源为零。这里的阈值针对二阶源，不能据此推断完整非线性源有完全相同的阈值。

## 4. 从二阶解到完整非线性标量的符号

### 4.1 避免除以可能很小的平衡向量

给方程临时加入独立的标量源参数 $\beta\in\mathbb R^k$。具体地，保持其余方程不变，要求未除权标量行满足
$$
\mathcal L\boldsymbol\sigma-\mathcal S(z)=-2\beta T_Q,\qquad
\mathcal S(z)=2\sum_i\boldsymbol\alpha_i(\mathcal E_i-\mathcal M_i).
$$
这里 $\mathcal E_i,\mathcal M_i$ 是[上轮 §3.1](rotation-coupling.md) 的电磁能。$T_Q/W$ 属于目标空间且解析依赖 Q。可把 $r^2 T_Q$ 写成 $1/r\in[0,1/h]$、y 和 $q_c^2$ 的解析表达式，分母在中性点附近有统一正下界。由定理一的局部逆得到联合解析的 $z(Q,\beta)$。取 $\beta=0$ 是实际解，取 $\beta=\mathbf B(Q)$ 恰好是试探解，后一句使用了局部唯一性。

定义取值于有界偶函数空间的映射
$$
H(Q,\beta)=r^2\mathcal S(z(Q,\beta)).
$$
它也是解析的。事实上两个电磁能都含 $L^{-1}=r^{-2}e^{-x}$，乘回 $r^2$ 后所有剩余操作都是有界导数、代数运算与指数。把所有电荷反号，同时把 c、b 反号，方程不变且 $T_{-Q}=T_Q$。由局部唯一性 H 关于 Q 为偶，$Q=0$ 时 c、b 都为零，故 $H(0,\beta)=0$。

记 $G=D_\beta H$。在每个足够小的 $\beta$ 处，$G(0,\beta)=0$ 且全导数 $DG(0,\beta)=0$。其中电荷方向由偶性给出，源方向由恒零给出。利用 DG 在小球内 Lipschitz，先沿电荷线段估计 G，再沿源线段估计 H，得到
$$
\|H(Q,\beta)-H(Q,0)\|\le C_1\|Q\|^2|\beta|.
$$
[RotationRemainder.uniform](../LeanSmallProblems/BlackHoles/RotationRemainder.lean) 证明该 Banach 空间估计。取 $\beta=\mathbf B(Q)$，利用 $H(Q,\mathbf B)=2r^2\mathbf B T_Q$ 和 $\|r^2(T_Q-T_0)\|\le C_2\|Q\|^2$，可得
$$
\mathcal R=\boldsymbol\sigma+\frac{R}{M\Sigma}\mathbf B,\qquad
|\mathcal L\mathcal R|\le C_3\|Q\|^2|\mathbf B|/r^2 .
$$
这里从未把估计除以平衡向量的长度。

### 4.2 一个含视界和两极的最大值估计

取 $t=h/r\in[0,1]$，则
$$
\mathcal L=t^2\partial_t((1-t)\partial_t)+\partial_y((1-y^2)\partial_y),
\qquad \mathcal L t=-t^2 .
$$
若标量函数 f 在 $t=0$ 连续为零，且 $|\mathcal L f|\le Kt^2$，则 $|f|\le Kt$。证明取 $c>K$，若 $\pm f-ct$ 在矩形上有正最大值，则该点 $t>0$。每个方向的加权通量在极大点为零，内点因一阶导数为零，边界因权重为零。若通量导数严格正，则在左邻域通量负或右邻域通量正。取存在的那一侧，用中值定理与极大性矛盾。故两个通量导数都非正，与 $\mathcal L(\pm f-ct)>0$ 矛盾。令 c 下降到 K 即得。

对 $\mathcal R$ 沿任意单位向量作投影应用此估计，得到定理二的余项界。所需光滑性在开区域直接成立，轴和视界由偶延拓及 $m\ge10$ 保证。$t=0$ 只用连续衰减。由于 $a^2=P(P-h)$，$2M=2P-h$ 和 $R=r+P-h$，有
$$
\frac{R}{M\Sigma}\ \ge\ \frac{h}{2M^2r}.
$$
等号可在视界极点达到。与余项界合并，
$$
\mathbf B\cdot\boldsymbol\sigma
\le-\left(\frac{1}{2M^2}-C\|Q\|^2\right)|\mathbf B|^2\frac h r.
$$
这证明所称严格符号。[RotationBarrier](../LeanSmallProblems/BlackHoles/RotationBarrier.lean) 中 `flux`、`comparison`、`bound`、`kerr_lower` 与 `alignment` 对应以上各步。特别地，符号结论作用于完整的局部非线性约化解。它不依赖把级数截断到二阶。

## 5. 与四维时空及文献的关系

**重建检查。** 用[时空重建稿 §6](rotation-orders.md) 的记号，在本模型将 $L_0$ 取为 $r^2$，$\bar v$ 换成 x。以角速度 $\omega$ 代替该节的 W，写 $H_r=d_r-4\sum_i b_i c_{i,r}$，则
$$
\omega_r=-L^{-2}N,\quad\omega_y=\Delta L^{-2} H_r,\qquad
A_{\tau i,r}-\omega\psi_{i,r}=-w_i^+ E_i,\quad
A_{\tau i,y}-\omega\psi_{i,y}=\Delta w_i^+ c_{i,r}.
$$
混合偏导的相容性就是扭转方程与电势方程。故在视界 $\omega$ 及 $A_{\tau i}-\omega_H\psi_i$ 都是常数。因 $N=6J+O(r^{-8/15})$，无穷远静止系中 $\omega\sim 2J/r^3$（$J=0$ 时读作首项系数零）。取向和归一化还可与上轮 Kerr–Newman 精确解核对。新的多个标量在靶度规里仅加普通梯度平方，角导数在轴消失，径向 s 导数在视界消失，不产生新的轴极点。以上检查没有独立证明四维约化的每个分量、视界两侧延拓和全局因果结构。本文两个定理的对象均为约化边值问题。

**与单场先例对照。** [Pacilio 2018，式 (24)](https://arxiv.org/abs/1806.10238) 已给出弱电荷时单膨胀子标量单极荷的自旋无关性。这里 $\sigma=2\varphi$，单场 $\mathbf B=\gamma Q^2$，二阶项给出 $\varphi_2\sim-\gamma Q^2/(2MR)$，相容。远场首项与视界角分布可以有不同的自旋依赖。[Herdeiro 等 2025](https://arxiv.org/abs/2506.15798) 可用于一般单场耦合的数值对比。本文未认定二阶公式或更强结论的首创性。

**复核范围。** Lean 验证了平方和、给定通量输入时的零核及条件分支、显式二阶解的微分方程、源的符号阈值、抽象解析余项和退化边界比较估计。具体函数空间、投影到通量方程、试探解与辅助源的识别、H 的偶性和这些定理的物理组合属于纸笔证明，尚待独立复核。四模块共 27 条公开定理，经 Lean MCP 主定理检查及逐项公理检查，全仓构建通过，仅有原 Erdős #677 警告。未枚举。
