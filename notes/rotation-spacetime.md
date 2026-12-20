# 非极端旋转黑洞的轴、视界与四维时空重建

## 1. 条件定理和重建公式

**问题。** [上轮的显式下界](rotation-energy.md)控制了归一化场值和局部梯度能量。但如果直接除以旋转轴上消失的因子，连续性不能保证商有界。本稿把这些因子解释为辅助球面上一阶、二阶角向模式的零点，再检查四维度规。以下是待独立复核的数学证明稿，Lean 覆盖范围见 §9.3。

**模型。** 四维，度规号差 $(-+++)$，几何单位 $G_N=1$，无轴子和标量势，作用量密度除去体积元为
$$
\mathcal R-\tfrac12|\partial\sigma|^2-\sum_i k_i F_i^{\,2},
\qquad k_i=\exp(-\alpha_i\cdot\sigma),\qquad F_i=d\mathcal A_i.
$$
标量和规范场各有任意有限个。考虑[约化方程](rotation-coupling.md) §3 的定常轴对称分支。视界轴段长 $h>0$，$\phi$ 的周期为 $2\pi$，令
$$
r=\tfrac h2(1+\cosh s),\quad y=\cos\theta,\quad
S=1-y^2,\quad\Delta=r(r-h),\quad L=r^2e^x,\quad X=SL .
$$
用 $\tau$ 表示时间，$\lambda$ 表示电荷改变量。约化势按
$$
\chi_i=Q_i y+S c_i,\qquad \psi_i=S b_i,\qquad
Y=2J(3y-y^3)+S^2 d
$$
归一化。$Q_i$ 在此表示改变后的电荷。固定角动量 $J$ 和 $h$，质量可以变化。

**输入。** 使用上轮 §1、§2、§4、§6 的结论和前提。具体需要开外部的约化解、归一化差场的一致收敛和有限能量估计，以及每阶原有的正则轴值。这些输入的具体 PDE 证明仍有纸笔部分。初始电荷 $q n$ 满足 $q>0,\ |n|=1$ 和
$$
\sum_i n_i^2\alpha_i=0,\qquad
\sum_i n_i^2(\alpha_i\cdot u)^2\le |u|^2 \quad\text{对一切 }u .
$$
允许 $Q=q n+\lambda V$，其中 $V$ 是任意实单位向量。沿用上轮充分半径 $\rho_*=q/[1640 B(1+30B)d_*]$，$B,d_*$ 为该文 §1 的 $B,d$，与扭转场 $d$ 区分。

**结论。** 在以上输入下，$|\lambda|<\rho_*$ 时，$x,\sigma,c_i,b_i,d$ 在两个轴、视界及其交点都有实解析的局部空间延拓。对实参数，§5–7 的积分给出渐近平坦四维外部解
$$
\boxed{g_4=-\frac{\Delta}{L}d\tau^2+
 SL(d\phi-Wd\tau)^2+\frac{C^2}{L}\left(\frac{dr^2}{\Delta}+d\theta^2\right)},
\qquad \mathcal A_i=A_i d\tau-\psi_i d\phi .
$$
$C=r^2e^f>0$。旋转轴无锥缺陷，$r=h$ 对应可局部跨越的非退化分叉 Killing 视界。视界截面为二球。结论未涉及最大延拓或由未来零无穷远定义的全局事件视界。

## 2. 同时消去视界和轴的坐标奇性

### 2.1 换成固定的参考因子

只在本节及 §3 用辅助变量。取 $u_*=\log(Sr^2)$，$p=\nabla u_*=2(\tanh(s/2),\cot\theta)$。梯度内积用 $(\partial_s,\partial_\theta)$，散度相对于 $\sinh s\sin\theta\,ds\,d\theta$。故
$$
\mathcal L=\partial_s^2+\coth s\,\partial_s+\partial_\theta^2+\cot\theta\,\partial_\theta,
\qquad \mathcal L u_*=0,\qquad |p|^2/4=1/S-h/r .
$$
令 $E_i=2\sin\theta\,c_i/r,\ D_i=2\sin\theta\,b_i/r,\ T=S d/r^2$。设
$$
\begin{aligned}
D_\pm&=\nabla\pm p/2,\qquad j=(0,-1/r),\qquad j_2=(0,-6J\sin\theta/r^2),\\
P_i&=Q_i j+D_+E_i/2,\qquad R_i=D_+D_i/2,\\
g&=j_2+\nabla T+pT-2\sum_i D_i P_i,\qquad
\eta_i^\pm=-x\pm\alpha_i\cdot\sigma .
\end{aligned}
$$
$P_i,R_i$ 是 $d\chi_i,d\psi_i$ 除以 $r\sin\theta$，$g$ 是 $\Theta=dY-4\sum_i\psi_i d\chi_i$ 除以 $r^2 S$。记 $\mathcal P_m=\mathcal L-m^2/S$。把散度方程展开，得到
$$
\begin{aligned}
\mathcal L x&=-2\sum_i(e^{\eta_i^+}P_i^2+e^{\eta_i^-}R_i^2)-e^{-2x}g^2,\\
\mathcal L\sigma&=2\sum_i\alpha_i(e^{\eta_i^+}P_i^2-e^{\eta_i^-}R_i^2),\\
(\mathcal P_1+h/r) E_i&=M_i:=2[-\nabla\eta_i^+\cdot P_i+e^{\eta_i^-}g\cdot R_i],\\
(\mathcal P_1+h/r) D_i&=2[-\nabla\eta_i^-\cdot R_i-e^{\eta_i^+}g\cdot P_i],\\
(\mathcal P_2+4h/r) T&=2\nabla x\cdot g+2\sum_i D_-D_i\cdot P_i+\sum_i D_i M_i .
\end{aligned}
$$
最后一行用 $(\operatorname{div}-p)g=2\nabla x\cdot g$，
$(\operatorname{div}-p)j_2=0$ 和 $(\operatorname{div}-p/2)P_i=M_i/2$。所以右边只含至多两个一阶导数的乘积。复参数时场方程中的点积双线性延拓，估计用 Hermitian 范数。

### 2.2 提升到光滑的辅助空间

在 $\mathbb H^2\times S^2$ 上取双曲径向坐标 $s$ 和球面极角 $\theta$，辅助经度记为 $\varphi$，与物理方位角 $\phi$ 不同。把 $x,\sigma$ 作为零模式，把 $E_i,D_i$ 同时乘 $e^{\pm i\varphi}$，把 $T$ 同时乘 $e^{\pm2i\varphi}$。此时 $\mathcal P_m$ 正是普通乘积拉普拉斯作用在第 $\pm m$ 模式上的径向部分。保留正负两个副本，复参数时不对振幅取共轭。

在两极附近，取 $a=\sin\theta\cos\varphi,\ b=\sin\theta\sin\varphi$。局部有
$$
e^{\pm i\varphi}(\partial_\theta\pm i\cot\theta\,\partial_\varphi)
=\cos\theta(\partial_a\pm i\partial_b).
$$
故升降模式的导数是光滑解析算子。对正 $m$ 模，升阶取 $\partial_\theta-m\cot\theta$，降阶取 $\partial_\theta+m\cot\theta$。双曲径向导数只成对缩并或乘 $\tanh(s/2)$，对应光滑梯度内积与解析径向向量场。

## 3. 穿过两个退化集合，再除去零因子

### 3.1 核对模式与有限能量

下表给出各分量的模式绝对值。双曲分量理解为径向一形式，缩并按辅助度规进行。

| 量 | 双曲分量 | 球面极角分量 |
|---|---:|---:|
| $\nabla x,\nabla\sigma$ | 0 | 1 |
| $P_i,R_i$ | 1 | 0 |
| $g$ | 2 | 1 |
| $D_-D_i$ | 1 | 2 |

例如 $g$ 的双曲分量中 $D_i(P_i)_s$ 用两个同号的一阶模式。$g_s(R_i)_s$ 用 $2+(-1)=1$。零模式的平方用正负模式相乘。$j_2$ 的角分量乘 $e^{i\varphi}$ 后正比于 $a+ib$。故 §2 的全部右侧都能写成解析系数的光滑半线性系统，导数至多二次。这里的升降只用于极点附近，普通内点可用原坐标。

记提升后的向量为 $U$。它在 $s=0$ 和球极连续。确切地说，[前稿](rotation-energy.md)的 $e,b,w$ 级数一致收敛，每一项在极点取零。用下标 0 表示初始显式背景，$m_i=Q_i/q$，则
$$
E_i=2m_i\frac{\chi_0-q y}{r\sin\theta}+e^{x_0/2}e_i,\qquad
D_i=2m_i\frac{\psi_0}{r\sin\theta}+e^{x_0/2}b_i,\qquad
T=T_0+2e^{x_0}\sum_i m_i\beta e_i+e^{x_0}w .
$$
这里 $\beta=\psi_0/(r\sin\theta\,e^{x_0/2})$，$\chi_0,\psi_0$ 是初始公共势。已知背景项为相应的正则模式。前稿 §4.1 还控制了 $\nabla(e,b,w)$ 和 $p_0(e,b,w)$，其中 $p_0=\nabla\log X_0$。后者控制提升时多出的 $\cot\theta$ 项，加上有界项即控制乘 $1/\sin\theta$。

为把能量界用到边界，取径向光滑截断 $\xi(r)$，在 $[h,R]$ 为一，远处为零。对上轮每个光滑比较函数 $G$ 及 $0\le F\le-\mathcal L G$，有
$$
\int_{[h,R]\times[-1,1]}F\,dr\,dy\le\int G(-\mathcal L\xi)\,dr\,dy .
$$
取 $\xi\ge0$。分部积分的端点通量由 $\Delta,S$ 消去。辅助空间体积元积分掉两个角度后正比于 $dr\,dy$，逐阶应用再求和，得 $U\in H^1_{\rm loc}$，包括角点。

### 3.2 去掉弱方程中可能的边界源

双曲原点和球极各自为实余维二的集合。距任一集合的距离为 $l$，在 $l\le\epsilon^2$ 取零，在 $l\ge\epsilon$ 取一，中间按 $\log l$ 线性插值。局部梯度平方积分为 $O(1/|\log\epsilon|)$。将几个截断相乘，估计仍成立。在开外部弱方程中用这些截断乘试验函数，梯度交叉项由 Cauchy 不等式趋零，右端由局部可积性收敛。故整个辅助空间满足同一个弱方程，交点也没有额外的分布源。

## 4. 从连续弱解到解析场与无穷远衰减

### 4.1 局部估计与解析除法

在辅助空间的小球中有 $|\Delta_g U|\le K(1+|\nabla U|^2)$。令 $\Phi(l)=\int_{B_l}|\nabla U|^2$，取同边值的调和延拓 $H_l$，用 $U-H_l$ 试验。几乎处处的半径有可用迹，连续零边值的 $H^1$ 试验可在坐标球中延零、缩小再磨光，一致且按 $H^1$ 逼近。最大值原理和调和内估计给出
$$
\Phi(\gamma l)\le K_1\gamma^4\Phi(l)+
 K_2\operatorname{osc}_{B_l}U\,[l^4+\Phi(l)].
$$
先选 $\gamma$ 小，再选 $l$ 小，使 $\Phi(l)$ 的系数至多 $\gamma^{7/2}/2$。迭代得 $\Phi(l)=O(l^{7/2})$。因此右端绝对积分也是 $O(l^{7/2})$。对局部 Dirichlet Green 势，梯度核与二阶核的近对角界为 $O(l^{-3})$、$O(l^{-4})$。两点相距 $\delta$，近区按二分环带求和得到 $O(\delta^{1/2})$，远区用二阶核乘 $\delta$ 亦得同阶。余下的调和部分光滑。故 $U$ 局部 $C^{1,1/2}$，再由 Schauder 估计和解析椭圆正则性定理得到空间实解析。复参数的实部与虚部作实系统处理。

在双曲原点的正规坐标中，径向解析函数按 $s^2$ 展开。在球极用 $z=a+ib$，第 $m\ge0$ 模的 Taylor 项 $z^j\bar z^k$ 只能有 $j-k=m$。提出 $z^m$ 后余下的是 $S$ 的解析函数。两个群作用可同时使用，故商在交点也是 $s^2,S$ 的联合解析函数。$r-h$ 与 $s^2$、$1\mp y$ 与 $S$ 局部解析等价，得到 $c_i,b_i,d$ 和 $x,\sigma$ 的端点正则性。

### 4.2 一致衰减

由 §3 的换元和前稿估计 $U=O(r^{-1})$。在远处固定小球上以中心半径 $r_0$ 放大 $U$，记 $V=r_0 U$。此处 $r/r_0$ 上下有界，§2 方程给出
$|\Delta_g V|\le K(1+|\nabla V|+r_0^{-1}|\nabla V|^2)$。
用截断平方乘 $V$ 试验，$V$ 一致有界，最后一项可吸收，得小球统一能量界。再用调和替换，线性项用 Young 不等式，误差至多 $(\epsilon+K/r_0)\Phi(l)+K_\epsilon l^4$。故同一迭代及内估计给出任意固定阶导数 $O(r^{-1})$。除去模式零因子后仍适用，按直径做一或二次 Taylor 积分除法即可。

对模式 $m=1,2$ 除以 $\sin^m\theta$，主算子变为
$$
\mathcal L_{2m+2}-m(m+1)+m^2 h/r,\qquad
\mathcal L_j=\partial_r(\Delta\partial_r)+S\partial_y^2-jy\partial_y .
$$
作用于 $r^{-\beta}$ 给出 $-[m(m+1)-\beta(\beta-1)+(\beta^2-m^2)h/r]r^{-\beta}$。取 $(m,\beta)=(1,7/4),(2,11/4)$，括号分别至少为 $11/16,19/16$。电磁行右侧先为 $O(r^{-2})$，用正负屏障及最大值原理得 $E_i,D_i=O(r^{-7/4})$。扭转行先同样改善到 $O(r^{-7/4})$，再代回得其右侧 $O(r^{-11/4})$，故 $T=O(r^{-11/4})$。每步在提升方程上用局部椭圆估计恢复导数后再除零因子。于是 $c_i,b_i,d=O(r^{-3/4})$。

取任意 $0<R<\rho_*$。在 $|\lambda|\le R$ 上，前稿的一致收敛给出紧集上的共同连续模，故 §4.1 的小球半径可统一选取，尾部估计也一致。在开外部对每个场逐点用半径 $R$ 的 Cauchy 公式。空间导数可由一致的高一阶界移入积分，且连续延至两端。对 Hölder 差商同样估计，故原[加权空间](rotation-convergence.md)中每个固定有限阶的第 $n$ 项系数范数至多为 $K_R R^{-n}$，这里用到权指数 $8/15<3/4$。

## 5. 从约化势恢复四维度规和规范场

### 5.1 三组积分

引入 Weyl 半平面坐标
$$
\rho=\sqrt{\Delta S},\qquad z=(r-h/2)y,\qquad
z+i\rho=\tfrac h2\cosh(s+i\theta).
$$
本节起 $\star d\rho=dz,\ \star dz=-d\rho$ 表示平面上的旋转，梯度、散度和内积均取平直 $(\rho,z)$ 坐标。令 $u=\log X$，$\Theta=dY-4\sum_i\psi_i d\chi_i$，由约化方程有
$$
\operatorname{div}(\rho X^{-2}\Theta)=0,\quad
\operatorname{div}(\rho (X k_i)^{-1} d\chi_i)=\rho X^{-2}\Theta\cdot d\psi_i,\quad
\operatorname{div}(\rho k_i X^{-1} d\psi_i)=-\rho X^{-2}\Theta\cdot d\chi_i .
$$
因此在单连通开外部按下式依次积分，取 $W,A_i$ 在无穷远为零。
$$
dW=\rho X^{-2}\star\Theta,\qquad
dA_i=W d\psi_i+\rho(Xk_i)^{-1}\star d\chi_i .
$$
实际计算可用无极点的形式。记 $H=d_r-4\sum_i b_i c_{i,r}$，$N=6J+S d_y-4yd-4\sum_i b_i\chi_{i,y}$，这里 $d_r,d_y$ 是扭转余量 $d$ 的偏导。则 $\Theta_r=S^2 H,\ \Theta_y=SN$，且
$$
\begin{aligned}
W_r&=-N/L^2,& W_y&=\Delta H/L^2,\\
A_{i,r}&=W\psi_{i,r}-\chi_{i,y}/(L k_i),&
A_{i,y}&=W\psi_{i,y}+\Delta c_{i,r}/(L k_i).
\end{aligned}
$$
例如 $W(r,y)=\int_r^\infty N(R,y)/L(R,y)^2\,dR$，其余按径向同样积分。闭性与无穷远的零角导数保证两式同时满足。由 §4 有 $W=2J/r^3+O(r^{-15/4})$，$A_i=Q_i/r+O(r^{-7/4})$。$W_H=W(h,y)$ 与 $\Phi_i=(A_i-W_H\psi_i)(h,y)$ 都是常数。

第三组积分决定轨道平面的尺度。设 $G$ 是下列靶度规的拉回，平方表示对称张量积。
$$
G=\frac{du^2+|d\sigma|^2+X^{-2}\Theta^2}{4}
+\frac1X\sum_i(k_i^{-1}d\chi_i^2+k_i d\psi_i^2).
$$
记 $D=G_{\rho\rho}-G_{zz},\ F=2G_{\rho z}$。取
$$
\mu_\rho=\rho D,\qquad \mu_z=\rho F,\qquad
e^{2\mu_0}=\frac{Sr^4}{(h/2)^2(\sinh^2s+\sin^2\theta)},\qquad f=\mu-\mu_0 .
$$
$\mu_0$ 对应零电荷 Schwarzschild 参考解。下节验证闭性，§7 验证 $f\to0$ 可作为积分常数。由 $d\rho^2+dz^2=(h/2)^2(\sinh^2s+\sin^2\theta)(ds^2+d\theta^2)$，轨道项 $e^{2\mu}X^{-1}(d\rho^2+dz^2)$ 正好给出 §1 的 $C^2/L$ 项。

## 6. 直接代回四维场方程

### 6.1 应力、Maxwell 和标量方程

约化映射 $\mathcal U$ 满足加权调和方程 $\operatorname{tr}\nabla d\mathcal U=-\mathcal U_\rho/\rho$。由度规相容和 Hessian 对称，
$\partial_j G_{ji}-\partial_i\operatorname{tr}G/2=-G_{\rho i}/\rho$。从而
$$
\rho(D_\rho+F_z)=-2G_{\rho\rho},\qquad
\rho(F_\rho-D_z)=-2G_{\rho z}.
$$
故 $d\mu$ 闭，且 $\Delta_0\mu=-\operatorname{tr}G$，$\Delta_0$ 为平面拉普拉斯。

把度规写成 $e^{2\nu}I_2\oplus\Lambda$，$\nu=\mu-u/2$，$\Lambda$ 为 $(\tau,\phi)$ 块，$\det\Lambda=-\rho^2$。以 $Z_i=(dA_i,-d\psi_i)^{\mathsf T}$ 记两列势的微分。四维 Maxwell 方程要求下列两分量的平面散度为零。
$$
\rho k_i\Lambda^{-1}Z_i=
\begin{pmatrix}-\star d\chi_i\\-W\star d\chi_i-\rho k_i X^{-1}d\psi_i\end{pmatrix}.
$$
第一行恒成立，第二行由 §5 磁势方程成立。又有
$$
e^{2\nu}k_i F_i^2=2X^{-1}(k_i|d\psi_i|^2-k_i^{-1}|d\chi_i|^2).
$$
设 $\mathcal D_0=\Delta_0+\rho^{-1}\partial_\rho$。由 $e^{2\nu}\Box_{g_4}\sigma=\mathcal D_0\sigma$ 和约化标量方程得 $\Box_{g_4}\sigma=-\sum_i\alpha_i k_i F_i^2$。

### 6.2 Einstein 方程的两个块

令 $J_j=\Lambda^{-1}\partial_j\Lambda$，$j$ 为平面指标，$A,B$ 为 Killing 指标。除平面联络外，非零 Christoffel 符号由 $\Gamma^A_{jB}=(J_j)^A{}_B/2$、$\Gamma^j_{AB}=-e^{-2\nu}\partial_j\Lambda_{AB}/2$ 及对称性给出。用 $\operatorname{tr}J_j=2\partial_j\log\rho$ 得
$$
\begin{aligned}
e^{2\nu}R^A{}_B&=-\partial_j(\rho J_j)^A{}_B/(2\rho),\qquad R_{jA}=0,\\
R_{ij}&=-\delta_{ij}\Delta_0\nu-\operatorname{Hess}_{e^{2\nu}I}(\log\rho)_{ij}
-\tfrac14\operatorname{tr}(J_i J_j).
\end{aligned}
$$
先记 $P=du,\ T=\Theta/X,\ l=d\log\rho$，$S_{ij}=\partial_i\sigma\cdot\partial_j\sigma/4$，$E$ 为 $G$ 中的电磁张量。逐点用常量共转使该点 $W=0$，求导时仍保留 $dW$。此点有
$$
J_j=\begin{pmatrix}2l_j-P_j&(\star\Theta)_j/\rho\\-W_j&P_j\end{pmatrix},
\quad (J_j)^\phi{}_\phi=P_j+W(\star\Theta)_j/\rho
\quad\text{（后一式在邻域内成立）}.
$$

## 7. 剩余的曲率恒等式、无穷远与角点

Einstein 方程右端为 $\tfrac12\partial_\mu\sigma\cdot\partial_\nu\sigma+
2\sum_i k_i(F_{i,\mu c}F_{i,\nu}{}^c-g_{\mu\nu}F_i^2/4)$。
由 $\mathcal D_0 u=-2\operatorname{tr}E-|T|^2$ 与 $d\Theta=-4\sum_i d\psi_i\wedge d\chi_i$，Killing 块给出
$$
e^{2\nu}R^\phi{}_\phi=\operatorname{tr}E,\qquad
e^{2\nu}R^\tau{}_\phi=-2\sum_i(d\psi_i\wedge d\chi_i)_{\rho z}/\rho .
$$
由 §5 的电势公式直接收缩 $F_i$ 得相同的右端。两侧此块均无迹且降指标后对称，故两项已足够。平面块用
$$
\begin{aligned}
\operatorname{tr}(J_iJ_j)&=(2l_i-P_i)(2l_j-P_j)+P_iP_j-2(\star T)_i(\star T)_j,\\
\Delta_0\nu&=-\operatorname{tr}G+\operatorname{tr}E+|T|^2/2+l\cdot P/2,\\
\nu_\rho/\rho&=D-P_\rho/(2\rho),\qquad \nu_z/\rho=F-P_z/(2\rho).
\end{aligned}
$$
代回得到 $R_{ij}=2S_{ij}+2E_{ij}-\delta_{ij}\operatorname{tr}E$，正是物质右端。这里使用二维恒等式 $(\star v)^{\otimes2}=|v|^2 I-v^{\otimes2}$。混合块两侧都为零。

### 7.1 两段轴与视界的共同尺度

以下 $G$ 拉回到 $(s,\theta)$，令 $\delta G$ 为与参考解之差。由 §5 的微分公式和保角坐标变换得
$$
f_s-i f_\theta=\frac{i\sinh s\sin\theta}{\sinh(s+i\theta)}
(\delta G_{ss}-\delta G_{\theta\theta}-2i\delta G_{s\theta}),\qquad
(\partial_s^2+\partial_\theta^2)f=-\delta G_{ss}-\delta G_{\theta\theta}.
$$
在无穷远，第一式括号中的主项为
$(\tanh(s/2)-i\cot\theta)(x_s-i x_\theta)$，乘上前因子后的误差为 $O(r^{-2})$，由 §4 的衰减及显式零因子一致成立。主项乘子与一之差为 $-i\sin\theta/\sinh(s+i\theta)$。所以 $df=dx+O(r^{-2})$，可取 $f=x+O(r^{-2})$。这给出通常的渐近平坦衰减，$g_{\tau\phi}=-2J S/r+O(S r^{-7/4})$，电荷按 $\chi_i$ 的轴值差归一化，磁单极为零。

还可读出质量。由 §2 和 §4，在辅助平直三空间的远端有 $r^2\Delta_{\mathbb R^3}x=\mathcal L x+h\,\partial_r(r\partial_r x)=O(r^{-2})$。将 $x$ 在内端平滑截为零。其 Newton 势在源点半径小于 $r/2$ 处展开到首项，其余按 $O(r^{-4})$ 的源估计，得 $x=m_1/r+O(r^{-2}\log r)$，余项每次求导的额外衰减由缩放内估计给出。空间度规在笛卡尔坐标下为 $(1+m_1/r)\delta_{ij}+h\,n_i n_j/r+O(r^{-2}\log r)$，$n$ 为径向单位向量。代入 ADM 面积分得质量 $(h+m_1)/2$。

置 $a=\sinh s,\ b=\sin\theta,\ c=\cos\theta,\ d=\cosh s$。有 $R=2b\delta G_{s\theta}=c x_s+O(b^2)$，$I=b(\delta G_{ss}-\delta G_{\theta\theta})=O(b)$。上式等价于
$$
ac f_s+db f_\theta=aR,\qquad db f_s-ac f_\theta=aI .
$$
轴上 $f_s=x_s,\ f_\theta=0$。由无穷远的共同归一化，两段轴均有 $f=x$，即 $C=L$。视界内点两导数都为零，故 $C(h,y)=C_H$ 为常量。

## 8. 两个角点与穿过视界的解析坐标

靠近任一角点，$\delta G$ 的对角项均为偶解析函数。$du$ 中的 $\cot^2\theta$ 项已被参考解抵消，剩余 $\cot\theta\,x_\theta$ 是解析的。电磁角向导数带 $\sin\theta$，双曲导数带 $S$，扭转项有更多消零因子。混合项乘 $2b$ 后为 $R=c x_s+O(ab^2)=O(a)$。所以
$$
(a^2+b^2)(f_s^2+f_\theta^2)=a^2(R^2+I^2),\qquad
|\nabla f|=O(|a|).
$$
该界与趋近方向无关。$f$ 连续补到角点。沿两边偶反射后，§7 的 Poisson 方程仍弱成立，因为法向导数为零，半径 $\epsilon$ 的小圆上通量为 $O(\epsilon^2)$。右侧偶解析，故 $f$ 解析，且可写成 $r-h,S$ 的解析函数。特别地 $L(h,\pm1)=C_H$。

### 8.1 分叉视界

记 $\kappa=h/(2C_H)>0$，$l=r-h$。在外部令
$$
U=-\sqrt l\,e^{-\kappa\tau},\qquad V=\sqrt l\,e^{\kappa\tau},\qquad
\phi'=\phi-W_H\tau,\qquad l=-UV .
$$
这里 $U,V$ 是局部坐标。记 $j=VdU-UdV$，则 $d\tau=j/(2\kappa l)$。直接展开度规得到
$$
\begin{aligned}
g_4={}&-\frac{r}{\kappa^2 L}dU\,dV+
\frac{C^2/r-r/(4\kappa^2)}{L l}(VdU+UdV)^2
+\frac{C^2}{L}d\theta^2+SL(d\phi'+H)^2,\\
H={}&\frac{W_H-W}{2\kappa l}\,j,\qquad
\mathcal A_i'=\frac{A_i-W_H\psi_i-\Phi_i}{2\kappa l}\,j-\psi_i d\phi'.
\end{aligned}
$$
已在外部作规范变换 $\mathcal A_i'=\mathcal A_i-\Phi_i d\tau$。三处分子在 $l=0$ 恒为零，按联合 Taylor 展开可除以 $l$。在 $U=V=0$ 时双零坐标块行列式为 $-h^2/(4\kappa^4 L^2)<0$。故可解析延拓，方程由解析恒等性保持。在 $U=0$ 或 $V=0$ 上，$\partial_\tau+W_H\partial_\phi=\kappa(V\partial_V-U\partial_U)$ 是法向零 Killing 场，未来支表面引力为 $\kappa$。

### 8.2 轴与视界同时正则

用 $X_1=\sin\theta\cos\phi',\ X_2=\sin\theta\sin\phi'$，$J_p=X_1dX_2-X_2dX_1$，$D_p=(C^2/[L(1-S)]-L)/S$。轴上 $C=L$ 使 $D_p$ 解析。角向度规精确等于
$$
L(dX_1^2+dX_2^2)+D_p(X_1dX_1+X_2dX_2)^2+2LJ_p H+SLH^2 .
$$
$-\psi_i d\phi'=-b_i J_p$ 也解析。轴上角向块为 $L I_2$，无锥缺陷。视界面积元为 $C_H\sin\theta\,d\theta d\phi'$。因此
$$
\boxed{\mathcal A_H=4\pi C_H,\qquad \kappa\mathcal A_H=2\pi h.}
$$

## 9. 适用范围、维数和复核清单

### 9.1 得到了哪种时空解

这是一套由收敛级数和一阶积分给出的局部参数族。若已知约化场，就能按 §5 沿径向积分出 $W,A_i$ 与 $f$，放入 §1 的度规，再用 §8 的坐标穿过两支局部视界。以初始 $M=1,\ a=4/5,\ q=1/2$、两个等电荷、耦合 $+1,-1$ 为例，在前稿输入成立时，上述构造适用于任意实单位方向的 $|\lambda|<1/1587520$。这里的 $M$ 只指初始质量。

作为归一化检查，Schwarzschild 情形有 $C_H=h^2$。平衡 Kerr–Newman 解有 $C_H=(M+h/2)^2+a^2$，$W_H=a/C_H$，给出通常的面积和表面引力。一般不平衡时 $C_H$ 由场和积分决定，不能直接沿用平衡公式。

### 9.2 更高维哪里不同

对具有标准渐近平坦端的 $D$ 维时空，空间旋转群 $SO(D-1)$ 的最大环面秩为 $\lfloor(D-1)/2\rfloor$。要通过一个时间平移及相互对易的轴旋转留下二维轨道空间，通常需要 $D-3$ 个独立旋转。故必须有
$$
D-3\le\lfloor(D-1)/2\rfloor .
$$
对 $D\ge4$ 只有四维和五维满足。五维可研究双轴对称，但需处理两套旋转数据和不同轴段的收缩方向，还可能有黑环。六维起，即使用尽所有对易旋转，一般也不能照搬本稿的二维 Weyl 计算。施加额外的非交换对称或等角动量条件，或研究特殊可积模型仍有可能。这个计数不排除高维黑洞，任意维真空 Myers–Perry 家族就是已知例子。

### 9.3 形式化范围

- [RotationLift](../LeanSmallProblems/BlackHoles/RotationLift.lean) 与 [RotationEnds](../LeanSmallProblems/BlackHoles/RotationEnds.lean) 核对模式共轭、角微分、屏障、含极点的尾部比较、能量迭代和维数计数。
- [RotationWeyl](../LeanSmallProblems/BlackHoles/RotationWeyl.lean) 与 [RotationCorner](../LeanSmallProblems/BlackHoles/RotationCorner.lean) 核对积分相容性、Maxwell 通量、应力、曲率分块后的代数及角点梯度界。
- [RotationHorizon](../LeanSmallProblems/BlackHoles/RotationHorizon.lean) 核对一元解析除法、双零坐标和轴坐标下的二次型、规范项和面积关系。

共 38 条公开定理，Lean MCP 核查主定理，逐项公理检查仅用 propext、Classical.choice、Quot.sound。全仓构建通过，原 Erdős #677 警告保留。未作数值枚举。具体 PDE 到模式系统的推导、弱解延拓、椭圆正则性、联合解析性、张量求导、全局积分和几何解释仍为纸笔证明。本文不声称已有独立复核、全局事件视界判定、一般闭式解或首创性。

**参考。** [Yazadjiev 的四维单场轴向约化](https://arxiv.org/abs/1009.2442)，[Emparan 与 Reall 的高维黑洞综述](https://arxiv.org/abs/0801.3471)，以及[本项目原有的静态背景重建草稿](rotation-orders.md) §6。解析正则性使用 C. B. Morrey, Jr., *On the analyticity of the solutions of analytic non-linear elliptic systems of partial differential equations. I. Analyticity in the interior* (1958)。
