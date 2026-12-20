# 旋转双电荷黑洞的临界三次项

[多电荷后续稿](rotation-moments.md) 讨论临界面的局部延拓、同时临界的多个标量、成对和单形族的根数，以及强弱不等时的单侧障碍。

## 1. 固定几何参数以后，哪些电荷可以取到

本文继续研究[首个零模式](rotation-parity.md)的算例。四维、定常轴对称、一个实标量、两个 Maxwell 场，无轴子、标量势和磁单极。作用量与势函数采用[约化稿](rotation-coupling.md) §3。取耦合 $+s,-s$，固定 Weyl 视界杆长 $h=\sqrt{11}/5$ 和角动量 $J=4/5$。背景为质量一、总电荷模 $q_0=1/2$ 的平衡 Kerr–Newman 解。令
$$
Q_1=(q_0+m+\delta)/\sqrt2,\qquad Q_2=(q_0+m-\delta)/\sqrt2 .
$$
$m$ 改变共同电荷，$\delta$ 调节电荷差。固定 $s=s_*$ 为上篇**准确的首个临界耦合**，并非其近似小数。保持渐近标量值和规范约定不变。质量可以随解变化。

**条件定理。** 采用上篇线性核对应、[解析 Fredholm 分解](rotation-bridge.md)和[变分约化](rotation-strength.md) §7 的输入，结合本文的外部区间计算，在原加权约化问题中有以下局部结论。

1. 任意给定足够小的背景邻域，都有一个正的电荷半径，使半径内每对 $(m,\delta)$ 至少有一个解落入该邻域。无需再调整 $h,J$ 或 $s$。
2. 保持电荷和时，局部解唯一，零模式振幅与电荷差的实立方根同阶。允许连续反解，但不能在原点可微反解。
3. 取 $\delta=0$，对足够小的正 $m$，同一组边界参数有三支近邻解。一支仍为常标量，另两支由交换规范场和标量反号互换。对足够小的负 $m$ 只有平衡支。
4. **无法在整个二维电荷邻域连续选出一支穿过原点的解。** 存在性和连续选解在此分开了。临界点本身仍可做到所选解在该点连续。

这是一个背景上的局部结论。四维解释依赖[重建稿](rotation-spacetime.md)的正则性输入。未证明任意耦合矩阵的每个临界点都如此，也未证明动力学稳定性。本文是待独立复核的计算机辅助证明稿。

## 2. 解析约化与要验证的两个数

沿 $\delta=0$ 减去随 $m$ 移动的平衡解。取一维核向量 $z_*$，归一化见 §6。按前稿在加权空间做 Lyapunov–Schmidt 约化。核与余核由交换两个规范场同时反号标量的对称变换乘以 $-1$。投影可对这个二元群平均，取不变的补空间。以 $b$ 表示核坐标，补空间方程给出解析场，解的最后一个条件是标量方程 $G(b,m,\delta)=0$。

取 $G$ 为约化作用量关于 $b$ 的导数。作用量取[强耦合稿 §7](rotation-strength.md)的两倍靶能量除以背景外视界半径 $P$。参数变化时可用带新参数的 Kerr–Newman 试探场作参考，减去常数项并保留一阶残差。该残差由[带电背景稿 §5](rotation-bridge.md)显式给出，配对可积。也可直接把剩余残差与场的 $b$ 导数配对。配对在余核补方向非退化，故标量方程与完整方程等价。

由核条件和[上篇 §6–7](rotation-parity.md)的电荷差配对，
$$
G_b(0)=0,\qquad \lambda=G_\delta(0)\ne0.
$$
补场对 $\delta$ 的导数与核配对为零。可解析解出 $\delta=\delta(b,m)$，它关于 $b$ 为奇函数。记 $F=-\lambda\delta(b,m)$。令 $\kappa$ 为约化作用量中 $b^4$ 系数的两倍，$\nu$ 为沿平衡支二次型在核向量上的 $m$ 导数。于是
$$
F(b,m)=b\big[\nu m+2\kappa b^2+O(m^2+|m|b^2+b^4)\big].
$$
求 $\nu$ 时延拓核向量的导数都与核配对消失。将 $\delta$ 代回也不改变这两个系数，因为 $G$ 的 $\delta$ 系数在原点为 $\lambda$。

本文要核对的符号有相当余量，
$$
\boxed{0.418<\kappa<0.419,\qquad -1.924<\nu<-1.923.}
$$
数值随核的尺度改变，符号不变。§3–5 推导四次型与计算公式，§6–10 证明误差界，§11 从符号推出 §1。

## 3. 固定矩形上的场与能量

沿用上篇 $t=P/R,\ y=\cos\theta,\ S=1-y^2$，$0<t<1,\ |y|<1$。在平衡支上取 $q=q_0+m$，
$$
\begin{aligned}
&M^2=J^2/M^2+q^2+h^2/4,\quad P=M+h/2,\quad j=J/(MP),\\
&C=2M/P,\quad r_0=q^2/P^2,\quad d=(1-t)(1-(C-1)t),\\
&z=jty,\quad K=1+j^2t^2,\quad V=1+z^2,\quad D=K^2-j^2t^2dS,\\
&W=jt^3(C-r_0t)/D,\quad A=2qyK/(PV),\quad B=2qjtS/(PV).
\end{aligned}
$$
$A,B$ 是沿电荷方向的 $2\chi/P,2\psi/P$。对普通坐标微分 $\partial f=(f_t,f_y)$，引入权和线性泛函
$$
H=\frac VD\operatorname{diag}(d\,t^2/S,1),\quad
\beta=\frac{t^2V}{SD},\quad H_w=\beta H,\quad
j_W=(-W_y,W_t),\quad \mathcal J(a)=j_W\cdot a.
$$
记 $\langle a,b\rangle_H=a^\top H b$，$|a|_H^2=\langle a,a\rangle_H$，$Z_w=|j_W|^2_{H_w^{-1}}$，$E'(u)=d u_t^2+S u_y^2/t^2$。下文无标记积分均按 $dt\,dy$。式中的 $d\,t^2$ 是函数乘积。

在垂直于电荷的单位方向取一阶标量和电磁振幅 $(u,f,g)$。$f,g$ 分别是 $2\delta\chi/P,2\delta\psi/P$。记 $l=s u$，
$$
\begin{aligned}
V_0&=|\partial A|_H^2+|\partial B|_H^2,&
V_1&=\langle\partial A,\partial f\rangle_H-\langle\partial B,\partial g\rangle_H,\\
V_2&=|\partial f|_H^2+|\partial g|_H^2 .
\end{aligned}
$$
则二次型为
$$
H_s[u,f,g]=\int [E'(u)+V_2-2g\mathcal J(\partial f)+2lV_1+l^2 V_0/2].
$$
这与上篇 §2 一致。以下取 $m=0$，仅在求 $\nu$ 时对背景求导。记 $E(u)=\int E'(u)$。

## 4. 四次项为什么要解一次平行方程

取标量及垂直电磁分量为 $b(u,f,g)$。按交换对称性，二阶修正在平行块。设 $w_2=(x,p,r,w)$，实际变化为
$$
\Delta\log g_{\phi\phi}=b^2 x,\quad
(2\Delta\chi_\parallel/P,2\Delta\psi_\parallel/P)=b^2(p,r),\quad
\Delta Y/P^2=b^2(w+Bp).
$$
定义
$$
\begin{aligned}
U&=\partial w+p\,\partial B-r\,\partial A-g\,\partial f,\\
C_1&=\langle\partial A,\partial p\rangle_H+\langle\partial B,\partial r\rangle_H,\\
C_2&=\langle\partial f,\partial p\rangle_H-\langle\partial g,\partial r\rangle_H .
\end{aligned}
$$
扭转一形式除以 $P^2$ 后的二阶项为 $U$，四阶项为 $-r\,\partial p$。对电磁项，在平行和垂直基中，电势的指数矩阵对角为 $\cosh(bl)$，非对角为 $\sinh(bl)$，磁势的非对角换号。再乘 $e^{-b^2x}$。扭转能乘 $e^{-2b^2x}$。逐项取两倍作用量的四次系数得
$$
\begin{aligned}
K_z(w_2)=\int\big\{&
 E'(x)+|\partial p|_H^2+|\partial r|_H^2-2x C_1+(V_0/2+2Z_w)x^2\\
 &-2r\mathcal J(\partial p)+|U|_{H_w}^2-4x\mathcal J(U)\\
 &+2l C_2+l^2 C_1+l^2 V_2/2+l^3 V_1/3+l^4 V_0/24\\
 &-x(V_2+2lV_1+l^2 V_0/2)\big\}.
\end{aligned}
$$
此处下标 $z$ 指整个一阶模式，区别于 §3 的坐标乘积。等价地写成
$$
K_z(w_2)=\mathcal A(w_2)+2L_z(w_2)+R_z,
$$
其中 $\mathcal A$ 令 $(l,f,g)=0$，$R_z$ 令 $w_2=0$。

由于出发点驻定，且一阶向量在核内，三阶场与一阶场之间的二次型配对为零。投影方程在二阶的余核分量因对称性消失，故真实二阶场满足 $\mathcal A(w_*,v)+L_{z_*}(v)=0$。由[平行平方和](rotation-bridge.md) §2.2，$\mathcal A$ 正定。因此
$$
\kappa=K_{z_*}(w_*)=K_{z_*}(w_2)-\mathcal A(w_2-w_*).
$$
只用一阶核向量而不校正会给出过大的上界。

## 5. 残差和计算输入

[复算程序](../scripts/rotation_cubic.py)取[整数表](../scripts/rotation_cubic.txt)中各项除以 $2^{90}$。首项为 $s_0$，其余按 $u,f,g,x,p,r,w$ 七块排列，径向指标在外。用 $J_n=P_n^{(0,1)}(2t-1)$。各块均含 $tJ_n$，角向因子如下。

| 分量 | 角向因子 | 角向次数 |
|:---|:---|:---|
| $u,x$ | $P_l(y)$ | 偶 |
| $f,p$ | $S P_l^{(1,1)}(y)$ | 奇 |
| $g,r$ | $S P_l(y)$ | 偶 |
| $w$ | $S^2 P_l^{(2,2)}(y)$ | 奇 |

前三块 $n<30,l<46$，后四块 $n<16,l<24$。记前者为 $a=(u_0,f_0,g_0)$，后者为 $w_0$。候选来自有限维变分求解、一次高精度残差校正及平行块线性求解。下文只证明这张固定表满足所需不等式，不依赖选取过程。

用 $\operatorname{div}$ 表示普通 $t,y$ 散度，$\Delta_0=\partial_t(d\partial_t)+t^{-2}\partial_y(S\partial_y)$。两组残差分别是 $H_{s_0}$ 与 $K_a$ 的一半变分密度。下式取表中的场，$l=s_0 u_0$，记 $T=H_w U-2xj_W$。
$$
\begin{aligned}
F_u&=-\Delta_0 u+s_0(V_1+lV_0/2),\\
F_f&=-\operatorname{div}H(\partial f+l\partial A)+\mathcal J(\partial g),\\
F_g&=-\operatorname{div}H(\partial g-l\partial B)-\mathcal J(\partial f),\\
F_x&=-\Delta_0 x+(V_0/2+2Z_w)x-C_1-2\mathcal J(U)-V_2/2-lV_1-l^2V_0/4,\\
F_p&=-\operatorname{div}H[\partial p+l\partial f+(l^2/2-x)\partial A]
      +\mathcal J(\partial r)+T\cdot\partial B,\\
F_r&=-\operatorname{div}H[\partial r-l\partial g+(l^2/2-x)\partial B]
      -\mathcal J(\partial p)-T\cdot\partial A,\\
F_w&=-\operatorname{div}T.
\end{aligned}
$$
散度作用于包含 $H$ 的整个通量。归一化 $L^2$ 残差平方为
$$
\int\left[t^2 F_u^2+(SD/V)(F_f^2+F_g^2)\right]
$$
以及将 $(u,f,g)$ 换为 $(x,p,r)$ 并在积分中加 $(SD F_w/(tV))^2$。§10 给出其平方根上界 $4\cdot10^{-17},2\cdot10^{-7}$。

## 6. 从残差到真正的零模式

记 $d\mu=t^{-2}dt\,dy$，$\nabla=(t\sqrt d\,\partial_t,\sqrt S\,\partial_y)$，$p_0=-\nabla\log\beta$，$D_+=\nabla+p_0/2$，$v=\sqrt\beta(f,g)$。此后范数按 $d\mu$。定义
$$
N(z)^2=E(u)+A_v,\quad A_v=\|D_+v\|_2^2=\int V_2,\quad M(u)=\int u^2/t .
$$
归一化背景电磁梯度 $\mathcal B=\sqrt\beta(\nabla A,\nabla B)$ 满足 $|\mathcal B|^2=t^2 V_0\le0.8^2t^2$。归一化扭转梯度 $\omega$ 满足 $|\omega|^2=t^2 Z_w\le4$，均由上篇 §3。背景方程给
$$
A_v=\int\big[|\nabla v|^2+(|p_0|^2/4+|\omega|^2/2+|\mathcal B|^2/4)|v|^2\big]\,d\mu .
$$
故扭转交叉项 $\int\omega\cdot(v_1\nabla v_2-v_2\nabla v_1)d\mu$ 绝对值至多 $A_v/\sqrt2$。由前稿 Hardy 估计，$\|(u,v)\|_2\le2N(z)$。

把真实核代表写作 $(s_0 u_*/s_*,f_*,g_*)$。在新变量 $z_*=(u_*,f_*,g_*)$ 上的二次型是 $\widehat H=H_{s_0}+\eta E$，$\eta=(s_0/s_*)^2-1$，上篇给 $|\eta|\le4\cdot10^{-6}$。在正反射扇区，取
$$
L_0(u)=\int (u/t)\,\Pi(u_0/t)\,t\,dt\,dy
$$
其中 $\Pi$ 保留 §5 标量基的 $l<32$。用[上篇 §4](rotation-parity.md)的 33 维压缩，试探次数取 $n<18,l<22$，核验
$$
H_{6.265383}-M/4+1000L_0^2>0.
$$
比较型仍可用，因原标量零阶损失小于 $38.32$，再扣 $1/4$ 仍小于 $39.1$。消去电磁场后对 $s^2$ 插值，在零端用 $E\ge0.49M$。将消元式写成 $(1+\eta)E-s_0^2\langle\mathscr T u,u\rangle$，下界为
$$
[0.49(1+\eta-\theta)+0.25\theta]M,\qquad \theta=(s_0/6.265383)^2
$$
在 $L_0=0$ 上成立。此系数大于 $0.2499$。

## 7. 先用粗界确定配对不为零，再改善误差

为简化数值，记 $H'=1.001\widehat H$。因为 $1+\eta\ge\theta$ 且 $\theta>0.9999$，在 $L_0=0$ 上有 $M\le4H'$。核的标量分量非零，且 $M>0$，故 $L_0$ 在核上非零。由此可唯一选定 $z_*$ 使 $L_0(u_*)=L_0(u_0)$，后者为非零投影的平方范数。

由 §6 的扭转界，扣去 $0.19 A_v$ 以吸收混合项，其余损失至多 $(0.8s_0)^2 M/0.19$。因此
$$
H'\ge0.99 E+0.1 A_v-140M,\qquad N^2\le6000 H'\quad(L_0=0).
$$
令 $e=z_*-a$，$n=N(e)$，$\rho=|\eta|$。§10 给 $E(u_0)\in(0.54,0.55)$、$N(a)<2$。因 $\widehat H(z_*,\cdot)=0$，与 $e$ 配对有
$$
n^2\le6000\cdot1.001(8\cdot10^{-17}+\rho\sqrt{0.55})n
\le6000(10^{-16}+\rho)n.
$$
先得 $n<0.025$。再将试探场的残差与真实核配对。标量内积 $E(u_0,u_*)\ge0.54-n$，故
$$
\rho(0.54-n)\le10^{-16}(2+n).
$$
代回第一式即得
$$
\boxed{\rho\le5\cdot10^{-16},\qquad N(e)\le4\cdot10^{-12}.}
$$
前两步对应 [RotationCubic](../LeanSmallProblems/BlackHoles/RotationCubic.lean) 的 coercive 和 refine_mode。整数表的 $s_0$ 与 $6.26538086496284918$ 相差小于 $10^{-18}$。特别有 $|s_*-s_0|<4\cdot10^{-15}$。

### 7.1 误差场本身的方程

在 $H_{s_0}$ 下，$e$ 的源为负的表中残差再减去 $\eta E(u_*,\cdot)$。后一项的强形式可由核的标量行估计。其除去 $\eta$ 后的 $L^2$ 范数至多
$$
\frac{0.8s_0\sqrt{A_{v_*}}+0.8^2 s_0^2\|u_*\|_2/2}{1+\eta}<100 .
$$
于是 $e$ 的归一化源范数不超过 $10^{-13}$。

## 8. 乘积误差与二阶响应

### 8.1 不从能量范数直接推一致收敛

写 $e=(u,v)$，其中电磁对已经归一化。记 $D e=(\nabla u,D_+v)$，$B_e^2=\int |e|^2(|\nabla e|^2+|p_0|^2|v|^2/4)d\mu$。有
$$
\|e\|_4\le4N(e),\qquad \||e|\,D e\|_2\le 2B_e\le10^{-18}.
$$
说明常数。令 $R=M+(h/2)\cosh\xi$。提升至 $\mathbb H^2\times S^2$ 上的双轴不变函数，体积变为 $4\pi^2/(h/(2P))$ 倍。上半平面坐标 $(x_1,r)$ 下乘积度规为 $r^{-2}(dx_1^2+dr^2+r^2d\Omega^2)$。将函数除以 $r$，欧氏四维的四次积分和 Dirichlet 能量恰与乘积度规下一致，能量等式由分部积分即得。用四维欧氏 Sobolev 不等式 $\|f\|_4\le\|\nabla f\|_2$（标准尖锐常数小于一），还原常数小于四。先用紧支撑场，再用前稿端点截断。

以 $|e|^2e$ 测试 §7.1 的方程。主部除 $B_e^2$ 外还有非负项。扭转项中对 $|e|^2$ 的求导反对称相消，余项绝对值至多 $2B_e\|e\|_4^2$。混合项含两项 $s_0u\mathcal B D_+v$ 及作用于 $|e|^2$ 的导数，由 $|D_+v|\le|\nabla v|+|p_0v|/2$ 得系数至多 $0.8s_0(2\sqrt2+2)<38$。源项用 $\||e|^2\|_4\le8B_e$，故
$$
B_e^2\le (40\|e\|_4^2+8\cdot10^{-13}\|e\|_4)B_e .
$$
核的原空间正则性及试探场的衰减允许上述乘积测试，也可先截断后取极限。

### 8.2 试探场与平行块的界

由 Jacobi 端点上界和导数公式，程序对 §5 三个未乘 $S$ 的分量分别核验值、$t$ 导数和恢复 $S$ 后的角向导数上界。三组分别小于 $(3,6,12),(5,11,22),(3,8,12)$。恢复 $\sqrt\beta$ 和 $\nabla$，得 $|a|<10,\ |Da|<100$。这里利用 $V/D\le1.362$，电磁径向项仍含 $\sqrt S$。

## 9. 确定四次系数与电荷斜率

记归一化平行试验向量为 $X=(x,\beta w,\sqrt\beta p,\sqrt\beta r)$，令 $\mathcal A(X)=1$。前稿平行平方和的前四项是反对称联络的导数平方，故 $|\nabla |X||$ 由其控制，Hardy 给 $\|X\|_2\le2$。由 $|\omega|\le2,|\mathcal B|\le0.8$，联络矩阵范数小于五，故 $\|\nabla X\|_2\le11$。楔积中含 $p_0$ 的三项给 $\|p_0 X_{\rm rest}\|_2\le8$，其中 rest 指除 $x$ 外三项。于是归一化的电磁梯度对以及 $\beta(\nabla w+p\nabla B-r\nabla A)$ 各自的 $L^2$ 范数小于 $40$。

### 9.1 展开后逐项传递

在 $d\mu$ 下记 $T_1=v_2D_+v_1,\ T_2=l D_+v,\ T_3=l^2$。真实模式用重标度变量，因此两边都取 $l=s_0 u$。对 $a,z_*$，这些量的 $L^2$ 范数分别小于 $21,141,1600$，各项之差均小于 $10^{-8}$。例如含场乘导数的差在乘 $s_0$ 前至多
$$
10N(e)+100\|e\|_2+\||e|D e\|_2 .
$$
平方差用 $s_0^2(2\|u_0\|_\infty\|e\|_2+\|e\|_4^2)$。由 §4，$R_z$ 是 $|T_1|^2,|T_2|^2/2,T_3\mathcal B\cdot(\pm T_2)/3,T_3^2|\mathcal B|^2/24$ 的积分。故 $|R_{z_*}-R_a|<2\cdot10^{-5}$。

$L_z$ 中除 $xV_2/2$ 外均由上述差乘平行梯度或 $x$ 控制，变化小于 $5\cdot10^{-6}$。剩余交叉项至多 $2\cdot100 N(e)$。平方项用 $xv$ 测试误差的电磁行，
$$
\left|\int x|D_+v|^2d\mu\right|
\le 11\||e|D e\|_2+2\cdot10^{-13}\|v\|_2
 + 4\||e|D e\|_2
 + 6.3(2\||e|D e\|_2+11\|e\|_4^2).
$$
这里反对称扭转项消去 $\nabla x$ 项。于是 $\|L_{z_*}-L_a\|_{\mathcal A^*}<10^{-5}$。由 §10，$\mathcal A(w_0)<2$，故 $|K_{z_*}(w_0)-K_a(w_0)|<10^{-4}$。二阶残差给 $\sqrt{\mathcal A(w_0-w_*)}\le4\cdot10^{-7}+10^{-5}<0.001$。代入 §4 得到 §2 的 $\kappa$ 界。

## 10. 求导、求积与可复算的界

### 10.1 沿共同电荷方向求导

求 $\nu$ 时在固定矩形上对 §3 的 $H_s$ 求 $q$ 导数，保持 $h,J$ 固定。$M'=P'=25/82$。采用 $t=P/R$ 识别邻近区域相当于改变核的延拓，对核上导数无贡献。脚本用一阶自动微分计算 $\partial_q H_{s_0}[a]$。电荷变化时须同时改变 $C,j,r_0,d,V,D,W$ 及 $2q/P$。

给出一个宽松的误差控制。出发点 $|j'|,|C'|,|r_0'|\le1$，$|d'|\le3d$，$|V'|\le2$，$|D'|\le10$，此处撇号均为 $q$ 导数。由上篇 §3 的显式分子，
$$
|\partial_q W_t|\le200t^2,\qquad |\partial_q W_y|\le200t^5d .
$$
用 $V/D>0.53$，扭转项导数可由 $2000N^2$ 控制。例如 $\|t g\|_{L^2(dt\,dy)}\le 2\sqrt{1/0.53}\,N$，其余导数由 $\int V_2$ 控制。又 $|\partial_q H|\le15H$（二次型意义），$\partial_q\partial A,\partial_q\partial B$ 的 $H$ 长度之和小于 $100$，由 §3 求导并提出径向的 $S$ 即得。逐项 Cauchy 给出 $|\partial_q H_{s_0}|\le10^6 N^2$。极化后用 §7，代入真核误差小于 $2\cdot10^{-5}$，包括额外的 $\eta\,\partial_q E$ 项。因此 §2 的 $\nu$ 界成立。

### 10.2 多项式与有理函数的区间计算

记 $L=D^3 V^4\ge1$。脚本将 §5 的两项残差平方密度乘 $L^2$ 后积分，得到上界。$E'(u_0),D V_2$ 直接积分。对 $K_a(w_0),\mathcal A(w_0),\partial_q H_{s_0}[a]$ 三个有理密度 $B_0$，同时计算 $B_0$ 与 $(L B_0)^2$ 的 Gauss 和。

所有分母均可直接核对。$U_t$ 含 $S^2$，$U_y$ 含 $S$，$W_y$ 含 $t^5d$，$W_t$ 含 $t^2$。$tF_u,tF_x$ 消去角向的 $1/t$，$F_w/t$ 正则。电磁通量最多含 $D^{-1}V^{-1}$，散度后最多 $D^{-2}V^{-2}$，$T$ 中的 $V^2$ 抵消背景导数分母。$Z_w$ 最多含 $D^{-2}V^{-2}$。因此上述残差加权平方和 $L B_0$ 均为多项式。

## 11. 有限证书与局部分支

### 11.1 积分误差

每个一阶场的双次数至多 $(30,47)$，二阶场至多 $(16,27)$。§4 中最高的纯场项为四个一阶因子。背景系数清分母后额外次数可按 $D$ 的 $(4,2)$、$V$ 的 $(2,2)$ 计。例如 $L|U|_{H_w}^2$ 中系数为 $D V^6$ 乘 $t^2/S$ 和梯度权，含背景导数时每个分子至多 $(4,4)$ 并抵消一个 $V^2$。逐项留宽，$L B_0$ 双次数至多 $(170,220)$，残差加权平方至多 $(320,360)$，$E',D V_2$ 更低。两轴各用 224 点 Gauss–Legendre，角向由偶性只算正半轴，分别精确至 447 次。节点、权、表和运算由 Arb 包围。自动微分中的整数除数先转入 Arb，以避免 Python 的整数负次幂产生浮点近似。

对 $1/L$，将 $D/1.43-1$ 和 $V/1.19-1$ 分别代入负三次、负四次二项展开，截至 32 和 24 次。两变量绝对值小于 $0.31,0.16$，尾项用下一项除以一减后续最大比，乘积误差小于 $10^{-11}$。所得多项式双次数至多 $(176,112)$，乘 $LB_0$ 仍精确。因三项的 $\|LB_0\|_2$ 分别小于 $8,61,46$，积分与正权求积各用一次 Cauchy，差小于 $10^{-8}$。程序无需实际构造这个多项式。

| 量 | 严格留宽后的范围 |
|:---|:---|
| 一阶残差、二阶残差 | $<4\cdot10^{-17},\ <2\cdot10^{-7}$ |
| $E(u_0),\ \int V_2$ | $(0.54,0.55),\ <3$ |
| $K_a(w_0),\ \mathcal A(w_0)$ | $(0.4187,0.4188),\ (1.68,1.69)$ |
| $\partial_q H_{s_0}[a]$ | $(-1.92364,-1.92361)$ |

### 11.2 给定两个电荷时的存在性

回到 §2，解 $F(b,m)=-\lambda\delta$。在 $m=0$ 时 $F$ 局部严格递增，因导数在去心邻域为 $6\kappa b^2+O(b^4)>0$。故
$$
b=\sqrt[3]{-\lambda\delta/(2\kappa)}\,(1+O(|\delta|^{2/3})).
$$
取任意小的固定振幅界 $\epsilon>0$，两端 $\pm\epsilon$ 的函数值异号，由连续性，充分小的 $m$ 仍统一夹住零附近一段开区间。介值定理给每对小电荷一个解，且此小闭区间内的任何选解都在参数趋零时趋零，因为唯一可能的聚点为零。

## 12. 三支解与连续选解的限制

### 12.1 同一电荷下的不同解

写 $F=b\,H_1(b^2,m)$，其中 $H_1$ 解析且 $\partial_1 H_1(0,0)=2\kappa>0$。所以当 $\delta=0$ 时，除 $b=0$ 外只有
$$
b^2=-\nu m/(2\kappa)+O(m^2).
$$
因 $\nu<0$，正 $m$ 有两个非零实根，负 $m$ 没有。另两支标量在一阶已非零。对每个这样的小正 $m$，三根都是单根，故对充分小的非零电荷差，三支解仍存在。这里固定的是 $h,J,Q_1,Q_2,s$，没有附加固定 ADM 质量条件。

再看 $\partial_b F=\nu m+6\kappa b^2+O(m^2+|m|b^2+b^4)$。它作为 $b^2$ 的函数在原点附近严格递增。对小正 $m$，有一对转折点
$$
b_\pm=\pm\sqrt{-\nu m/(6\kappa)}(1+O(m)),\qquad
F(b_\pm,m)=\tfrac23\nu m b_\pm+O(m^{5/2}).
$$
故三根区的电荷差半宽为常数乘 $m^{3/2}$ 的首阶。转折点之间 $F$ 递减，之外递增。

### 12.2 为什么不能连续穿过整个邻域

假设存在穿过原背景的连续选解。缩小邻域使其核坐标始终在上述区间。取固定小 $d>0$，再取充分小的正 $m$ 使两转折值绝对值小于 $d$。在输出 $-d,d$，选解只能分别落在负、正外支。随输出连续变化时它必经过 $b=0$，这只能发生在输出零。随后从零走到正外支必经过某个小正 $t$，但 $F(t,m)<0$，矛盾。这里输出指 $-\lambda\delta$。这也解释了上篇允许微调几何参数时的连续选解为何不能直接加强。

### 12.3 核验范围

~~~bash
OPENBLAS_NUM_THREADS=1 python scripts/rotation_parity.py
OPENBLAS_NUM_THREADS=1 python scripts/rotation_cubic.py
lake build
~~~

依赖 python-flint 0.9.0、NumPy 和 SciPy。[RotationCubic](../LeanSmallProblems/BlackHoles/RotationCubic.lean) 处理给定估计后的误差改善、二阶余量与区间传递。[RotationCusp](../LeanSmallProblems/BlackHoles/RotationCusp.lean) 证明抽象端点覆盖、反射三根以及连续右逆的障碍。Lean MCP 和全仓构建已检查这两个模块，9 项定理仅依赖标准三公理。背景与微分算子、解析约化、乘积界、次数核算、Arb 程序及四维重建仍在 Lean 之外。本文未作独立审稿或优先权判断。
