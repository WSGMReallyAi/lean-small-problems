# 双电荷旋转背景的首个临界耦合

[后续证明稿](rotation-parity.md) 收紧夹界，分析核的重数、赤道反射性和电荷变化，并讨论任意有限耦合下允许杆长或角动量微调的连续选解。

## 1. 两个首临界值的严格夹界

沿用[强耦合稿](rotation-strength.md) §1、§4、§6 的模型、归一化和弱核对应。取四维无轴子、无标量势的两个指数耦合 Maxwell 场，耦合为 $+s,-s$，$s\ge0$。固定
$$
\begin{gathered}
M=1,\quad a=4/5,\quad q=1/2,\quad Q_1=Q_2=q/\sqrt2,\\
P=1+\sqrt{11}/10,\quad k=2-P,\quad h=P-k .
\end{gathered}
$$
此处 $M$ 是背景质量。沿 $s$ 改变，常标量 Kerr–Newman 解保持不变，唯一的配对奇异值就是 $s$。考虑保持 $h,J,Q$ 与渐近标量值的定常轴对称扰动。

**条件定理。** 令 $s_1$ 是原约化边值问题出现非平凡线性核的最小正耦合，$s_+$ 是保持赤道反射对称的子空间中的相应最小值。两者均存在，且
$$
\boxed{3<s_1\le s_+<627/100.}
$$
这是对首个临界值的区间定位。上界有一个显式有理系数试探函数，下界对全部角向和径向模式同时成立。没有假设首个模简单，也没有证明 $s_1=s_+$。给定[前稿的指标零和解析逆输入](rotation-bridge.md)，在 $0\le s\le3$ 的每个背景点都允许局部独立改变电荷。上一次算例的显式收敛半径仅用于 $s=2$，不能直接挪到 $s=3$。

### 1.1 为什么这夹住了第一个临界值

以 $u$ 为标量，$v=(e,b)$ 为归一化垂直电磁振幅。沿用前稿的 Hilbert 空间 $E,F$ 和紧自伴算子 $\mathscr T$，
$$
H_s(u,v)=\|u\|_E^2+\|v+sG_1u\|_F^2-s^2\langle\mathscr T u,u\rangle_E .
$$
故 $H_s(u,sv_0)=\|u\|_E^2+s^2\mathcal B(u,v_0)$，其中
$\mathcal B=\|v_0\|_F^2+2\langle G_1u,v_0\rangle_F+\langle C_0u,u\rangle_E$。

若 $H_{6.27}$ 有负方向，$\mathscr T$ 的谱上端 $\mu_*$ 严格大于 $1/6.27^2$。紧自伴谱定理保证这是正特征值。故 $s_1=1/\sqrt{\mu_*}$，并且 $H_3$ 在非零方向上严格为正即可推出 $s_1>3$。此论证独立于前稿构造无穷多个临界值的步骤。赤道反射作用为 $u(y)\mapsto u(-y)$，$e(y)\mapsto-e(-y)$，$b(y)\mapsto b(-y)$。背景和二次型对该作用不变，限制到不动子空间仍可作同样消元，其核也属于全空间的核。

## 2. 下界的径向部分

### 2.1 线性化平方和

记 $R=r+k,\ y=\cos\theta,\ S=1-y^2,\ \Delta=(R-P)(R-k)$，以下积分用 $dR\,dy$。写 $X,Y,\omega,p$ 为[强耦合稿](rotation-strength.md) §2 的归一化电磁梯度、扭转梯度和轴向对数梯度。对每一加权方向 $\partial=\sqrt\Delta\,\partial_R$ 或 $\sqrt S\,\partial_y$，把相应分量写成同一字母。置 $w=(X,-Y)$，$J_0(e,b)=(-b,e)$。由[配对恒等式](rotation-bridge.md) §2.3，在 $s=3$ 时 $H_3$ 是以下各方向密度之和的积分。
$$
\begin{aligned}
 &(\partial u-3w\cdot v)^2+
 |\partial v+\tfrac{\omega}{2}J_0v+3uw|^2\\
 &\quad+|\tfrac p2 v+\tfrac{\omega}{2}J_0v+3uw|^2
 +(J_0w\cdot v)^2-8(w\cdot v)^2 .
\end{aligned}
$$
积分等价性先对开外部紧支撑场用分部积分验证。前两项是三分量场 $z=(u,v)$ 的导数加反对称矩阵作用后的模平方。最后两项在 §3 一并处理。

### 2.2 径向积分不等式

令 $t=P/R,\ \lambda=k/P$，$d_b=(1-t)(1-bt)$。有 $1/2<\lambda<0.503$。径向前两项的积分为 $P\int d_\lambda |z_t+\mathcal A z|^2dt\,dy$，$\mathcal A$ 反对称。可先把权换成较小的 $d_{0.503}$。取
$$
\begin{aligned}
F(t)&=(1-t)(1/t+0.2485-0.155t-0.052t^2-0.013t^3),\\
L(t)&=1.13\cdot0.362\,t^2 d_{1/2},\qquad H(t)=t^2(1.13+L(t)-0.14t^2).
\end{aligned}
$$
本文有限小数均为精确有理数。用 $d|V|^2\ge2F z\cdot V-F^2|z|^2/d$，反对称项消失。分部积分得到 $-F'-F^2/d_{0.503}$。它严格大于 $H(t)/t^2$。事实上将差乘 $10^8(1-0.503t)$，得到 $\sum_{i=0}^7 c_i t^i(1-t)^{7-i}$，按升幂标号系数为
$$
(1874775,\ 22345100,\ 51134525,\ 57943268,\ 53304220,\ 38618136,\ 14489534,\ 1913450).
$$
每个系数皆正。由于 $|dR|=P\,dt/t^2$，原体积元下得到的下界为 $H(t)|z|^2$，并可保留上述严格正的余量。无需假定实际解在视界处取零，§4 用完备化传递这个不等式。

## 3. 电磁场转向提供的角向估计

### 3.1 把两种电磁扰动分开

记 $x=1/R$，$j=a^2x^2$，$d=d_\lambda=1-2x+0.89x^2$，
$$
K=1+j,\qquad V=1+jy^2,\qquad D=K^2-jdS,\qquad
g_{\phi\phi}=SD/(x^2 V).
$$
本稿的 $K,V,D$ 均无量纲。由[背景公式](rotation-coupling.md) §5，
$\chi=q yK/V,\ \psi=qax S/V$。在电磁平面取单位向量
$$
n=(\cos\varphi,\sin\varphi),\qquad \varphi=2\arctan(a x y),\qquad
v=\alpha n+\beta J_0n .
$$
直接求导，角向的 $w$ 等于 $\sqrt A\,n$，径向的 $w$ 等于 $\sqrt B\,J_0 n$，其中
$$
A=\frac{q^2 x^2 K^2}{VD},\qquad B=\frac{q^2 x^2 jdS}{VD}.
$$
因此 §2.1 最后两项在两个方向上相加恰为 $(B-8A)\alpha^2+(A-8B)\beta^2$。这一分解保留了垂直分量的正项。

### 3.2 两个不能同时消失的导数

令 $P_y=\partial_y\log\sqrt{g_{\phi\phi}}$，$r_0=\varphi_y=2a x/V$，
$\Omega=r_0+\omega_{\rm ang}/(2\sqrt S)$，其中 $\omega_{\rm ang}$ 是扭转梯度的加权角向分量。将 §2.1 第二项投到 $J_0 n$。再对第二、第三项沿 $n$ 的投影用 $a_1^2+a_2^2\ge(a_1-a_2)^2/2$。由于两者中含标量和扭转的项相消，保留下界
$$
S(D_2^2+D_1^2/2),\qquad
D_2=\beta_y+\Omega\alpha,\qquad D_1=\alpha_y-P_y\alpha-r_0\beta .
$$
取 $\kappa=t^3/10$。从这个表达式减掉 $S[(D_2-\kappa\alpha)^2+(D_1-2\kappa\beta)^2/2]$，再积分去掉全导数 $2\kappa(S\alpha\beta)_y$，得到
$$
S(2\kappa\Omega-\kappa^2)\alpha^2
-S(2\kappa r_0+2\kappa^2)\beta^2+2\kappa m y\alpha\beta,\quad
m=3+Sj(1/V-d/D).
$$
交叉项的系数来自 $2y-SP_y=my$。此处 $\kappa$ 是比较函数，与表面引力无关。

## 4. 合并得到全空间排除区间

### 4.1 核对旋转和电荷常数

由 $1.3316<P<1.3317$ 可得
$$
0.36t^2\le j\le0.362t^2,\qquad
0.14t^2\le q^2x^2\le(1.13/8)t^2 .
$$
由 $0\le d\le d_{1/2}\le1$ 和 $D\ge K\ge V\ge1$，有
$$
0\le m\le3.362,\qquad 0.88t\le r_0\le1.21t,\qquad \Omega\ge r_0.
$$
最后一式使用 $\omega_{\rm ang}/\sqrt S=-(g_{\phi\phi}/S)\partial_R W$，$W=a(2R-q^2)/D_R^*$ 为四维拖曳角速度，$D_R^*=R^4D$。确有 $\partial_R W<0$，因为
$$
R\,\partial_R D_R^*-2D_R^*=2R^4-2a^2 S(R-q^2)-2a^4 y^2>0,\qquad 2R-q^2>R .
$$
由 $K^2/D=1+jdS/D$ 和 $1.13(1+l)/(1+0.36u)\le1.13(1+l)-0.298u$（$l\ge0,\ 0\le u\le1$），取 $l=0.362t^2d_{1/2},\ u=t^2y^2$，得到
$$
8A\le(1.13+L)t^2-0.298t^4 y^2,\qquad
A\ge0.10t^2,\qquad 0\le8B\le L t^2.
$$

### 4.2 合并与严格性

§3.2 两个对角系数分别不小于 $0.166St^4,-0.262t^2$。合并径向下界 $H(t)|z|^2$ 以及 §3.1 的两项，除去非负的标量项后，取 $a_1=t^2\alpha,\ b_1=t\beta$，剩余下界为
$$
(0.298y^2-0.14+0.166S)a_1^2+0.828 b_1^2+(m/5)y a_1 b_1\ge0 .
$$
例如第一系数等于 $0.026+0.132y^2\ge0.158y^2$，而 $3.362^2/100<0.158\cdot0.828$。整个证明只用了一次径向和一次角向分部积分。

§2.2 另有严格余量 $t^2[-F'-F^2/d_{0.503}-H/t^2]$ 乘 $|z|^2$。这是有界且在开外部严格正的权。因 $E,F$ 都连续嵌入 $L^2$，该积分下界从紧支撑场传到完备化。故 $H_3$ 对非零场严格正。对 $0<s<3$，可将 $H_s(u,sv_0)$ 看成 $s^2$ 的仿射函数，结合 $s=0$ 处的正性排除非零核。

## 5. 上界的显式变分试验

### 5.1 从无穷远到视界的矩形

继续用 $x=1/R$，积分区间为 $0\le x\le X=(100-10\sqrt{11})/89,\ -1\le y\le1$。记 $z_0=a x y$，$W=N/D$，$N=a x^3(2-q^2 x)$。取试探场
$$
(e,b)=s q(f,g)/\sqrt{g_{\phi\phi}},\qquad u=u(x,y).
$$
将 $D_+=\nabla+p/2$ 作用在电磁振幅上，恰好消去分母的导数。用[二次变分](rotation-strength.md) §4.1 分部积分前的形式，得到
$$
H_s=E_0+s^2q^2 B_0,\qquad
E_0=\int\left[d u_x^2+\frac S{x^2}u_y^2\right]dx\,dy .
$$
其中 $B_0$ 是下列四项之和对 $dx\,dy$ 的积分。
$$
\begin{aligned}
 &\frac VD\left[\frac{d\,x^2}S(f_x^2+g_x^2)+f_y^2+g_y^2\right],\\
 &-2g(W_x f_y-W_y f_x),\\
 &\frac{4u}{VD}\left\{K[(1-z_0^2)f_y+2z_0 g_y]
 +a d x^2[2z_0 f_x-(1-z_0^2)g_x]\right\},\\
 &\frac{2u^2}{VD}(K^2+jdS).
\end{aligned}
$$
第一行分子 $d\, x^2$ 表示函数 $d$ 乘 $x^2$。第二行来自扭转势，按[四维重建](rotation-spacetime.md) §5 有 $\omega\cdot\nabla f/g_{\phi\phi}=W_y f_R-W_R f_y$。因此换成 $x$ 后符号如上。第三行由 §3.1 的 $\chi,\psi$ 求导得到，磁部分带负号。

### 5.2 消去分母

取 $u=VDU,\ f=D^2 S F_0,\ g=D^2 S G_0$。$U,F_0,G_0$ 为下一节列出的多项式，各自都含 $x$。这样 $u_y$ 可除以 $x$，$f_x,g_x$ 可除以 $DS$，$f_y,g_y$ 可除以 $D$，$W$ 导数的分母由 $g$ 抵消。故整个积分是有理系数多项式的矩形积分。

这些场属于能量空间。轴上电磁振幅含 $\sqrt S$，视界处光滑有界，远端 $u=O(x)$，$(e,b)=O(x^2)$，可用前稿的截断逼近。$u,g$ 偶、$f$ 奇，所以试探方向保持赤道对称。选系数时用有限维 Rayleigh–Ritz 方法，最终证书只需核对一个固定试探函数。

## 6. 整数系数、复算与验证范围

令 $\xi=4x/3$。下表每行是按 $\xi$ 低次到高次排列的整数系数。对每组四行分别乘 $1,y^2,y^4,y^6$ 再相加，整体乘 $\xi/1000$。第二组还须乘 $y$。这样依次得到 $U,F_0,G_0$。

| 组 | $y$ 的行次 | 系数 |
|---|---:|---|
| $U$ | 0 | 1000, 2144, −18297, 18327, −11016, 6025, −1818 |
| | 2 | −224, −5565, 71277, −60009, 16827 |
| | 4 | 1517, −872, −17159, 2866 |
| | 6 | −1345, 4526 |
| $F_0/y$ | 0 | 116, 11208, 21200, −57463, 37726, −4805, −1975 |
| | 2 | 24, 3474, −21499, 18458, −5208 |
| | 4 | −335, 1464, 639, 159 |
| | 6 | 0, −328 |
| $G_0$ | 0 | 2833, 3967, 1665, −14191, 7322, 3121, −2175 |
| | 2 | 641, −5897, 16476, −8305, 309 |
| | 4 | −387, 2195, −6000, 1634 |
| | 6 | 0, 670 |

用 Python 3 和 SymPy 在仓库根目录运行 `python scripts/rotation_first.py` 即可复算。单项式 $x^i y^j$ 在 $j$ 为奇数时积分为零，否则为 $2X^{i+1}/((i+1)(j+1))$。[精确积分脚本](../scripts/rotation_first.py)按此计算，所有数都属于 $\mathbb Q(\sqrt{11})$，不需要数值求积。结果为
$$
E_0\simeq315.85507975,\quad B_0\simeq-32.17991394,\quad
-0.417<H_{6.27}<-0.416 .
$$
最后的严格不等式使用未舍入的两个积分值。结合 §1 和 §4 即得结论。

**核查范围。** [First](../LeanSmallProblems/BlackHoles/RotationFirst.lean) 从紧自伴算子的谱得到首临界值及其达到性。[RadialGap](../LeanSmallProblems/BlackHoles/RotationRadialGap.lean) 和 [AngularGap](../LeanSmallProblems/BlackHoles/RotationAngularGap.lean) 核对径向有理恒等式、角向平方与合并不等式。[Window](../LeanSmallProblems/BlackHoles/RotationWindow.lean) 核对分母消去代数、两个精确数的符号组合和带输入的首值夹界。Lean MCP 核查主定理，21 条定理的公理检查只含标准三公理，全仓构建通过。

脚本负责从多项式算出两个数，Lean 从写入源码的数值接续。具体几何变换、分部积分、能量空间、原边值问题与抽象谱的对应仍为纸笔论证，整体待独立复核。这里只讨论定常线性化的退化，未判定动力学稳定性、首模重数、分叉方向或首创性。
