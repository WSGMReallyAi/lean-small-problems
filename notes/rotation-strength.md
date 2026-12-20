# 有限旋转下的强耦合、零模式与局部分叉

[首个临界值的后续夹界](rotation-first.md) 对双电荷旋转背景给出全空间和赤道反射对称子空间的首值区间及精确积分脚本。

**动力学后续。** [横向稳定性稿](rotation-split.md) 用约束初值的正动能检验真实时间增长，允许非零磁单极。其时间演化判据和本稿的定常零模问题须分别理解。

## 1. 结论和适用范围

考虑四维定常轴对称、无轴子及标量势的系统，标量和规范场各有任意有限个。采用[约化方程](rotation-coupling.md) §3.1 及其边界条件。作用量密度略去体积元后为
$$
\mathcal R-\tfrac12|\partial\sigma|^2-\sum_i e^{-\alpha_i\cdot\sigma}F_i^2 .
$$
令 $Q=q n$，$q>0$，$|n|=1$。固定非极端视界轴段长 $h>0$、角动量 $J$，取常标量 Kerr–Newman 平衡背景。定义
$$
\sum_i n_i^2\alpha_i=0,\quad (TU)_i=n_i(\alpha_i\cdot U),\quad
s_{\max}=\|T\|,\quad c=(s_{\max}^2-1)_+ .
$$
第一式是对出发点的要求。设 $a=J/M$，$M^2=a^2+q^2+h^2/4$，$k=M-h/2$，$P=h+k$，故 $Pk=q^2+a^2$。以下是**条件证明稿，待独立复核**。依赖项与 Lean 范围见 §8。

**A．扩大可证收敛范围。** 在[原有解析性、指标零与线性化分解](rotation-bridge.md)的输入下，只要
$$
\boxed{\eta_0=\frac{4c q^2}{P(\sqrt h+\sqrt k)^2}<1,}
$$
平衡解附近就可独立调整全部电荷，得到局部唯一的解析解。扰动后可以失去平衡。沿用[逐阶乘积估计](rotation-energy.md)时，§3 还给出显式充分半径，覆盖[四维重建](rotation-spacetime.md)所需的正则性。因 $q^2<P^2$，所有非极端背景统一允许 $s_{\max}^2\le5/4$。任意给定有限强度，在固定 $h,J$ 后取足够小的正 $q$ 也满足条件。该不等式失效时不能据此判定奇异。

**B．固定带电背景，沿耦合矩阵射线。** 固定一个平衡矩阵 $\alpha^0$，将其换成 $t\alpha^0$，$t\ge0$。如果 $T_0=0$，线性化处处可逆。若 $T_0\ne0$，§4–6 的变分与谱论论证给出**无穷多个离散临界值，只能向无穷远聚集**。其外的每个有限强度仍有局部独立电荷解。临界处出现保持 $h,J,Q$ 的正则线性零模式。

**C．临界处的进一步推论。** §7 给出一个有限维变分论证。在所述函数空间及变分对应成立时，每个临界点附近都有非恒定标量解逼近平衡支，允许 $t$ 随解变化。没有断言固定在临界值上有第二个解，也没有要求不同解有相同 ADM 质量。

## 2. 用实际背景控制负项

### 2.1 线性化中的损失

取 $r\ge h$，$y=\cos\theta$，$S=1-y^2$，$\Delta=r(r-h)$，
$$
\nabla=(\sqrt\Delta\,\partial_r,\sqrt S\,\partial_y),\qquad
\mathcal L=\partial_r(\Delta\partial_r)+\partial_y(S\partial_y).
$$
下文积分均用 $dr\,dy$。背景记号为
$$
\begin{gathered}
p=\nabla u_0,\quad u_0=\log g_{\phi\phi},\quad
X=e^{-u_0/2}\nabla\chi,\quad Y=e^{-u_0/2}\nabla\psi,\\
Z=|X|^2+|Y|^2,\quad \omega=e^{-u_0}(\nabla Y_0-4\psi\nabla\chi).
\end{gathered}
$$
$Y_0$ 为扭转势，$\chi,\psi$ 为公共电磁势。按[线性化分解](rotation-bridge.md) §2，平行块始终有非负平方和。每个垂直配对块含电磁振幅 $e,b$ 和标量 $u$。奇异值 $s$ 对应的唯一可负项为 $(1-s^2)|Xe-Yb|^2$。由 Cauchy 不等式它不小于 $-cZ(e^2+b^2)$。

记全部归一化场为 $z$，$m=|z|^2$，原来的能量为 $\mathcal E$。加上 $Vm$，$V=cZ$，得到的 $\mathcal E_+$ 控制原来的各个正方项。任一方向把导数换成 $\partial z-\lambda z$ 后仍成立，附加项没有导数。由此可对带源 Jacobi 方程作正则化长度估计。

### 2.2 两道背景界

记 $R=r+k$，$\Sigma=R^2+a^2y^2$，$K=R^2+a^2$，$B_0=S\Delta a^2$。由 $\chi=q yK/\Sigma,\ \psi=qaRS/\Sigma,\ g_{\phi\phi}=S(K^2-B_0)/\Sigma$ 直接求导可得
$$
Z=\frac{q^2(K^2+B_0)}{\Sigma(K^2-B_0)}
\le\min\left\{\frac{q^2}{P R},\frac{5q^2}{3R^2}\right\}.
$$
事实上 $\Delta\le R(R-P)$，$4R^2a^2\le K^2$，所以 $4RB_0\le(R-P)K^2$。这同时给出 $P(K^2+B_0)\le R(K^2-B_0)$ 和 $4B_0\le K^2$。

令 $x=h/r$，则 $(h+kx)(1+x)-(\sqrt h+\sqrt k)^2 x=(\sqrt h-\sqrt k\,x)^2$。第一道界因此给出 $V\le\eta_0(1+x)/4$。第二道界给出
$$
V\le-\mathcal L\left[\frac{5cq^2}{3Pk}\log(1+kx/h)\right],\qquad
0\le \frac{5cq^2}{3Pk}\log(1+kx/h)\le D x,\quad D=\frac{5cq^2}{3Ph}.
$$

## 3. 先用平方根，再恢复原来的衰减

沿用 $F\preceq b$ 的记号，表示有 $0\le G\le bx$ 使 $-\mathcal L G\ge F$，正则性按[能量稿](rotation-energy.md) §2。设外力长度为 $F\preceq b$。由 §2.1 的移位平方和，记 $w_\epsilon=\sqrt{m+\epsilon^2}-\epsilon$，则
$$
\mathcal L w_\epsilon\ge -F-V\sqrt m,\qquad
\mathcal L(m/2)\ge\mathcal E_+-\sqrt m\,(F+V\sqrt m).
$$
第一式用到了 $m/\sqrt{m+\epsilon^2}\le\sqrt m$。因此可以将 $F+V\sqrt m$ 当作有效外力。

取 $\eta_0\le\eta<1$。若 $\sqrt m\le b_0\sqrt x$，则因
$$
-\mathcal L\sqrt x=\tfrac{1+x}4\sqrt x,
$$
比较 $w_\epsilon$ 与 $G+\eta b_0\sqrt x$ 再令 $\epsilon\downarrow0$，得到 $\sqrt m\le(b+\eta b_0)\sqrt x$。平方根只需在 $x=0$ 连续。初始常数存在，因为 $\sqrt m$ 在压紧区域有界，用 $V\preceq D$ 和有效外力比较一次即可。取所有可行常数的下确界得 $\sqrt m\le b\sqrt x/(1-\eta)$。再把这个一致界代回外力，得到
$$
F+V\sqrt m\preceq\gamma b,\qquad
\sqrt m\le\gamma b x,\qquad
\mathcal E_+\preceq(\gamma b)^2,\qquad
\gamma=1+D/(1-\eta).
$$
最后两步直接应用能量稿 §2.2。令 $b=0$ 即得零核。由指标零与解析逆定理得到结论 A 的局部分支。

### 3.1 显式半径和双电荷算例

可将 $D$ 向上放宽。取能量稿 §1 的 $A,C,d$，并令 $C_1=\max(1,s_{\max})C$。配对块的反对称矩阵与 $p$ 修正项范数上界均至多变大 $\max(1,s_{\max})$ 倍。因此用 $z_j=\gamma b_j$ 同时控制场和正能量，§4.1 的三组一阶量界仍为 $3C_1z_j,4C_1z_j,6C_1z_j$。§5 的非线性多项式不变，§6 中源界到场界多乘一次 $\gamma$。于是
$$
B=\gamma A^2 C_1^2,\qquad
\boxed{\rho=\frac{q}{1640 B(1+30B)d}} .
$$
对 $Q=q n+\lambda V_0$，$|V_0|=1$，取 $|\lambda|<\rho$。按能量稿的逐阶输入，得到绝对收敛，随后用四维稿 §2–8 恢复正则场和度规。那些步骤用到有限能量和场界，对耦合强度没有额外小量要求。

取 $M=1,\ a=4/5,\ q=1/2,\ n=(1,1)/\sqrt2,\ \alpha=(2,-2)^\top$。则 $s_{\max}=2,\ c=3,\ h=\sqrt{11}/5$。可取 $\eta=7/8,\ D=3/2,\ \gamma=13,\ A=3/2,\ C_1=4,\ d=1$，所以 $B=468$，$\rho=1/21553496640$。这是保守下界，不代表分支在该处终止。

## 4. 固定背景的临界耦合由一个算子决定

### 4.1 配对块的实二次型

本节只讨论一个垂直配对块，奇异值为 $s$。令 $v=(e,b)$，$D_+=\nabla+p/2$，
$$
D_0=|p|^2/4+|\omega|^2/2+Z,\qquad
L(v)=X\cdot D_+e-Y\cdot D_+b .
$$
对[配对方程](rotation-bridge.md) §2.3 做分部积分，得到线性化的二次型
$$
\begin{aligned}
A(v)&=\int\big[|\nabla v|^2+D_0|v|^2+
\omega\cdot(e\nabla b-b\nabla e)\big],\\
H_s(u,v)&=\int|\nabla u|^2 + A(v)+4s\int uL(v)+2s^2\int Z u^2 .
\end{aligned}
$$
可用 $\operatorname{div}X=p\cdot X/2+\omega\cdot Y,\ \operatorname{div}Y=p\cdot Y/2-\omega\cdot X$ 核对混合项。还可直接变分 $2\int G$，其中 $G$ 是靶度规的拉回迹。电磁归一化为 $\delta\chi=e^{u_0/2}e/2,\ \delta\psi=e^{u_0/2}b/2$，沿同一垂直电荷方向。扭转项二次变分为 $-2\int b\,\omega\cdot D_+ e$，用 $\operatorname{div}\omega=p\cdot\omega$ 恢复 $A$ 的反对称交叉项。

### 4.2 Hilbert 空间和消元

先取开外部光滑紧支撑函数。标量空间 $E$ 按 $\|u\|_E^2=\int|\nabla u|^2$ 完备化，电磁空间 $F$ 按 $\|v\|_F^2=A(v)$ 完备化。由 Young 不等式
$$
A(v)\ge\int\left[\tfrac14|\nabla v|^2+
(|p|^2/4+|\omega|^2/6+Z)|v|^2\right].
$$
对各分量将 $\int f^2=-2\int(r-h)f f_r$ 与 $(r-h)^2\le\Delta$ 合用，得 $\int f^2\le4\int|\nabla f|^2$。定义算子 $G_1:E\to F,\ C_0:E\to E$ 满足
$$
\langle G_1u,v\rangle_F=2\int uL(v),\qquad
\langle C_0u,w\rangle_E=2\int Zuw .
$$
两者均紧。实际上两者的像范数都受常数乘 $\|\sqrt Z u\|_2$ 控制。有限径向区域上，将 $r=h(1+\cosh\xi)/2$ 代入，标量能量与辅助 $\mathbb H^2\times S^2$ 上的径向能量只差常数，故由 Rellich 紧嵌入得到局部紧性。远处由 §2 的 $Z=O(r^{-2})$ 和上述 $L^2$ 界一致控制。

取紧自伴算子 $\mathscr T=G_1^*G_1-C_0$。通过配方得到
$$
H_s=\|v+sG_1u\|_F^2+\|u\|_E^2-s^2\langle\mathscr T u,u\rangle_E.
$$
故弱核恰由 $v=-sG_1u,\ u=s^2\mathscr T u$ 给出。正特征值 $\mu$ 对应 $s=1/\sqrt\mu$。这里只对极化后的双线性型求核，单个向量满足 $H_s=0$ 并不足够。

## 5. 为什么临界值确实存在，而且有无穷多个

### 5.1 在赤道附近构造试探函数

为了验证 $\mathscr T$ 有无穷多个正特征值，考虑
$$
\mathcal B(u,v)=A(v)+4\int u L(v)+2\int Z u^2
=\|v+G_1u\|_F^2-\langle\mathscr T u,u\rangle_E .
$$
这里特意没有包含标量梯度项。取 $b=0$，在开外部紧集内令 $u=-L(v)/Z$。因 $q>0$，$Z$ 在该处严格正。这使
$$
\mathcal B=\int\left[|\nabla e|^2+D_0 e^2-
\frac{2}{Z}(X\cdot D_+ e)^2\right].
$$
$X_y$ 表示 $X$ 的加权角向分量。赤道 $y=0$ 处由 §2.2 直接得到
$$
X_y^2/Z=K^2/(K^2+B_0),\qquad
1-2X_y^2/Z=-(K^2-B_0)/(K^2+B_0)<0 .
$$
因而 $(\partial_y e)^2$ 的系数 $S(1-2X_y^2/Z)$ 在任一固定紧径向区间 $I\Subset(h,\infty)$ 的赤道窄带内一致小于负常数。这一步同时适用于静态及非零旋转。

取非零光滑紧支撑函数 $\zeta\in C_c^\infty(I^\circ)$ 与奇函数 $\phi\in C_c^\infty(-1,1)$，$\phi\not\equiv0$，令
$$
e(r,y)=\zeta(r)\phi(y/\epsilon).
$$
主项积分至多为 $-c_I\|\zeta\|_2^2\|\phi'\|_2^2/\epsilon$。只含一个角导数的项为 $O(1)$，不含角导数的项为 $O(\epsilon)$，这是换元 $y=\epsilon z$ 的直接结果。故对足够小的正 $\epsilon$ 有 $\mathcal B<0$。此时 $u$ 偶、$e$ 奇，即使保留赤道反射对称也能作此试验。

### 5.2 从负试验到真核

给定任意正整数 $N$，取 $N$ 个互不相交的紧径向区间，分别作上述构造。由局部性，任意非零线性组合的 $\mathcal B$ 都严格为负。投到 $u$ 分量仍有 $N$ 维，因为若组合的 $u=0$，便有 $\mathcal B=A(v)\ge0$。所以对任一有限维子空间 $L\subset E$，只要 $N>\dim L$，即可选出 $u\perp L$ 而 $\langle\mathscr T u,u\rangle_E>0$。

若正特征值只有有限个，取 $L$ 为它们的全部特征空间之和。由紧自伴谱定理，$L$ 有限维且在正交补上二次型非正，矛盾。因此有无穷多个不同正特征值，它们只能趋向零。对应的临界强度没有有限聚点。

若 $\alpha=t\alpha^0$，记 $s_i^0>0$ 为 $T_0$ 的非零奇异值。各块使用同一背景，故候选集合精确写成
$$
\mathcal S=\bigcup_i\left\{\frac1{s_i^0\sqrt\mu}:\mu>0,\ \mu\in\sigma_{\rm p}(\mathscr T)\right\}.
$$
还须验证这些能量空间中的核与原边值问题等价。否则这个集合只说明了弱问题的退化。

## 6. 弱核与原边值问题之间的对应

### 6.1 轴、视界和交点

取 $\theta=\arccos y$，将 $u$ 作为零模式，$e,b$ 乘 $e^{\pm i\varphi}$ 提升到辅助 $\mathbb H^2\times S^2$，$\varphi$ 是辅助经度。因 $p=2(\tanh(\xi/2),\cot\theta)+\nabla x_0$，其中 $x_0=\log(g_{\phi\phi}/(Sr^2))$ 正则，§4 的能量还控制 $(e,b)/\sin\theta$ 的局部平方积分。因此提升的弱核在局部 $H^1$ 中。

在[配对方程](rotation-bridge.md) §2.3 中，$D_0-1/S$ 正则，$\omega_\theta=O(\sin\theta)$，$\omega_\xi=O(S)$。$X,Y$ 的双曲径向分量含 $\sin\theta\,\tanh(\xi/2)$，极角分量为零模式。电磁行从标量取得极角导数，标量行对电磁模式使用 $\partial_\theta+\cot\theta$，这正是[四维稿](rotation-spacetime.md) §2 的降阶算子。$\omega_\theta\partial_\theta$ 是光滑向量场，$\omega\cdot p$ 正则。故提升后是具有解析系数的线性椭圆系统，主部是乘积拉普拉斯。用正负模式组合处理实函数。对一般试验函数先取相应角向 Fourier 投影即可由原方程得到提升方程。

退化集合各为余维二。用四维稿 §3.2 的对数截断，交叉项由局部 $H^1$ 和截断梯度范数趋零而消失。于是线性椭圆正则性给出解析性。提出 $\sin\theta$ 后商在两极和两个交点都正则，$u$ 与两商在 $\xi,\theta$ 下具有所需的偶性。

### 6.2 无穷远

由全局 $L^2(dr\,dy)$ 和固定半径辅助球上的内估计，三振幅及其固定阶导数是 $O(r^{-1/2})$。这里利用了双曲角不变性，宽度固定的 $\xi$ 区间对应体积因子与 $r$ 同阶，球上的局部积分对双曲角只占 $O(1/r)$。极角模式除法由高一阶导数控制。

远端 $X,Y=O(r^{-1})$，$\omega=O(r^{-2})$，$D_0-1/S=O(r^{-1})$，各项按提升后的正则系数理解。故标量行 $\mathcal L u=O(r^{-3/2})$，以 $r^{-7/8}$ 为正负屏障得 $u=O(r^{-7/8})$。一阶模式方程 $(\mathcal L-1/S)(e,b)$ 先有同阶 $O(r^{-3/2})$ 的源。四维稿 §4.2 的屏障先给出 $O(r^{-3/2})$ 的电磁衰减，再代回时源为 $O(r^{-15/8})$，可得 $e,b=O(r^{-7/4})$。每步均用内估计恢复导数，再除模式因子。由于 $\delta c,\delta b_{\rm phys}$ 由电磁振幅乘 $\sqrt{g_{\phi\phi}}/(2S)$ 恢复，二者为 $O(r^{-3/4})$，足以进入原 $r^{-8/15}$ 加权空间。

反向上，原空间的正则核有有限能量。无穷远用径向截断，有限端用对数截断即可逼近。平行块由原平方和消失，未配对的标量或电磁块由 §4 正性消失。因此 $\mathcal S$ 正是原固定参数线性化的异常集合。这完成结论 B。

## 7. 从线性零模式到非线性解的条件推论

### 7.1 约化到有限维势函数

固定 $t_*\in\mathcal S$，保持 $h,J,Q$ 不变。令 $z$ 为原加权空间的场差，$\mathcal F(t,z)$ 为[具体约化残差](rotation-coupling.md) §3.2 的场分量，$\mathcal F(t,0)=0$。用[带电比较算子](rotation-bridge.md) §3.1 的指标零结论。设 $N=\ker D_z\mathcal F(t_*,0)$，则 $0<\dim N<\infty$。

用约化靶能量的两倍构造作用量 $\mathcal I(t,z)$。逐点减掉背景值和对 $z$ 的一次 Taylor 项后再积分。这样 $\mathcal I(t,0)=0,\ \mathcal I_z(t,0)=0$。对开外部紧支撑变分，减去的一次项积分为零。此消减也给出加权空间上的实解析泛函。具体地，引力项只余 $|\nabla\delta x|^2/2$，标量同理。电磁项和扭转项按约化稿 §3.1 的 $E_i,B_i,H,N$ 及其显式 $S$ 因子展开，除去的轴向零点不会产生负幂，远处有 $L^{-1}$ 或 $L^{-2}$。在小球上，消减后的密度由常数乘 $\|z\|^2 r^{-16/15}$ 控制。对复小球也有同一可积控制，故可逐项解析积分。

对紧支撑变分 $w$ 写成
$$
D_z\mathcal I(t,z)[w]=\int w^\top M(t,z)\,\mathcal F(t,z).
$$
取残差符号为左减右，记 $W=r^{-8/15}$，$w_i^\pm=L^{-1}e^{\pm\alpha_i\cdot\sigma},\ g=L^{-2}$。按 $x,\sigma,c,b,d$ 排列，$M$ 的对角元为
$$
-W\,(1,\mathbf1,4S w_i^+,4S w_i^-, S^2 g).
$$
唯一的非对角项是 $M_{c_i,d}=4W S\psi_i g$。它来自电势变分中的扭转通量项 $-4\psi_i e^{-2u_0-2\delta x}\Theta\cdot\nabla\delta\chi_i$，$\Theta=\nabla Y-4\sum_i\psi_i\nabla\chi_i$。故 $M$ 在开外部逐点可逆。原始变分和残差的配对连续延至加权变分。为检验下面所用的紧支撑右端，取截断 $w$ 逼近。远端截断在 $\xi$ 宽度一内作，误差由 $r^{-16/15}$ 控制。有限端在 $\xi,\theta$ 用对数截断，项中至多一次求导落在截断上，归一化变分有界，Cauchy 不等式和截断能量趋零即足够。

记 $M_*=M(t_*,0)$。每个 $n\in N$ 给出余核泛函 $\ell_n(f)=\int n^\top M_* f$。这是有界的，因为残差恢复衰减权后与 $n$ 各带一个 $r^{-8/15}$，配对所含的电磁和扭转权分别含 $S/L,S^2/L^2$ 或它们的有界三角组合。由二次变分对称性和上述截断，它消去 $D_z\mathcal F(t_*,0)$ 的值域。由内点可逆性，$n\mapsto\ell_n$ 单射。指标零说明它们给出全部余核。

选取与 $N$ 非退化配对的 $\dim N$ 个光滑紧支撑残差，张成值域的补空间 $B$，沿 $B$ 投影到值域。对投影方程用解析隐函数定理，在 $N$ 的固定闭补空间解出 $w(t,n)$。于是
$$
z=n+w(t,n),\quad w(t,0)=0,\quad D_nw(t_*,0)=0,\quad
\mathcal F(t,z)\in B .
$$
令 $f(t,n)=\mathcal I(t,n+w(t,n))$。其 $n$ 导数就是残差与 $I+D_nw$ 的配对。上述有限维配对矩阵在出发点可逆，附近仍可逆。故 $f_n=0$ 与完整残差为零等价。

## 8. 穿过临界值与复核范围

### 8.1 不需要假设核为一维

在 $N$ 上用各配对块标量分量的 $E$ 范数平方之和定义 $|n|^2$，由 §4 消元知其正定。固定核向量，对二次型求 $t$ 导数。每块 $s=t s_i^0$，由 $v=-sG_1u$ 和 $s^2\mathscr T u=u$ 得
$$
\partial_t f_{nn}(t_*,0)[n,n]=-2|n|^2/t_* .
$$
求导时 $D_n w$ 的导数与核配对为零。这个穿越方向在整个核上一致。

令 $\theta$ 在 $N$ 的单位球面上，$n=\varepsilon b\theta$。对小正数 $\varepsilon$，在 $t=t_*, b=1$ 附近解
$$
\frac{f_n(t,\varepsilon b\theta)[\theta]}{\varepsilon b}=0,\qquad
\frac{f_t(t,\varepsilon b\theta)}{\varepsilon^2}+\frac1{t_*}=0 .
$$
两商由 Taylor 展开延到 $\varepsilon=0$，分别以 $f_{nn}(t,0)[\theta,\theta]$ 和 $b^2\partial_t f_{nn}(t,0)[\theta,\theta]/2$ 为商的初值。两式在出发点为零。对 $(t,b)$ 的导数矩阵为下三角，对角均为 $-2/t_*$。由隐函数定理与球面紧性，得到对所有方向统一的光滑 $t,b$，且 $b>0$。

在球面上极大化 $f(t,\varepsilon b\theta)+\varepsilon^2 t/t_*$。链式法则中含 $dt,db$ 的项由两式消去，故 $f_n$ 在所有切向上为零，径向也已为零。于是得到非平凡解，$\varepsilon\downarrow0$ 时趋于背景，标量的一阶分量非零。即使核为一维也成立。这一论证给出任意小振幅的解，未证明极大化方向可连续选取。

原加权解可直接作[四维重建](rotation-spacetime.md)。具体地，正则原变量提升后已在局部 $H^1$ 中，远处 $x,\sigma=O(r^{-8/15})$，电磁和扭转模式分别为 $O(r^{-1-8/15}),O(r^{-2-8/15})$。故 $x,\sigma$ 行的源为 $O(r^{-2})$，用该稿 §7 的平直 Newton 势估计得到 $O(r^{-1})$，再用其 §4 的尾部估计及 §5–8 的积分与坐标变换。结论局限于渐近平坦外部及局部分叉 Killing 视界。

### 8.2 证明边界

- [Strength](../LeanSmallProblems/BlackHoles/RotationStrength.lean)、[Absorb](../LeanSmallProblems/BlackHoles/RotationAbsorb.lean)、[StrongExample](../LeanSmallProblems/BlackHoles/RotationStrongExample.lean) 核对移位平方、背景界、平方根比较、零核及给定递推输入后的算例。
- [Spectrum](../LeanSmallProblems/BlackHoles/RotationSpectrum.lean)、[Schur](../LeanSmallProblems/BlackHoles/RotationSchur.lean)、[Crossing](../LeanSmallProblems/BlackHoles/RotationCrossing.lean) 核对抽象谱定理应用、消元、试探代数、穿越符号和方向极值。Lean MCP 抽查，全仓构建通过，32 条定理仅标准三公理。
- 具体 PDE 与 Hilbert 空间的对应、局部试探函数积分、弱核正则性、指标零、逐阶源界、变分约化和四维解释仍是纸笔论证。特别应独立核对 §4、§6、§7。不能由定常零模式推出动力学不稳定或全局事件视界。
- 文献对照包括 [Yazadjiev 的单场唯一性](https://arxiv.org/abs/1009.2442)、[一般单场耦合的旋转研究](https://arxiv.org/abs/2506.15798)及[定常黑洞综述](https://arxiv.org/abs/1205.6112)。单场非零电荷、非零耦合本身不满足本文平衡条件。本稿没有确立首创性。
