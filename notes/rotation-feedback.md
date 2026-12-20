# 有限旋转下的质量比较与多电荷二阶响应

**后续研究。** [任意阶统一递推](rotation-forest.md) 将下文二阶分解推广到任意耦合展开阶数，给出比较不同电荷组合和压缩耦合行的条件。

## 1. 本文解决的三个问题

沿用[标量闭式稿](rotation-pole.md)的四维模型，取牛顿常数为一。积分测度省略，拉氏量为
$$
 16\pi\mathcal L=R-\tfrac12|\nabla\sigma|^2
                   -\sum_i e^{-\alpha_i\cdot\sigma}F_i^2 .
$$
标量空间为有限维欧氏空间，各电荷独立可带符号。无磁单极、轴子或标量势，$\sigma_\infty=0$。本文使用通常的四维质量 $M$，以 $A_{i,t}\sim Q_i/r$ 约定电势正号。

**一、有限耦合下如何比较质量？** 考虑固定视界面积、角动量及各电荷的光滑定常解分支。令 $G_{ij}=\alpha_i\cdot\alpha_j$。在 §2 的变分和几何前提下，若沿途 $\dot G$ 半正定，则 $M$ 不增。沿 $\alpha_i(\lambda)=\lambda\alpha_i$，$\lambda>0$，若 $B=\sum_iQ_i^2\alpha_i\ne0$，则 $M$ 严格下降。这里不能只比较矩阵各元素的绝对值。

**二、任意多电荷会增加多少个二阶问题？** 在零耦合附近，把任意有限个 Maxwell 场的二阶修正归到两组公共方程。一组是单场带电旋转背景的引力与 Maxwell 联立问题，另一组是固定背景的 Maxwell 问题。场数和矩阵只影响组合系数。见 §4。

**三、还没有完整场时能算什么？** 在固定面积、角动量和电荷的解析分支上，记 $e=\sum_i Q_i^2$。存在只依赖背景的正数 $E$，使
$$
 M(\lambda)=M(0)-\frac{\lambda^2}{16}|B|^2E+O(\lambda^4).
$$
$E$ 有精确积分表示和初等函数双边界，也决定任意两条活跃电荷的归一化视界电势差。§§5–8 给出公式和手算例。

**限制。** 本文没有构造任意强耦合下的全旋转解族，也未证明任意两组耦合都能由上述正则分支连接。二阶指耦合的阶数。电荷和自旋保持完整非极端值。

## 2. 为什么固定面积时能比较两种耦合

**前提。** 使用渐近平坦、圆性成立的定常轴对称解，物质场继承对称，视界为连通非退化 Killing 视界。假定光滑变化时，可用协变相空间的 Hamilton 边界公式，面元、势的规范和常数归一化如[前稿 §6](rotation-pole.md)。标量和变分有足够衰减，视界边界可取正则极限。固定无穷远标量。记 $\chi=\partial_t+\Omega_H\partial_\varphi$，在每个解处作变分时固定该背景生成元。$d\mu$ 是把 $\chi$ 收缩进时空体积形式后在定常切片上的正测度，即 $\sqrt{-g}\,d^3x$。

**变分符号。** 令 $\mathbf L$ 为拉氏量形式，$\phi$ 表示动力学场，$\alpha$ 是外参数。按 [Iyer–Wald 方法](https://arxiv.org/abs/gr-qc/9403028)，在解上
$$
 \delta\mathbf L=d\Theta+\partial_\alpha\mathbf L\cdot\delta\alpha .
$$
变分 Noether 流 $\Theta(\mathcal L_\chi\phi)-\chi\cdot\mathbf L$，利用定常性及 Cartan 公式，在沿解族变化时得到
$$
 d(\delta\mathbf Q_\chi-\chi\cdot\Theta)
 =-\chi\cdot(\partial_\alpha\mathbf L\cdot\delta\alpha).
$$
约束须沿解族连同外参数一起变分。左右边界采用惯常质量、角动量、视界面积和电荷项，记 $\Phi_i=A_i(\chi)|_H-A_i(\chi)|_\infty$。令 $S_i=e^{-\alpha_i\cdot\sigma}F_i^2$，于是
$$
 \dot M-\frac{\kappa}{8\pi}\dot{\mathcal A}-\Omega_H\dot J-\sum_i\Phi_i\dot Q_i
 =-\frac1{16\pi}\int\sum_i S_i\,(\dot\alpha_i\cdot\sigma)\,d\mu .
$$
对固定 $\mathcal A,J,Q$，左边只剩 $\dot M$。这不等于固定轴段长度的导数。

**弱式。** 对不变的实函数置 $(u,v)_D=\int\nabla u\cdot\nabla v\,d\mu$。梯度在二维正定轨道空间，故此式非负。函数在无穷远消失时常数核也被排除。标量方程给出
$$
 (\sigma_A,v)_D=\sum_i\alpha_{iA}\int S_i v\,d\mu .
$$
分部积分时视界法向沿 $\chi$，不变标量的法向通量消失。轴用光滑图。允许 $v$ 为标量分量或紧支撑的光滑不变函数。

## 3. 一个矩阵条件同时处理所有场

选含全部标量分量的有限维试验空间，按 $(\ ,\ )_D$ 取正交归一基 $v_k$。记
$$
 s_{ik}=\int S_i v_k\,d\mu,\qquad s_k=(s_{ik})_i .
$$
由弱式，$\sigma_A$ 的第 $k$ 个坐标为 $\sum_i\alpha_{iA}s_{ik}$。代入 §2 的质量导数并交换求和，得到精确公式
$$
 \boxed{\dot M=-\frac{1}{32\pi}\sum_k s_k^{\mathsf T}\dot G\,s_k .}
$$
无需解出每个源的独立 Poisson 方程，也不要求 $G$ 满秩。这个有限和对所选空间无依赖，因为左边固定。加入任意额外试验函数时，按新的正交基仍有同一公式。

**严格性。** 若 $\dot G\succeq0$，则 $\dot M\le0$。等号成立当且仅当 $\dot G\,S(x)=0$ 在整个外区成立，其中 $S=(S_i)_i$。充分性由积分立即得到。必要性由每个非负项为零，故 $\dot Gs_k=0$。扩大空间以包含任意光滑紧支撑不变函数，得到 $\dot G S$ 在分布意义下消失，光滑性给出逐点结论。

令 $w_i=Q_i^2$。因 $S_i=-2Q_i^2/r^4+o(r^{-4})$，只要 $w^{\mathsf T}\dot G w>0$，就必有 $\dot M<0$。沿整体缩放射线，$\dot G=2\lambda G(1)$，还可直接取 $v=\sigma_A$ 得
$$
 \boxed{\lambda\frac{dM}{d\lambda}
       =-\frac{1}{16\pi}\int|\nabla\sigma|^2\,d\mu .}
$$
当 $\lambda>0,\ B\ne0$，严格性对每个正则点都成立。若分支连到零且沿途保持这些条件，质量小于同面积、同角动量、同电荷的 Kerr–Newman 质量。若 $B=0$，已知常标量分支上取等号，其他分支仍须按实际场判断。

**多个矩阵同时变动。** 把两组耦合行补到正交直和中，取 $\alpha_i(t)=(\cos t\,\alpha_i^{(0)},\sin t\,\alpha_i^{(1)})$，$0\le t\le\pi/2$。此时 $\dot G=\sin(2t)(G_1-G_0)$。若 $G_1-G_0\succeq0$ 且存在连接两端的光滑解族，就能比较端点质量。矩阵插值本身不保证解族存在。

## 4. 二阶场方程如何只剩两组

以下 $\alpha_i$ 固定，实际耦合为 $\lambda\alpha_i$。取[前稿](rotation-pole.md)的非极端 Kerr–Newman 背景 $g_0$，单位电荷场 $F$，使 $F_i^{(0)}=Q_iF$。令 $e>0$，并记
$$
 c_i=\alpha_i\cdot B,\qquad b=|B|^2=\sum_iQ_i^2c_i,\qquad u=b/e.
$$
假设局部解析分支在 $\lambda\mapsto-\lambda$ 时仅标量反号。由 $\sigma=\lambda B\Psi+O(\lambda^3)$，有 $e^{-\lambda\alpha_i\cdot\sigma}=1-\lambda^2c_i\Psi+O(\lambda^4)$。取
$$
 \begin{aligned}
 g&=g_0+\lambda^2 u\,h+O(\lambda^4),\\
 F_i&=Q_iF+\lambda^2 Q_i[u\,U+(c_i-u)V]+O(\lambda^4).
 \end{aligned}
$$
$U,V$ 为闭二形式，$*$ 表示背景 Hodge 星，$\dot *_h$ 为度规沿 $h$ 的变分。写 $\mathcal T(g,F)_{\mu\nu}=F_{\mu\rho} F_\nu{}^\rho-\tfrac14g_{\mu\nu}F^2$。公共方程为
$$
 \begin{aligned}
 d(*U+\dot *_h F-\Psi *F)&=0,\\
 D{\rm Ric}[h]-2e\{D_g\mathcal T[h]+D_F\mathcal T[U]\}
 &= e\left(\tfrac12d\Psi\otimes d\Psi-2\Psi\mathcal T(g_0,F)\right),\\
 d(*V-\Psi *F)&=0 .
 \end{aligned}
$$
第一、二行联立，第三行可单独处理。两条 Maxwell 闭形式的电通量修正均取零。还须满足轴、视界、远端的正则条件和固定面积、角动量的归一化，并为度规选定规范。

**验证。** 逐场代入 Maxwell 方程时，两个源系数相加为 $c_i$。因 $\sum Q_i^2(c_i-u)=0$，$V$ 从二阶应力中完全消去。标量应力系数为 $b=eu$，剩下正好是第二行。此构造给出特解。若齐次核为零，则覆盖唯一响应。$e=0$ 或 $B=0$ 直接用常标量族。至此尚未给出 $h,U,V$ 的完整闭式。

## 5. 从一阶标量直接读质量与视界电势

写 $M=M(0)$，$J=Ma$，$d^2=M^2-a^2-e>0$，$P=M+d,\ k=M-d,\ W=P^2+a^2=\mathcal A/(4\pi)$。在零耦合处固定 $Q,J$，由 $M^2-J^2/M^2=d^2+e$ 得 $M'(d)>0$，且 $W=2M(M+d)-e$ 的导数严格正。因此若[前期约化解](rotation-bridge.md)能正则重建为解析时空分支，面积可局部代替轴段长度。无需假定二者在整个强耦合区一一对应。

令 $\Delta=(r-P)(r-k)$，$y=\cos\theta$，取[标量闭式稿 §2](rotation-pole.md)中的 $\Psi(r-M,y)$。定义
$$
 E(W,J,e)=\int_P^\infty\!\int_{-1}^1
 \left[\Delta\Psi_r^2+(1-y^2)\Psi_y^2\right]dy\,dr .
$$
这是正的，因为源不恒为零。§3 射线式右边的积分首项为 $2\pi\lambda^2 b E$，其中 $2\pi$ 来自方位角。故
$$
 \boxed{M_2=-bE/16},\qquad M(\lambda)=M+\lambda^2 M_2+O(\lambda^4).
$$
由固定耦合的第一定律，$\Phi_i=\partial_{Q_i}M$，保持面积和角动量。令 $E_e$ 为保持 $W,J$ 时的导数。以角标 $2$ 表示 $\lambda^2$ 的系数，利用 $\partial_{Q_i}b=4Q_i c_i$ 得
$$
 \Phi_{i,2}=-\frac{Q_i}{8}(2c_i E+bE_e),\qquad
 \boxed{\frac{\Phi_{i,2}}{Q_i}-\frac{\Phi_{j,2}}{Q_j}
       =-\frac E4(c_i-c_j)}\quad(Q_iQ_j\ne0).
$$
差值完全消掉背景变化的公共项。若 $c_i\ne c_j$，则两场不能一直共用同一归一化电势。这个判断适用于每个非极端自旋。

再由[非线性标量荷恒等式](rotation-pole.md) $\Sigma=-2\lambda\sum_i\alpha_iQ_i\Phi_i$，任取 $v\perp B$，得到无穷远标量荷的三阶系数
$$
 v\cdot\Sigma_3=\frac E2\sum_i Q_i^2(v\cdot\alpha_i)c_i .
$$
该方向可检测标量荷是否偏离首阶方向，仍只需同一个 $E$。

## 6. 将能量化成一个主项和一个有界余项

令 $f(r,u)=(r^2-u)/(r^2+u)^2$。前稿的源可写成 $2\partial_y[y f(r,a^2y^2)]$。对 $p(r)=\tfrac12\int_{-1}^1\Psi\,dy$，视界正则性和两轴边界给出
$$
 (\Delta p')'=2 f(r,a^2),\qquad
 \Delta p'=2\left(\frac P W-\frac r{r^2+a^2}\right).
$$
于是 $v=\Psi-p$ 与径向分量在能量内积下正交。设 $E_0$ 为 $p$ 的能量，则
$$
 E_0=\frac8{W^2}\int_P^\infty
 \frac{(r-P)(Pr-a^2)^2}{(r-k)(r^2+a^2)^2}\,dr,\qquad E=E_0+\|v\|_D^2 .
$$
这里 $\|v\|_D^2$ 只计 $r,y$ 两维，略去方位角。余项方程的源为 $\partial_y L$，其中
$$
 L=2y[f(r,a^2y^2)-f(r,a^2)],\qquad L(r,\pm1)=0 .
$$
分部积分及 Cauchy 不等式给
$$
 \|v\|_D^2=\int L v_y\,dr\,dy
 \ \le\ \left(\int \frac{L^2}{1-y^2}\,dr\,dy\right)^{1/2}\|v\|_D .
$$
因为 $|\partial_u f|=|u-3r^2|/(r^2+u)^3\le 3/r^4$ 对 $u\ge0$ 成立，
$$
 \frac{L^2}{1-y^2}\le\frac{36 a^4}{r^8} y^2(1-y^2).
$$
积分即得
$$
 \boxed{0<E_0\le E\le E_0+\frac{48a^4}{35P^7}.}
$$
此处没有对 $a$ 作小量假设。静态时等号精确，非零自旋时 $v$ 的源不恒为零，下界严格。$k\uparrow P$ 时积分中的 $(r-P)/(r-k)\le1$，所以若 $P$ 保持正且有限，能量可维持有界，即使前稿的视界标量响应出现对数增长。

## 7. 不做数值积分也能计算的界

写 $N=k^2+a^2$，$e=Pk-a^2$。当 $N>0$ 时令
$$
 \begin{aligned}
 A&=(k-P)e^2/N^2,\qquad C=P^2(k-P)-2Pa^2,\\
 D&=a^4+(k-P)(P^2k-2Pa^2),\\
 T&=\arctan(|a|/P)/|a|,\qquad U=(T-P/W)/(2a^2).
 \end{aligned}
$$
当 $a=0$ 时取 $T=1/P,\ U=1/(3P^3)$。部分分式分解给出
$$
 \boxed{\displaystyle E_0=\frac8{W^2}
 \left[A\log\frac{\sqrt W}{P-k}+(P^2-kA)T+
 \frac{C-AN}{2W}+(D-P^2a^2-kAN)U\right].}
$$
具体地，令 $R=r^2+a^2$，§6 积分中的有理函数恰为
$$
 A\left(\frac1{r-k}-\frac rR\right)+\frac{P^2-kA}{R}
 +\frac{(C-AN)r+D-P^2a^2-kAN}{R^2}.
$$
$T,U$ 分别是 $1/R,1/R^2$ 从 $P$ 到无穷远的积分。$N=0$ 时直接得 $E_0=4/P^3$。

**静态核对。** 对 $a=0,\ e>0$，
$$
 E=E_0=\frac8{P^2}\left[\frac1k+
                 \frac{k-P}{k^2}\log\frac{P}{P-k}\right].
$$
单场单位耦合方向有 $b=e^2$。用 [Gibbons–Maeda 静态族](https://doi.org/10.1016/0550-3213(88)90421-8)的四维表达式，记 $z=\lambda^2$，参数为 $r_+,r_-$，则
$$
 W=r_+^2(1-r_-/r_+)^{2z/(1+z)},\quad e=\frac{r_+r_-}{1+z},
 \quad 2M=r_++\frac{1-z}{1+z}r_- .
$$
固定 $W,e$，在 $z=0,\ (r_+,r_-)=(P,k)$ 求导，确实得到 $M_z=-e^2 E_0/16$。这一步同时核对质量的符号及系数。

## 8. 用另一条通量公式核对，并给出一个例子

**横向电势。** 对 §4 固定背景方程，令 $F=dA,\ V=dC$。取无穷远电势为零，记 $H^{\mu\nu}=V^{\mu\nu}-\Psi F^{\mu\nu}$。背景 Maxwell 方程与横向方程给出
$$
 \nabla_\mu(A_\nu H^{\mu\nu}-C_\nu F^{\mu\nu})
   =-\tfrac12\Psi F_{\mu\nu}F^{\mu\nu}.
$$
这里 $F$ 是单位电荷场，$H$ 的电通量为零。若 $V$ 在背景视界正则且 $C(\chi)$ 为常数，按[标量荷证明](rotation-pole.md)同样方法比较内外通量，得到
$$
 4\pi\Phi(V)=-\tfrac12\int\Psi F^2d\mu=-\pi E .
$$
最后一步用 $\Box\Psi=-F^2$ 及分部积分。因此 $\Phi(V)=-E/4$，与 §5 对两场作差所得一致。用的是定常齐次边界和 Maxwell 方程，没有用质量关于电荷的导数。

**例子。** 取 $M=4,\ a=3,\ Q=(1,-1,2)$，三行耦合方向为 $(1,2),(0,-1),(1,0)$。则
$$
 e=6,\quad d=1,\quad P=5,\quad W=34,\quad J=12,\quad
 B=(5,1),\quad b=26,\quad c=(7,-1,5).
$$
这是前稿的同一背景。此处改为沿固定 $W,J,Q$ 的分支改变耦合。用 §7 的表达式及 §6 余项，两个端点的近似值如下。

| 量 | 下界约值 | 上界约值 |
|:---|---:|---:|
| $E$ | $0.01521346$ | $0.01663536$ |
| $M_2$ | $-0.02703245$ | $-0.02472187$ |
| $\Phi_{1,2}/Q_1-\Phi_{2,2}/Q_2$ | $-0.03327071$ | $-0.03042692$ |

取 $v=(1,-5)$，则 $v\perp B$ 且 $v\cdot\Sigma_3=-24E$，显示响应方向在更高阶发生变化。表中为解析端点的四舍五入，未对有限 $\lambda$ 的高阶余项作数值认证。

## 9. 验证范围及下一步

**Lean 4 证明。** 四个模块共 22 项，全仓构建通过，逐项只用标准三公理。用 Lean MCP 做诊断与主定理抽核。

- [RotationGramMass](../LeanSmallProblems/BlackHoles/RotationGramMass.lean) 的 6 项定理验证 Gram 变分分解、质量导数非正、严格性判据、整体缩放及区间单调性。输入是有限维投影后的弱式和变分定律。若各点的试验空间维数不同，单调性只需标量分量数个坐标，缺少的坐标补零。
- [RotationFieldSplit](../LeanSmallProblems/BlackHoles/RotationFieldSplit.lean) 的 4 项定理核对权重之和、正交抵消和两套抽象线性方程合并。没有在 Lean 中求解这两套微分方程。
- [RotationMassBounds](../LeanSmallProblems/BlackHoles/RotationMassBounds.lean) 的 7 项定理直接求导验证角向与径向原函数、斜率估计、余项代价及 Hilbert 空间能量比较。
- [RotationChargeFeedback](../LeanSmallProblems/BlackHoles/RotationChargeFeedback.lean) 的 5 项定理从缩放恒等式及导数提取质量二阶系数，核对电势求导、作差、范围和横向标量荷代数。

**计算检查。** [SymPy 与 mpmath 脚本](../scripts/rotation_feedback.py)对部分分式、原函数、角积分及静态精确解等做六项符号检查，并直接计算 §8 的解析端点。没有参数扫描。近退化数据下浮点相减可能损失有效位数。

**仍需独立复核。** §2 外参数变分的几何边界项、实际时空分支、约化与重建、选定边界规范、能量积分以及 §8 通量均保留纸笔前提。文中固定面积的比较仅对有相应光滑解族的区间有效。未做完整首创性检索。

**离全时空闭式还差什么？** 现在可分别集中研究 §4 的单一横向 Maxwell 方程和引力联立方程。严格的电势差迫使很多矩阵出现横向响应，即使只想猜测一个精确族，也不能令所有场一直成比例。尚需显式处理两个共轭极点及对数乘积，或者找到能在非线性阶继续闭合的变换。
