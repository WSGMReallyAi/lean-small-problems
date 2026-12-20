# 有限旋转与电磁混合背景的横向稳定性

**后续研究。** [约束能量与非轴对称增长](rotation-domain.md) 给出前稿判据在速度交叉项下的失效机制，处理完整约束初值、非零方位模、极端边界和秩二限制。

## 1. 背景相同，稳定性是否相同

沿用[任意维静态稿](rotation-dimension.md)的模型，将单个电磁场的分量重标为原来的两倍，使 Lagrangian 中电磁项为 $-w F_{\mu\nu}F^{\mu\nu}/4$。度规号差为 $(-,+,\ldots,+)$，$D\ge4$。主要问题是能否把静态解的凸极小原理扩展到所有有限旋转、一般耦合和非纯电背景，同时推出稳定性。

**结论一。** 只要有一个符合 §2 条件的定常带场背景，可以精确保留它的度规、原标量、总应力和视界，在理论中增加一个可调的横向耦合。当原模型只允许实指数耦合，也能做这一操作。它改变了场数和理论参数。

**结论二。** 在 §5 的不变扰动类内，§§6–7 把所有紧支撑数据的正动能有界性化成一个切片二次型的非负性。若有负方向，就有光滑约束初值使正动能沿整个未来时间有指数增长下界。§8 给出不需要解全局谱方程的局部充分条件。它对任意有限旋转保留完整系数。

**结论三。** 每个带非零总电磁荷的非极端四维 Kerr–Newman 背景，包括同时有磁单极、电单极和有限自旋者，都能按上述方式嵌入有线性增长扰动的指数耦合理论。每个背景所需的强度可不同。原有的单场 Einstein–Maxwell 理论没有这个新增自由度。此结论排除了覆盖整个模型类的无条件线性有界定理。非线性引力稳定性另须证明。

**非线性问题。** §§10–14 允许有限幅度竞争，把场的整条变化路径和线性判据作比较，并给出固定几何上全物质扰动的条件能量估计。没有把约束流形的一阶切向量直接当成精确非线性引力初值。四维得到不依赖自旋的旋转项界和一个显式弱耦合正区间。§15 给出磁电荷共同指定的判据。§16 列出 Lean 验证边界。本文为待复核研究稿，不作首创性判断。

## 2. 几何、拓扑和时间演化的前提

令开外区有完整定常坐标 $t\in\mathbb R$，各切片为 Cauchy 面，有空间环面对称。在主轨道上要求正交可积、无底空间方向的 shift，写
$$
 g=-N^2dt^2+h_{ab}dx^a dx^b+
 H_{AB}(d\phi^A+\beta^A dt)(d\phi^B+\beta^B dt) .
$$
$N>0$，$h,H$ 正定，系数只依赖底空间 $x$。底维 $m=D-1-\dim\mathbb T\ge2$。使用相容的分块坐标和光滑轴条件。允许 $g_{tt}$ 变号。外区不设有限时间可达的类时边界。要求有限时间段内紧支撑初值的因果传播在空间方向仍落于紧集。普通非极端 Kerr–Newman 开外区用 Boyer–Lindquist 时间满足这些条件，靠近视界的径向速度为 $O(r-r_+)$，无穷远速度有界。

设一行 Maxwell 权 $w=w(\sigma)>0$ 光滑，背景场和所有其他场都继承对称。令 $n=N^{-1}(\partial_t-\beta^A\partial_{\phi^A})$，$E_i=F_{ni}$，$B_{ij}=F_{ij}$。取
$$
 E=E_a dx^a,\qquad B=B_{aA}dx^a\wedge d\phi^A .
$$
其他场可以不参与拆分。这里 $|B|^2=B_{ij}B^{ij}/2$，空间体积元记 $d\mu$，电位移向量 $D=wE^\sharp$，与维数由上下文区分。Maxwell 约束为 $\operatorname{div} D=0,\ dB=0$。

只对扰动要求存在全局势差，背景可有磁通并使用不同规范片。磁通视为经典实参数，不施加整数量子化。四维有磁单极时，势函数可分片，所有证明只用曲率及全局扰动。$D>4$ 的球形无穷端 $H^2(S^{D-2})=0$，普通二形式没有同样的球面磁单极自由度。旋转诱导的局部磁场、其他拓扑上的二周磁通和高阶形式所携带的磁荷要分别处理。

## 3. 精确保留背景的场拆分

引入一个动能为 $-|\partial u|^2/2$ 的实标量，替换一行物质项为
$$
 -\tfrac14 w(\sigma)
 \left[f(su)F_+^2+f(-su)F_-^2\right],\qquad f>0,\quad f(0)=1 .
$$
取光滑 $f$，$s>0$。令 $u=0,\ F_\pm=F/\sqrt2$。两个 Maxwell 方程是原方程的常数倍。原标量源和 Einstein 源相加不变，新标量源逐点抵消。这一嵌入不需要静态、纯电、低维或小旋转。若 $w=e^{-\alpha\cdot\sigma}, f(v)=e^{-v}$，则耦合行变成 $(\alpha,s),(\alpha,-s)$，其余行末尾补零。几何和全部旧场读数固定，原电荷与磁通在两行各占 $1/\sqrt2$，不能再额外自由指定它们的差。

**线性分离。** 理论有对称 $u\mapsto-u,\ F_+\leftrightarrow F_-$，背景是其不动点。取反对称扰动
$$
 \delta u=U,\qquad \delta F_\pm=\pm G/\sqrt2,\qquad
 \delta g=\delta\sigma=\delta F_{\rm other}=0.
$$
对称分量的一阶源全为零，特别是线性引力约束自动成立。写 $l=f'(0),\ j=f''(0)/2$，以 $v=sU$ 记标量振幅。两行的反对称 Maxwell 方程为
$$
 dG=0,\qquad d\{w*(G+l v F)\}=0 .
$$
标量与电磁扰动互相作用。横向二次作用量由原作用量取二次项给出，电磁部分为 $-w(G^2+2l v F\cdot G+jv^2F^2)/4$。最高阶是标准波动与 Maxwell 主部。对 $G=dA$ 取 Lorenz 规范，权导数只贡献低阶，组合成正常双曲系统。利用全局双曲时空上线性波动方程的 Cauchy 定理和 Maxwell 散度约束传播，光滑紧支撑约束初值给全时光滑解。可由沿时间积分改取时间规范。上述两种对称和支撑性质在演化下保持。

## 4. 为什么旋转没有破坏正动能

先用时间规范写精确的物质 Hamilton 量。一个电磁场权为 $W$ 时，相对于 $d\mu$ 的密度为
$$
 \frac N2(W^{-1}|D|^2+W|B|^2)+D^i\beta^A B_{Ai}.
$$
这里 $D$ 是独立正则动量。公式由 $F_{ti}=N E_i+\beta^A B_{Ai}$ 作 Legendre 变换得到。设反对称电位移扰动为 $d$，磁场扰动为 $b=d_{\rm ext} A$。为书写简短，将 $D^\flat/\sqrt w,\sqrt w B$ 分别记为 $\mathcal E,\mathcal B$，相应扰动为 $e=d^\flat/\sqrt w,\ c=\sqrt w b$。保持环面不变，记标量动量为 $\pi$。

以下采用二阶变分即二次系数的两倍，写成 $\mathcal H=K(p)+V_s(q)$。在正则对中交换底空间势和其动量，得到
$$
 q=(U,A_A,d^a),\qquad p=(\pi,d^A,-A_a).
$$
各项按分块取范数。记 $e_\parallel$ 为底空间分量，$c_\times$ 为底空间与环面混合分量。则
$$
\begin{aligned}
 K(p)&=\int N(\pi^2+|e_{\rm tor}|^2+|c_{\rm base}|^2)d\mu ,\\
 V_s(q)&=\int N\big[|\nabla U|^2+|e_\parallel|^2+|c_\times|^2\\
 &\quad +2l v(\mathcal B\cdot c_\times-\mathcal E\cdot e_\parallel)
 +v^2((l^2-j)|\mathcal E|^2+j|\mathcal B|^2)\big]d\mu\\
 &\quad+2\int d^a\beta^A b_{Aa}\,d\mu .
\end{aligned}\tag{1}
$$
电项用 $1/f(v)=1-lv+(l^2-j)v^2+O(v^3)$。环面不变给 $b_{AB}=0$，故整个旋转项都在 $q$ 这一侧。时间平移守恒的是 $\mathcal H$。Hamilton 方程取 $\mathcal H/2$ 为生成元。$K$ 只用规范不变量，除掉零范数方向后为正。这里没有把含时扰动当作定常约化解。

## 5. 约束初值与正动能空间

令 $K(p,r),V_s(q,z)$ 表示 (1) 的对称极化，$\langle q,p\rangle$ 是自然正则配对，对 $d^a$ 与 $-A_a$ 这一对使用新变量的正号。定义 $\mathscr P$ 为光滑紧支撑环面不变的 $p$ 对 $K$ 零空间取商再完备化。对 $q$ 取光滑紧支撑、势差全局、$\operatorname{div}d=0$，再要求
$$
 |\langle q,r\rangle|\le C_q\sqrt{K(r)}
 \quad\text{对所有光滑紧支撑 } r .\tag{2}
$$
最后这个条件明确了判据的拓扑范围。例如若 $d^a=\mu^{-1}\partial_b L^{ba}$，$d\mu=\mu\,dx\,d\phi$，$L^{ba}=-L^{ab}$ 是底空间小坐标块内的紧支撑密度，分部积分后只需控制 $r$ 中底空间一形式的外导数，故 (2) 成立。其余两项用紧集上的 Cauchy 不等式即可。对有轴的情形，要求环面反射下的分解保持光滑，使用光滑不变张量作分部积分，轴没有物理边界。§8 的初值直接支撑在主轨道区。

Hamilton 方程的弱形式为
$$
 \langle \dot q,r\rangle=K(p,r),\qquad
 \langle z,\dot p\rangle=-V_s(q,z).
$$
第二式只需对容许 $z$，从而无规范乘子贡献。第一式积分表明 (2) 在任意有限时间保持，$d^a$ 的散度由 Maxwell 方程保持。时间规范的势差在每个有限时间段仍空间紧支撑。假设 §2 的全局分块和正则条件，所有积分可在整个切片上做。

Riesz 表示给唯一 $w_0\in\mathscr P$，使得 $K(w_0,r)=\langle q(0),r\rangle$。置
$$
 w(t)=w_0+\int_0^t p(\tau)d\tau .
$$
则 $\langle q(t),r\rangle=K(w(t),r)$，特别地
$$
 K(w,\dot p)=-V_s(q,q),\qquad \dot w=p .\tag{3}
$$
这一步避免了预设底空间 Maxwell 算子有有界逆，也不需要对扰动做时间模态分离。

## 6. 从静态负方向推出真实时间增长

**正动能判据。** 对 §5 的横向初值类，以下两项等价。

- 所有光滑紧支撑容许初值的 $K(p(t))$ 在整个未来分别有界。
- 每个容许 $q$ 满足 $V_s(q)\ge0$。

若第二项失败，存在数据、$C,c>0$ 使 $K(p(t))\ge C e^{ct}$ 对所有 $t\ge1$ 成立。这里的动能由 (1) 定义，有界性没有包含所有场分量或其高阶导数。

**证明。** 非负时 $K\le\mathcal H(0)$。否则取 $p(0)=0$，$V_s(q(0))=-\delta<0$。线性演化和能量守恒给
$$
 K(w,\dot p)=K(p)+\delta .
$$
由此 $w_0\ne0$。令 $Y=K(w)$，由 (3)
$$
 Y'=2K(w,p),\qquad Y''=4K(p)+2\delta,\qquad
 (Y')^2\le4Y K(p).
$$
于是 $Y(0)>0$，$Y'(0)=0$，$Y$ 在正时间严格增长，且
$$
 YY''-(Y')^2\ge2\delta Y>0 .
$$
取任意 $T>0$，$r=Y'(T)/Y(T)>0$。对 $t\ge T$，$Y'/Y\ge r$，故
$$
 \boxed{4K(p(t))\ge r^2 Y(T)\exp(r(t-T)).}\tag{4}
$$
这也可由 $e^{-r(t-T)}Y(t)$ 单调直接得到。Lean 模块 [SplitGrowth](../LeanSmallProblems/BlackHoles/RotationSplitGrowth.lean) 从实内积空间的可微性、初值和上述配对等式证明 (4)。

**结论边界。** 两种理论即使有完全相同的定常解，也可在横向扰动上给出不同动力学。反对称 $G$ 对电磁规范不变，背景的反对称场和新增标量为零，所以共同微分同胚的一阶作用也不能产生这项增长。结论不要求存在可分离的单个指数特征模。线性动能增长本身并未证明非线性解从小扰动发展成奇点。

## 7. 任意背景与耦合强度共用一个阈值

将 $q$ 的第一分量换为 $v=sU$。写 $Z=(v,A_A,d^a)$，定义
$$
 A(v)=\int N|\nabla v|^2d\mu,\qquad
 V_s=A(v)/s^2+R_2(Z).
$$
$R_2$ 就是 (1) 去掉标量梯度项的剩余量，所有 $s>0$ 共用同一个可行集。对任意代价 $R$ 和相应可行集定义
$$
 L(R)=\max\left\{0,\sup_{A>0}\frac{-R}A\right\},
$$
若存在 $A=0,R<0$，约定 $L=+\infty$，空上确界取零。于是
$$
 \boxed{\quad\text{所有横向正动能有界}\quad
 \Longleftrightarrow\quad s^2 L(R_2)\le1.\quad}\tag{5}
$$
无需假设极值取到。$L=0$ 时所有有限强度通过，$L=\infty$ 时所有正强度失败。等号并不保证无零模。$s=0$ 应直接查 (1) 的纯 Maxwell 块。若 $u$ 有多个分量，按任意固定的耦合方向整体放大，令 $v=sU$ 为向量，用相同证明即可。

**一般动能矩阵。** 将 §3 两行换成有限维正定对称矩阵 $W(\sigma,v)$，要求场标签上有正交对合 $P$，$W(\sigma,-v)=P W(\sigma,v) P^{\mathsf T}$，背景场在正子空间，$W(\sigma,0)$ 在正子空间恢复原理论。取负子空间电磁扰动。对
$$
 D^{\mathsf T}W^{-1}D+B^{\mathsf T}WB
$$
取二次项即给对应版本 (1)。反射保证一阶矩阵只混合正负块，背景分量型别保证 $v$ 只与 $q$ 中的电磁量混合。$p$ 块保持正，故 §§5–7 仍适用。无此对合或其他线性分离机制时，不能略去度规和原标量的扰动。该判据没有假定任意耦合矩阵都具备对合。

## 8. 局部磁电数据足以强制不稳定

在主轨道底空间一点取单位协向量 $\xi$。用正交分解，记电场沿 $\xi$ 的有符号分量为 $e_0$，垂直部分长度为 $f_0$。磁场混合矩阵沿 $\xi$ 的行向量长度为 $b_0$，剩余行的总范数为 $c_0$。这里的场均取 §4 的加权量。定义
$$
 \boxed{\mathfrak d(\xi)=l^2(e_0^2-b_0^2)
                 +j(|\mathcal B|^2-|\mathcal E|^2).}\tag{6}
$$
若任一点任一方向使 $\mathfrak d<0$，就有 $L(R_2)>0$，所有充分大的有限 $s$ 都触发 (4)。

**约束构造。** 在小坐标块选线性相位 $\zeta$，使 $d\zeta$ 在该点为 $\xi$，附近用归一化方向分解。取非零光滑截断 $\chi$，$v_k=\chi\cos(k\zeta)$。希望 $e_\parallel=l v_k\mathcal E_\perp$，$c_\times=-l v_k\mathcal B_{\xi}$，后者指仅保留沿相位法向的行。为精确满足约束，令 $d^a=\mu^{-1}\partial_b[L^{ba}\sin(k\zeta)/k]$。目标电位移振幅记 $J$，它垂直于 $d\zeta$，故取
$$
 L^{ba}=\mu(\nu^b J^a-\nu^a J^b),\qquad
 \nu=(d\zeta)^\sharp/|d\zeta|^2 .
$$
取 $A_A=-l\chi\,\nu^a B_{aA}\sin(k\zeta)/k$。两目标均只差一致 $O(k^{-1})$。旋转项分部积分后只剩 $2\int A_A d^a\partial_a\beta^A d\mu=O(k^{-1})$。把两目标代入 (1) 配方，得
$$
 R_2\longrightarrow \tfrac12\int N\chi^2\mathfrak d\,d\mu<0 .
$$
这里用了非驻相振荡平均，选支撑时保持 (6) 严格为负。先固定充分大而有限的 $k$，再取 $s^2>A(v_k)/(-R_2)$。没有把频率极限和耦合极限交换。任意固定数目的不交小块可同时这样选，故强度增长时负子空间维数无统一有限上界。

## 9. 任意维的电场条件和四维的全部双荷自旋

对指数耦合 $l=-1,j=1/2$。若某点 $|\mathcal E|>|\mathcal B|$，取 $\xi\perp\mathcal E$，(6) 严格为负。故任意维中，凡满足 §2 且该行在无穷远具有非零电单极、磁项比电项低阶的背景都适用。即使只取[任意维稿](rotation-dimension.md)的静态带电解，也可保留任意原耦合行和原标量轮廓完成拆分。旋转例子还包括[显式族稿](rotation-unified.md)的带电 Kaluza–Klein 解，取其正规非极端外区和最大空间旋转环面。该族的磁势沿方位角，远端正交标架的磁场比电场多衰减一阶。

**四维更强。** 在二维正交底标架中，写 $\mathcal E=(x,y)$，$\mathcal B$ 唯一的混合列为 $(b,c)$。令
$$
 P=x^2-y^2-b^2+c^2,\qquad Q=2(xy-bc).
$$
两个坐标轴和两条单位对角线上的 $2\mathfrak d$ 分别是 $P,-P,Q,-Q$，而
$$
 P^2+Q^2=(x^2+y^2-b^2-c^2)^2+4(xc-yb)^2.
$$
因物理三维磁向量是混合列在底平面内旋转直角所得，右端正比于 Maxwell 两个 Lorentz 不变量平方和。**任一点只要两个电磁不变量不同时为零就足够**，无需纯电或电场占优。零型指两不变量同时为零。

标准 [Kerr–Newman](https://arxiv.org/abs/1410.6626) 取通常几何单位的参数 $M^2>a^2+q^2+p^2,\ q^2+p^2>0$。电场和磁场在远端分别以径向 $q/r^2,p/r^2$ 为首项，按 §1 的场强规范同时乘二。两不变量平方和的首系数正比于 $(q^2+p^2)^2$，连 $|q|=|p|$ 也覆盖。故每个允许的自旋和双荷组合，拆分后都有有限 $s_0$ 使 $s>s_0$ 时满足 (4)。这是双场耦合行 $+s,-s$ 的线性反例，不要求自旋接近极端。与[旧稿](rotation-strength.md)的定常零模相比，这里使用了真实时间演化。

## 10. 由有限幅度路径到精确能量判据

固定背景度规和旧标量，允许新增标量及**两份** Maxwell 场共同变化。取环面不变的光滑紧支撑正则数据差，磁势差全局，电位移差散度为零且取紧支撑反对称密度的散度，保持磁电通量。也可用所有使背景一次变分消失的零通量类。令 $\mathbf X$ 收集两份电位移和磁场，$\mathbf X_0$ 为背景，$z=\mathbf X-\mathbf X_0$。在 $w$ 归一后的正交变量中，令
$$
 C(v)=\operatorname{diag}(f(v)^{-1}, f(-v)^{-1}, f(v), f(-v)).
$$
积分内积用 $N d\mu$，$C(0)=I$。以 $\mathscr S(z)=2\sum_\pm\int d_\pm^i\beta^A b_{\pm,Ai}d\mu$ 记未吸收的 shift 项，$d_\pm,b_\pm$ 取各自正则变量差。记 $v=su$，暂置 $\pi=0$。精确的 Hamilton 量差的两倍为
$$
\begin{aligned}
 2\Delta H&= A(v)/s^2+R_{\rm fin}(v,z),\\
 R_{\rm fin}&=\langle z,C(v)z\rangle+\mathscr S(z)\\
 &+2\langle z,(C(v)-I)\mathbf X_0\rangle
 +\langle\mathbf X_0,(C(v)-I)\mathbf X_0\rangle .
\end{aligned}\tag{7}
$$
背景的电位移一次变分配对闭的时间电场，与紧支撑散度配对为零。磁势一次变分由定常 Maxwell 方程消去。$\pi\ne0$ 只增加 $\|\pi\|^2$。上述紧支撑条件保证即使背景总量不便定义也能取差。

每个状态由直线路径 $(\tau v,\tau z)$ 到达，精确代价也等于沿任意光滑路径积分 Hamilton 量的微分。所有端点竞争不降能当且仅当 $s^2L(R_{\rm fin})\le1$。任意 §8 的横向试探数据都能沿此路径缩小，除以 $\tau^2$ 取极限恢复其二次型。在两侧取相同的通量类时，$L(R_{\rm fin})\ge L(R_2)$。这里比较的是终态能量，不是时空演化的作用量或 [角向稿 §12](rotation-dimension.md) 带径向动能的路径代价。

## 11. 何时能得到非线性正控制

先取有限幅度反对称电磁变化和指数耦合。对一个归一化分量，令 $x$ 为未拆分的背景，$d$ 为两份反向差的归一化振幅。电项取 $b=\sinh v$，磁项取 $b=-\sinh v$，共同取 $c=\cosh v$。则相应的精确代价为
$$
 c d^2+2bxd+(c-1)x^2
 =c(d+bx/c)^2+(1/c-1)x^2 .
$$
这解释了为什么场动能矩阵处处正定也不能自动推出相对能量非负。逐点最优 $d$ 仍受微分约束，§8 用局部振荡实现其允许的投影部分。

**对全部有限幅度的一个充分条件。** 用 §10 的内积。假定有常数
$$
 \begin{aligned}
 C(v)&\succeq m I,\qquad \mathscr S(z)\ge-\kappa\|z\|^2,\qquad m>\kappa,\\
 \|(C(v)-I)\mathbf X_0\|^2&\le b A(v),\\
 \langle\mathbf X_0,(C(v)-I)\mathbf X_0\rangle&\ge-b_0 A(v).
 \end{aligned}
$$
令 $e=(m-\kappa)/2$，由 Cauchy 和配方得
$$
 R_{\rm fin}\ge e\|z\|^2-(b/e+b_0)A(v).
$$
因此若 $s^2(b/e+b_0)\le1/2$，则
$$
 2\Delta H\ge\|\pi\|^2+\tfrac12 A(u)+e\|z\|^2 .\tag{8}
$$
若另有相反方向的有限常数界，初始能量差也由同一范数控制。由守恒得到固定几何上的非线性能量稳定估计，适用于光滑解存在且保持容许条件的整个区间。它没有给出高阶 Sobolev 范数或全时延拓。

若 $C$ 和其头两阶导数一致有界，且 $\int N|\mathbf X_0|^2 v^2 d\mu\le C_H A(v)$，上面后两式由 Taylor 定理成立，最后一式还用到双份背景的一阶项抵消。指数耦合对无界 $v$ 缺少全局下界 $m>0$，需限制振幅或另找控制。

## 12. 任意多个旋转平面的矩阵恒等式

先考虑 §2 的几何，§10 的参考 Maxwell 范数取 $w=1$。记 $\rho=N\sqrt{\det H}$，$L=\rho^{-1}\operatorname{div}_h(\rho\nabla_h)$，$R$ 为时空 Ricci 的角方向协变块。环面连同时间的度规块记 $\mathcal G$，其行列式为 $-\rho^2$。块对角度规的 Christoffel 符号为 $\Gamma^a_{IJ}=-\partial^a\mathcal G_{IJ}/2,\ \Gamma^I_{aJ}=(\mathcal G^{-1}\partial_a\mathcal G)^I{}_J/2$。代入 Ricci 公式并取角块得
$$
 LH=\partial H H^{-1}\partial H
   -N^{-2}H\,\partial\beta\,(\partial\beta)^{\mathsf T}H-2R .\tag{9}
$$
底指标均用 $h$ 收缩。对紧支撑角势列 $A=Hf$ 展开 $|\partial A|^2_{H^{-1}}$，混合项用 $\rho$ 权分部积分。由 (9)
$$
 B_A:=\int \rho |\partial A|^2_{H^{-1}}
 =\int\rho\left[|\partial f|^2_H+2R(f,f)\right]
    +\underbrace{\int\rho N^{-2}|A^{\mathsf T}\partial\beta|^2}_{W_A}.
$$
均略底体积元和角周期。先在主轨道紧支撑上使用，跨轴需无边界项。由散度约束，旋转交叉项分部积分为 $2\int d^a A_A\partial_a\beta^A d\mu$，故其平方至多为 $4 E_d W_A$，$E_d=\int N|d|^2d\mu$。若对所有势有
$$
 \int \rho (|\partial f|^2_H+2R(f,f))\ge\delta W_A,\qquad \delta>0 ,
$$
则 $\kappa\le1/\sqrt{1+\delta}$。这是任意环面秩的一个共同充分条件。$R$ 在一般高维未必半正定。$w$ 变化时还要比较加权范数或重新配方，不能直接沿用该常数。

## 13. 四维得到与自旋无关的旋转界

在四维 Kerr–Newman 上 $H=g_{\phi\phi}=X$，底空间为单连通二维开条带。考虑一份环面不变的光滑紧支撑 Maxwell 扰动。由电位移的散度约束有底空间流函数 $P$，使 $\sqrt X\,d_{\rm base}^\flat=*_h d_{\rm ext}P$。令 $Q=A_\phi$。紧支撑及零通量使 $P$ 可在两条轴上同时取零，$Q$ 也为零。二者在轴距离 $\varrho$ 下均为 $O(\varrho^2)$，由光滑不变性及流函数公式可知。

略去相同角周期，设 $z=(P,Q)/\sqrt X$，$\omega$ 为底空间一形式 $(X/\rho)*_h d_{\rm ext}\beta$。电磁能的有关部分为
$$
 B=\int\rho X^{-1}(|\partial P|^2+|\partial Q|^2)
  =\int\rho\left[|\partial z|^2+
   \left(\tfrac14|\partial\log X|^2+\tfrac12|\omega|^2+R_{\phi\phi}/X\right)|z|^2\right].
$$
第二式用 (9) 的标量形式 $L\log X=-|\omega|^2-2R_{\phi\phi}/X$。分部积分的轴边界由 $z=O(\varrho)$ 消失。在 §2 的电磁型别下，四维 Einstein–Maxwell 方程给 $R_{\phi\phi}/X\ge0$，与磁电荷的比例无关。

旋转项在符号选择下为 $\pm2\int\beta\,dP\wedge dQ$。反对称分部积分后其绝对值为
$$
 \left|\int \rho\,\omega\cdot(z_1\partial z_2-z_2\partial z_1)\right|
 \le\sqrt{\int \rho|\partial z|^2\int \rho|\omega|^2|z|^2}
 \le B/\sqrt2 .
$$
所以对任意多份参考 Maxwell 场求和后，仍可取
$$
 \boxed{\ \kappa=1/\sqrt2\ } .
$$
这条界对全部非极端自旋成立，不要求时间平移在能层中类时。另两分量的 Maxwell 能量非负，不出现于旋转项。这里使用了与[定常强耦合稿 §2](rotation-strength.md)相同的轴向半径配方，这次用于一般含时初值的能量。

## 14. 同时控制有限幅度和全部非极端自旋

令 $\Sigma=r^2+a^2\cos^2\theta,\ \Delta=r^2-2Mr+a^2+q^2+p^2$。取几何电磁荷 $q,p$，场强按 §1 乘二。Kerr–Newman 外区 $N d\mu=\Sigma\sin\theta\,dr d\theta d\phi$。在主正交标架，时间和方位余标架分别为
$$
 \sqrt{\Delta/\Sigma}(dt-a\sin^2\theta\,d\phi),\qquad
 \frac{\sin\theta}{\sqrt\Sigma}((r^2+a^2)d\phi-a\,dt).
$$
微分单位电势再作电磁对偶，得该标架中两场平行，复振幅为 $2(q+ip)/(r\pm ia\cos\theta)^2$（允许取共轭及符号）。切片法向相对它的方位速度平方 $v_b^2=a^2\Delta\sin^2\theta/(r^2+a^2)^2\le1/4$，因为 $\Delta\le r^2$。垂直 boost 使场强平方和乘 $(1+v_b^2)/(1-v_b^2)\le5/3$。故
$$
 \Sigma|\mathbf X_0|^2\le\frac{20(q^2+p^2)}{3\Sigma}\le20/3 .
$$
对 $(r-r_+)v^2$ 分部积分并用 Cauchy 得 $\int v^2dr\le4\int\Delta v_r^2dr$。因此 §11 可取 $C_H=80/3$。

**统一的正区间。** 在双份模型取 $f(v)=\exp(-\epsilon\tanh v)$，$0<\epsilon<\log\sqrt2$。取
$$
 m=e^{-\epsilon},\qquad \eta=(m-1/\sqrt2)/2,\qquad
 b=(80/3)\epsilon^2 e^{2\epsilon},\qquad b_0=0 .
$$
这是因为 $\|C(v)-I\|\le \epsilon\exp(\epsilon)|v|$，双份背景的平均因子 $\cosh(\epsilon\tanh v)\ge1$，且其增量至多为 $\epsilon^2\exp(\epsilon)v^2/2$。上界也由 §13 和 Cauchy 得到。因此 $s^2 b\le \eta/2$ 即保证 (8)，对上述所有固定背景和任意有限幅度共用。这里 $\eta$ 是 §11 的正间隙。

同一 $f$ 有 $l=-\epsilon,\ j=\epsilon^2/2$，故固定任一带荷背景，充分大 $s$ 又触发 §9 的增长。有限幅度稳定估计限于固定几何的光滑演化存在期。对原指数模型，取二阶极限可直接以 $m=1,\ b=80/3,\ b_0=0$ 得到 $s^2\le3(1-1/\sqrt2)/320$ 的全时横向线性能量界。此为充分范围，未求最优。

## 15. 四维任意电磁荷如何共同指定

另回到[常标量嵌入](rotation-coupling.md)的原指数模型。四维旋转时可精确处理任意行数的电磁荷对。在 Kerr–Newman 度规上取单位电荷 Maxwell 轮廓 $F$ 和其 Hodge 对偶，令
$$
 F_i=q_i F+p_i *F,\qquad \sigma=0,\qquad
 M^2>a^2+\sum_i(q_i^2+p_i^2).
$$
此节用通常几何电荷，$F$ 含 §1 的归一化因子。对偶旋转保持 Maxwell 应力，故总应力只看总荷平方。令矩阵 $A$ 的列是耦合向量 $\alpha_i$，$x_i=q_i^2-p_i^2,\ y_i=2q_ip_i$。由于 $(*F)^2=-F^2$，
$$
 \sum_i\alpha_i F_i^2=(Ax)F^2+(Ay)(F\cdot *F) .
$$
当 $a\ne0$，这两种函数线性无关。直接微分单位电势 $r(dt-a\sin^2\theta\,d\phi)/\Sigma$（忽略常因子）给两不变量正比于 $(r+ia\cos\theta)^{-4}$ 的实虚部，虚部符号依定向。赤道虚部为零而实部非零，远端任一非赤道方向有非零虚部。故
$$
 \boxed{\text{此常标量嵌入成立}\iff Ax=Ay=0.}
$$
严格静态时只需 $Ax=0$。若 $A$ 列满秩，旋转时本构造仅有零荷。若两列相同，取第二对为第一对的直角旋转，两行可共同承载非零电磁荷。

**逆向实现。** 若只指定 $w_i=q_i^2+p_i^2\ge0$，则等价于找 $x,y\in\ker A$ 使 $x_i^2+y_i^2=w_i^2$。逐行对 $x_i+iy_i$ 取复平方根即得 $(q_i,p_i)$。也等价于找半正定矩阵 $G$，满足
$$
 \operatorname{rank}G\le2,\qquad G_{ii}=w_i^2,\qquad AG=0 .
$$
正向取 $G=xx^{\mathsf T}+yy^{\mathsf T}$，反向作秩分解，列空间包含于核。没有声称一般变标量解也须满足该条件。任意一个非零行还可按 §3 再拆分，故反例不限于原先只有一行的情况。

## 16. 验证边界及还缺的环节

| 模块 | 项数 | 机器核验内容 |
| --- | ---: | --- |
| [SplitGrowth](../LeanSmallProblems/BlackHoles/RotationSplitGrowth.lean) | 8 | 从 Hilbert 空间导数与能量配对恒等式推出指数增长下界 |
| [SplitEnergy](../LeanSmallProblems/BlackHoles/RotationSplitEnergy.lean) | 12 | 双份场代数、有限幅度配方、振荡投影代价、四维非零型方向及强耦合检验 |
| [SplitThreshold](../LeanSmallProblems/BlackHoles/RotationSplitThreshold.lean) | 7 | 任意测试集上的比值判据、单调性、从有限幅度到二次检验和条件能量界 |
| [SplitShift](../LeanSmallProblems/BlackHoles/RotationSplitShift.lean) | 8 | 旋转矩阵恒等式的积分代数、间隙推论、速度与四维统一常数 |
| [SplitBalance](../LeanSmallProblems/BlackHoles/RotationSplitBalance.lean) | 7 | 双荷源、两点独立性、逐行平方根、任意多行反求及 Gram 恒等式 |

**形式化范围。** 42 项定理均指上述数学步骤。Lean 没有形式化 Lorentz 几何、完整场方程、约束传播、Riesz 表示在该场空间的应用、振荡积分、Kerr–Newman 恢复、矩阵的谱分解或非线性 Cauchy 理论。§§2–9 依赖标准线性正常双曲系统的全局 Cauchy 定理，可参阅 Bär、Ginoux、Pfäffle 的 [Wave Equations on Lorentzian Manifolds and Quantization](https://arxiv.org/abs/0806.1036)。§9 的高维例子使用[显式族前稿](rotation-unified.md)所列背景。

**对完整目标的意义。** 现有证明推翻的是“任意允许耦合和背景都有线性动能界”这一全称命题。稳定性应当给出数据范围。一般有限旋转、指定矩阵的存在性没有由拆分解决。固定几何的有限幅度下界也没有消去非线性引力约束。若要证明完整引力系统的非线性不稳定，需要把负方向实现为精确约束初值曲线，并在足够长的时间控制非线性误差。要证明某一稳定区间的完整稳定性，还需处理对称引力块、非轴对称扰动、视界退化和远场衰减。

**优先复核。** 检查带磁通时势差的全局性、§5 的正则配对与规范商、§8 的约束振荡构造，以及 §§12–14 的旋转权界。§7 和 §10 的可行集需按所讨论的通量类选取，不能把受限扰动的稳定性外推到全部初值。
