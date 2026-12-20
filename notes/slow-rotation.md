# 从任意多电荷静态解出发的一阶慢旋转

沿用[上轮](many-charge-heat.md)的四维、渐近平坦、非极端、纯电背景。取无轴子理论，考察球对称背景的平稳轴对称、奇宇称 $\ell=1$ 扰动。比较量为 $\lambda=\partial_J\Omega_H|_{J=0}$，即视界角速度对总角动量的一阶响应。固定无穷远静止系和标量渐近值。

- 任意有限个独立电荷在这个扇区有唯一一阶解。下文给出端点幂级数和一次线性方程组的构造。Lean 证明约化后边值问题的唯一性。场方程约化、一般存在性和参数连续性是纸笔推导。
- 至少一个场电荷为零且其余非零电荷绝对值相等时，记非零场的权重和为 $P\in(0,1)$。实际 $\lambda$ 与上轮模型预测之差的符号恰为 $4P-1$ 的符号。等权时 $P=s/n$。若 $0<P\le1/4$ 且非零电荷大小不全相同，则差严格为负。
- 等权 $n\ge5$ 时即使限定所有电荷为正且两两不同，差值也覆盖零附近的开区间。Lean 的这一条以连续性和边界值为假设。
- 一阶角速度不符足以排除满足这些假设的统一热力学公式。吻合只通过一个必要条件。未求出一般有限自旋解，也未从一阶扰动计算熵或热容的二阶修正。另见末节任意正实权重的精确静态区间。

## 1. 理论和归一化

[Emparan，hep-th/9610170](https://arxiv.org/pdf/hep-th/9610170) 式 (1.3)–(1.4)、(2.10)–(2.11)、(2.16)–(2.17)、(6.3)–(6.6) 给出等权理论和静态解。记 $\langle x,y\rangle=\sum_i p_i x_i y_i$，权重严格为正且总和为一。略去作用量的公共因子，拉氏量取

$$
\mathcal L=\mathcal R-\tfrac12\sum_i p_i(\partial\sigma_i)^2
-\sum_i p_i e^{-\sigma_i}F_i^2,\qquad \sum_i p_i\sigma_i=0.
$$

$p_i=1/n$ 时展开原文的两两差平方和并用约束即可。正有理权重可把等权场分组，组内标量和规范场相同。置换对称保证组内方程相同，分组后的变分足以恢复各组方程。任意正实权重定义了上述加权理论。下列静态场在固定 $r>h$ 时连同所需导数连续依赖权重，标量方程可用沿约束超平面的投影写出，所以由有理权重稠密性仍成立。未假定任意权重均来自弦论紧化。

取 $h=r_0=2m>0$、$t=1/r$、$T_*=1/h$。$t$ 是逆半径，时间用 $\tau$。$q_i\ge0$ 为静态参数，带符号的电荷参数满足 $e_i^2=q_i(h+q_i)$。选定各规范场整体符号及电势零点，令

$$
D_i=1+q_i t,\quad C=\prod_i D_i^{4p_i},\quad H=\sqrt C,\quad
R^2=r^2 H,\quad U=(1-h/r)/H,\quad Z_i=e^{-\sigma_i}=D_i^2/H.
$$

以总角动量 $J$ 为小参数，保留到一次项，标量不变。度规和规范势为

$$
ds^2=-U d\tau^2+U^{-1}dr^2+R^2\big[d\theta^2+
\sin^2\theta(d\phi-J\omega(t)d\tau)^2\big]+O(J^2),
$$

$$
\mathcal A_i=\frac{e_i}{r+q_i}d\tau-J b_i(t)\sin^2\theta\,d\phi+O(J^2).
$$

这里 $\Omega_H=J\omega(T_*)+O(J^2)$。改用 $dv=d\tau+dr/U$ 和 $d\tilde\phi=d\phi+J\omega\,dr/U$，一阶度规在视界正则。电势中的纯径向项可作规范变换消去。无穷远取 $\omega(0)=0$、$b_i=O(t)$，不加外磁场。

## 2. 约化与边值问题

用下标 $r$ 表示对 r 求导。由于 $Z_i R^2=(r+q_i)^2$，Maxwell 方程中 $\sqrt{-g}Z_i F_i^{r\phi}$ 的一次项为 $J\sin\theta(e_i\omega-Z_iU b_{i,r})$，角向分量为 $-2J Z_i b_i\cos\theta/R^2$。混合曲率 $R^\tau{}_\phi$ 的一次项为 $-J\sin^2\theta\,(R^4\omega_r)_r/(2R^2)$。其源为 $-2J\sin^2\theta\langle e,b_r\rangle/R^2$。各场应力相加，标量没有这个混合分量。$F_i^2$、体积元和径向逆度规在一阶不变，标量与对角方程仍由背景满足。于是

$$
(Z_i U b_{i,r})_r-2 Z_i b_i/R^2=e_i\omega_r,\qquad
R^4\omega_r=4\langle e,b\rangle-6 .
$$

积分常数由 $g_{\tau\phi}\sim-2J\sin^2\theta/r$ 固定。单场形式可对照 [Qiu，2101.03034](https://arxiv.org/pdf/2101.03034) 式 (36)–(39)，该文用 $k/f^2$ 和 $QB$ 表示相应函数，另有共同的旋转参数。

以下撇号改为对 t 求导。记 $w=t^2/C$、$A_i=D_i^2/C$、$K_i=t^2(1-ht)A_i$、$v_i=K_i b_i'$，得到

$$
\omega'=w(6-4\langle e,b\rangle),\qquad
v_i'=2A_i b_i-e_i\omega',\qquad v_i(0)=v_i(T_*)=0 .
$$

等价地 $Lb=f$，其中

$$
(Lb)_i=-(K_i b_i')'+2A_i b_i+4w e_i\langle e,b\rangle,\qquad f_i=6w e_i .
$$

[RotationSystem.lean](../LeanSmallProblems/BlackHoles/RotationSystem.lean) 的 `Forced.unique` 允许任意指定源项和满足符号条件的系数。两解相减得齐次解 u，通量差为 v。此时

$$
\langle u,v\rangle'=\mathcal E(u)=
\sum_i p_i(v_i^2/K_i+2 A_i u_i^2)+4w\langle e,u\rangle^2\ge0.
$$

配对在两端为零，故处处为零，开区间中各项必为零。由连续性得到闭区间唯一性，再积分求 $\omega$。该论证只要求两端连续及开区间可微，无需假设视界解析性。

## 3. 任意独立电荷的一阶解构造（纸笔）

令 $Vb=2A b+4w e\langle e,b\rangle$，其中 A、K 视为对角矩阵。两端各构造 n 参数的解析解。

1. 无穷远。写 $K=t^2 B(t)$，$B(0)=I$，$V(0)=2I$，$f=O(t^2)$。把 $b=\sum_{m\ge0} b_m t^m$ 代入。常数项给 $b_0=0$，一次项自动成立，$b_1$ 自由。对 $m\ge2$，
   $$
   (2-m(m+1))b_m=f_m-\sum_{j=1}^m
      [V_j-(m+1)(m-j)B_j]b_{m-j}.
   $$
2. 视界。写 $\rho=T_*-t$，在此用 $\rho$ 展开各量，$K=\rho k(\rho)$，$k(0)=h T_*^2 A(T_*)>0$。$b_0$ 自由。对 $m\ge1$，取 $\rho^{m-1}$ 的系数，
   $$
   -m^2 k_0 b_m=f_{m-1}-\sum_{j=1}^m
      [V_{j-1}-m(m-j)k_j] b_{m-j}.
   $$
3. 收敛性。两处输入系数均解析，可取公共的 $R_0>0$ 使各阶范数被常数乘 $R_0^{-j}$ 控制。除以主矩阵后，导数产生的二次因子有统一界。故递推部分满足
   $$
   \|b_m\|\le cR_0^{-m}+c\sum_{j=1}^m R_0^{-j}\|b_{m-j}\|.
   $$
   取小的 $\delta>0$ 使 $c\sum_{j\ge1}(\delta/R_0)^j<1/2$，归纳得 $\delta^m\|b_m\|$ 有界。两端级数均有正收敛半径。
4. 匹配。在开区间按正则线性常微分方程延拓至 $t=T_*/2$，要求左右的 $(b,v)$ 相同。这是关于两端自由向量的 $2n$ 阶仿射线性系统。齐次核中每个向量给出全区间的齐次解，按第 2 节该解为零，故两自由向量都为零。方阵可逆，给出唯一匹配。最后
   $$
   \omega(t)=\int_0^t w(u)(6-4\langle e,b(u)\rangle)\,du .
   $$
5. 参数连续性。固定 $h,p_i$，可先把 $e_i$ 作为参数，取 $q_i=(\sqrt{h^2+4e_i^2}-h)/2$。在任意有限参数点附近，解析系数可在公共小圆盘上取界，因为各 $D_i$ 在端点严格正，$k_0$ 局部一致可逆。前述控制对有界自由向量局部一致，内部线性方程连续依赖参数，匹配矩阵逆连续。积分也连续。这包括部分 $e_i=0$。在正电荷分支改用 $q_i$ 作参数仍连续。

## 4. 用第一定律检验上轮的旋转公式

上轮的 $M$ 与 $J$ 无关（固定 m 和电荷），所以模型在固定 M、电荷时给出 $\Omega_{\rm th}=-(\theta/4)\partial_J x$，其中 $\theta=4\pi T_{\rm BH}$、$x=S/\pi$。取 $A=\prod_i(1+q_i/h)^{p_i}$ 和 $B=\prod_i(q_i/h)^{p_i}$，注意这里 A、B 是热力学标量。由[上轮公式](many-charge-heat.md)，

$$
\lambda_{\rm th}=\frac{2}{h^3 A^2(A^2-B^2)} .
$$

[SlowRotation.lean](../LeanSmallProblems/BlackHoles/SlowRotation.lean) 的 `thermal_slope` 从原模型的导数验证 $h=2$ 的式子，换尺度乘 $(2/h)^3$。只要至少一个电荷为零，$B=0$，故预测值简化为 $2T_*^3/C(T_*)$。所有电荷均非零时必须保留 B。

### 等大非零电荷

非零场有相同的 $q>0$、总权重 $0<P<1$，其余场的 $q_i=0$。令 $d=3h+(4P+2)q$，则

$$
b_i(t)=\frac{6 e_i t}{d(1+qt)},\qquad
K_i b_i'=\frac{6 e_i t^2(1-ht)}{d\,C(t)},\qquad C=(1+qt)^{4P}.
$$

这支一阶解有先例。按 Emparan 的单膨胀子约化，$\alpha^2=1/P-1$，径向坐标移到 $r+q$ 后 $r_-=q$、$r_+=h+q$。用 [Horne–Horowitz，hep-th/9203083 §4](https://arxiv.org/pdf/hep-th/9203083) 的角动量关系得到 $a_{\rm HH}=6J/d$。代码 `b_flux`、`maxwell`、`einstein` 直接检验约化方程，角速度以积分表示，避免特殊耦合下的可去奇点。相反号的电荷只需同时翻转该场的磁势。

对比 $\omega'$ 和 $(2t^3/C)'$ 并积分，得到

$$
\lambda-\lambda_{\rm th}
=\frac{8 P q^2(4P-1)}{d}
\int_0^{T_*}\frac{t^3\,dt}{(1+qt)C(t)}.
$$

积分严格正。`gap`、`criterion`、`count` 给出符号和取等条件。`compatibility` 直接接上既有 `charges` 构造和模型偏导。等权 $n\ge2$ 时，$n\ne4$ 可取单个非零场，$n=4$ 可取两个等大的非零场，均不相符。由连续性，严格偏差也延伸至附近各电荷均非零且互不相同的配置。

这一检验限定在上述无轴子理论。完整旋转 STU 存在非平凡轴子，参见 [Cvetič 等，1806.11134 §3.4](https://arxiv.org/pdf/1806.11134) 中成对等电荷及三等电荷例子。静态解一致不足以保证旋转扰动方程相同。此处不否定完整 STU 的公式，也不否定上轮在所定义热力学模型内证明的区间。

### 任意不等电荷的严格比较

以下求和仅在 $q_i>0$ 的场上进行，沿用原来的权重，**不重新归一化**。其和为 P。其余场的 $D_i=1$，磁势由齐次唯一性可取为零。令

$$
M(t)=\sum_i p_i\frac{q_i}{D_i},\qquad
\beta_i=\frac{2e_i t}{(h+q_i)D_i},\qquad \omega_0=2t^3/C.
$$

有 $\langle e,\beta\rangle=2tM$，$\omega_0'=w(6-4\langle e,\beta\rangle)$。试探函数的通量两端为零。其残差为

$$
R_i=(L\beta-f)_i=\frac{2e_i}{h+q_i} w(-q_i+4D_i M).
$$

令 $u=\beta-b$，$y=K\beta'$，$v=Kb'$，$\mathscr D=3(\omega-\omega_0)/2$。此时 $\mathscr D'=\langle u,f\rangle$。分部积分所需的恒等式可写为

$$
\left(\langle b,y\rangle-\langle\beta,v\rangle+
\langle u,y-v\rangle-\mathscr D\right)'=\mathcal E(u)-\langle\beta,R\rangle.
$$

[RotationSystem.lean](../LeanSmallProblems/BlackHoles/RotationSystem.lean) 的 `Forced.compare` 用这个导数的符号直接比较端点。设 $x_i=q_i/(h+q_i)$、$z_i=q_i/D_i$，则

$$
\langle\beta,R\rangle=4wt
\left[4\left(\sum_i p_i x_i\right)\left(\sum_i p_i z_i\right)
-\sum_i p_i x_i z_i\right].
$$

两个因子均随 $q_i$ 严格增加，故

$$
P\sum_i p_i x_i z_i-\left(\sum_i p_i x_i\right)\left(\sum_i p_i z_i\right)
=\tfrac12\sum_{i,j}p_i p_j(x_i-x_j)(z_i-z_j)\ge0.
$$

只要 $P<1/4$，或 $P=1/4$ 且至少两个非零电荷绝对值不同，残差配对在开区间就严格为负。于是 $\omega(T_*)<\omega_0(T_*)$。结合等大电荷解，$0<P\le1/4$ 范围内的唯一吻合条件是 $P=1/4$ 且所有非零电荷等大。

[SparseRotation.lean](../LeanSmallProblems/BlackHoles/SparseRotation.lean) 的 `trial_solution` 检验试探函数及残差，`sparse_bound` 和 `residual_neg` 证明严格性，`below` 从任一正则约化解和拖曳方程推出视界不等式。代码把 $1/C$ 定义为对数和的指数，采用的比较函数为 $\omega_0$。它与热力学模型的对应使用上一节的 $B=0$ 化简。

### 所有电荷都不同且非零

固定 $n\ge5$、等权、$h>0$、$q>0$。令 $G=\lambda-\lambda_{\rm th}$，选正电荷分支。由第 3 节及 $A>B$，G 在非负参数域连续。设 $Q_s$ 为后 s 项取 q、其余为零的参数向量。$G(Q_1)<0<G(Q_{n-1})$。按 $i=0,\ldots,n-1$ 编号，用路径

$$
Q_i(\xi)=(1-\xi)(Q_1)_i+\xi(Q_{n-1})_i+\xi(1-\xi)(i+1),\qquad 0\le\xi\le1 .
$$

内部每一点的各分量严格递增且为正，$e_i=\sqrt{q_i(h+q_i)}$ 也如此。介值定理保证两端之间的每个差值都能在内部实现。[SlowRotation.lean](../LeanSmallProblems/BlackHoles/SlowRotation.lean) 的 `interior_gap`、`crossing` 明列连续性及边界输入。取零差值只说明一阶一致，不能据此推断高阶也一致。

## 5. 独立结果，任意正实权重的静态区间

沿用[归一化温度 z 和响应 y 的定义](many-charge-heat.md)。固定权重向量，令 $a=\min_i p_i$ 和 $\nu=1/a$。在 $0<z\le1$，精确区间为

$$
L_\nu(z)\le y\le1,\qquad
L_\nu(z)=z\left(1+\frac{1-z^\nu}{2(\nu-1)-(\nu-2)z^\nu}\right).
$$

这里 $\nu$ 可以不是整数，单场 $\nu=1$ 时两端都是 1。例如权重 $(2/5,3/5)$ 时 $\nu=5/2$。这一结论使用静态方程，独立于旋转模型能否实现。

[WeightedStatic.lean](../LeanSmallProblems/BlackHoles/WeightedStatic.lean) 的 `cost_rpow`、`concentration` 和 `region`。对 $x\ge1$ 令 $f(x)=1-1/(2x-1)$，由实指数 Bernoulli 不等式得 $f(x^b)\le b f(x)$（$b\ge1$）。结合已有 $f(xy)\le f(x)+f(y)$，

$$
a f(A^{1/a})\le a\sum_i f(X_i^{p_i/a})\le \sum_i p_i f(X_i)=1-g .
$$

代入 $z=1/A$ 与 $y=(1+1/g)/(2A)$，代码使用下界 $(1+1/(1-a f(A^{1/a})))/(2A)$，化简即上式。固定 $A=1/z$，取最小权重下标 $i_0$，令 $1\le s\le A$，取 $X_{i_0}=s(A/s)^{1/a}$，其余 $X_i=s$。沿途 A 不变。两端分别实现下界、上界，连续性给出整个区间。

## 验证与查重范围

- Lean MCP 检查诊断和主要定理。全仓 `lake build` 通过，保留已有 Erdős #677 警告。四模块 SlowRotation、RotationSystem、SparseRotation、WeightedStatic 共 16+9+6+5 项公开定理逐条 `#print axioms`，仅有标准三公理。无新增公理、sorry 或 native_decide，未枚举。
- 以 Emparan、composite black holes、multi-charge、slow rotation、dilaton、gyromagnetic ratio、axion-free、Lean、GitHub 等检索。已有上述静态族、任意膨胀子耦合的一阶解和单场约化方法。暂未找到这里的多场比较、严格区间和对应 Lean 结果的完整先例，不主张优先权。待独立复核及人工核对，尤其是曲率约化与参数延拓。
- 继续研究有限自旋需要解决二阶偶宇称反馈及更高阶相容性。对完整 STU 或引入其他轴子耦合的理论，应从相应作用量重新推导扰动系统。
