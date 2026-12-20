# 有限旋转下从平衡电荷到独立电荷的局部延拓

[后续定量结果](rotation-radius.md)给出平衡直线上的精确收敛半径、独立改变一个电荷时的标量响应上界和一般方向的条件半径公式。

[强耦合后续证明稿](rotation-strength.md) 在平衡背景上给出更宽的充分条件，并讨论固定背景缩放耦合矩阵时的临界值和分叉。

## 1. 结果和限制

[此前的 Kerr 分支](rotation-kerr-branch.md)要求电荷小。[此前的多电荷静态分支](rotation-convergence.md)允许电荷大，要求旋转小，并限制耦合矩阵。这里选择第三组出发点，即大电荷和快速旋转可以同时出现的平衡 Kerr–Newman 解。下文证明，在明确条件下，可以把各电荷分别调开，并把三组分支接到同一张局部解图上。

**对象。** 采用[多场约化方程](rotation-coupling.md) §3.1。四维、无轴子、无势能、任意有限个实标量和电磁场，标量渐近值和磁单极为零，规范场作用量项为 $-\sum_i e^{-\alpha_i\cdot\sigma}F_i^2$，标量动能为 $-\tfrac12|\partial\sigma|^2$。固定非极端 Weyl 轴段长度 $h>0$。角动量 J、电荷向量 Q 和指数耦合矩阵 $\alpha$ 均可作为局部参数。保持 h 时质量可以改变。结论针对约化边值问题，四维重建仍须单独复核。

**定理 A（带电旋转出发点）。** 设 $Q=t n$，$|n|=1$，定义
$$
\mathbf B(Q)=\sum_i Q_i^2\alpha_i,\qquad
(TU)_i=n_i(\alpha_i\cdot U).
$$
若
$$
\boxed{\sum_i n_i^2\alpha_i=0,\qquad
\sum_i n_i^2(\alpha_i\cdot U)^2\le |U|^2\quad\text{对所有 }U,}
$$
则每个有限的 t 和 J 所确定的非极端平衡解附近，都有局部唯一的实解析解。**扰动后的电荷不要求平衡，也不要求保持原配比**。耦合矩阵元素也可作充分小的独立变化。沿参数方向有收敛的各阶递推。这里 $T$ 是从标量空间到电荷空间的线性映射，第二个条件即最大奇异值不超过一。

**定理 B（连接与共同范围）。** 对任何紧的、由参数唯一标记的正则出发点族，存在包含这族解的开集，以及一个正的共同参数扰动半径，使参数邻域内的解在该开集中唯一且实解析。对旧加权模型，可把有限范围的任意电荷静态解、Kerr 解、等绝对值电荷旋转解同时包括在内。另一个推论是，预先给定有限的电荷和角动量范围，在耦合矩阵充分接近零时，可覆盖这整个范围。半径和允许的耦合大小均未数值化。

**定理 C（较强耦合）。** 只保留平衡条件，固定 h、J、$\alpha$ 和 n。沿 $Q=t n$，任意有界 t 区间内至多有限个值的线性化不可逆。其余每一点都允许局部独立改变所有电荷。例外点本身仍有精确的平衡解。此结论不保证可以沿不平衡曲线穿过例外点。

**定理 D（不平衡量与标量场）。** 在任一紧的正则平衡族附近，有与扰动方向无关的 $c,C>0$ 使
$$
c|\mathbf B(Q)|\le \|\sigma/W\|_{m+2,\eta}\le C|\mathbf B(Q)|,\qquad W=r^{-8/15}.
$$
这是对整个场的范数估计，没有断言大电荷时标量场逐点同号。

**例子。** 单标量、两种耦合 $+1,-1$，取 $M=1,\ a=4/5,\ Q_1=Q_2=1/(2\sqrt2)$。此时 $J=4/5$，总电荷为 $1/2$，$M^2-a^2-|Q|^2=11/100$，$h=\sqrt{11}/5$。条件恰好取等。于是 $Q_1,Q_2$ 可以分别小幅变化。若只把 $Q_1$ 加上 $\epsilon$，标量场范数与 $|\epsilon/\sqrt2+\epsilon^2|$ 同阶。这里没有给出可用的最大 $\epsilon$。

## 2. 线性化的分解

设 $X=g_{\phi\phi}=SL,\ S=1-y^2,\ y=\cos\theta,\ \Delta=r(r-h)$，$u=\log X$，$Y_0$ 为背景扭转势。电磁势向量在背景为 $\chi_i=n_i\chi,\ \psi_i=n_i\psi$，标量为零。用
$$
\mathcal L=\partial_r(\Delta\partial_r)+\partial_y(S\partial_y),\qquad
\nabla=(\sqrt\Delta\,\partial_r,\sqrt S\,\partial_y).
$$
为与 [RotationSplit](../LeanSmallProblems/BlackHoles/RotationSplit.lean) 对应，下文在一个加权导数方向中把背景梯度的分量记为
$$
p=\partial u,\quad q=e^{-u}(\partial Y_0-4\psi\partial\chi),\quad
X_1=e^{-u/2}\partial\chi,\quad Y_1=e^{-u/2}\partial\psi .
$$
下标 1 在每个方向的代数计算中省略，所写 X、Y 仅表示这两个梯度分量。各方向贡献相加得到完整的二阶方程。令 $Z=X^2+Y^2,\ D=p^2/4+q^2/2+Z$。

### 2.1 为什么分成两组

取齐次线性化，参数行固定 $\delta J=\delta Q=\delta\alpha=0$。定义扰动
$$
v=\delta u,\quad w=e^{-u}(\delta Y-4\psi\,n\cdot\delta\chi),\quad
E=2e^{-u/2}\delta\chi,\quad B=2e^{-u/2}\delta\psi,\quad U=\delta\sigma .
$$
向量 B 在本节代表磁扰动，粗体 $\mathbf B$ 始终是不平衡向量。按 n 和 $n^\perp$ 分解 E、B。因为 $n^\top T=0$，引力及扭转行只看到平行分量，标量行的一阶电磁源只看到垂直分量。电磁行的标量耦合为 T，标量行的反向耦合为 $T^\top$，可用同一次实奇异值分解配对。零奇异值和两边维数不等留下的模式允许把缺失的分量补零。

为核对符号，令带箭头的 $\vec q$ 为两个 q 分量组成的向量。将上轮散度方程展开，有
$$
\begin{aligned}
\mathcal L\chi_i&=(\nabla u-\nabla(\alpha_i\cdot\sigma))\cdot\nabla\chi_i+
 e^{-\alpha_i\cdot\sigma}\vec q\cdot\nabla\psi_i,\\
\mathcal L\psi_i&=(\nabla u+\nabla(\alpha_i\cdot\sigma))\cdot\nabla\psi_i-
 e^{\alpha_i\cdot\sigma}\vec q\cdot\nabla\chi_i .
\end{aligned}
$$
背景上 $\mathcal L u$ 的单方向贡献是 $-2Z-q^2$，故对归一化电磁扰动产生共同的 D 项。扭转方程是 $\operatorname{div}\vec q=\nabla u\cdot\vec q$，散度与上述加权梯度配对。

### 2.2 平行分量的平方和

本节 $e=n\cdot E,\ b=n\cdot B$，点表示一个加权方向导数。该方向的变化量为
$$
\begin{aligned}
\delta q&=\dot w+pw-qv+2(eY-bX),\\
\delta X&=\dot e/2+pe/4-vX/2,\qquad
\delta Y_1=\dot b/2+pb/4-vY/2 .
\end{aligned}
$$
下列 $L_f$ 表示 $\mathcal L f$ 右侧的单方向贡献。线性化引力、扭转和电磁方程得到
$$
\begin{aligned}
L_v&=-4(X\delta X+Y\delta Y_1)-2q\delta q,\\
L_w&=(p^2+q^2+2Z)w+2q\dot v+(pY+2qX)e+(-pX+2qY)b-2Y\dot e+2X\dot b,\\
L_e&=De+q(\dot b+pb/2)+2X\dot v+2Y\delta q,\\
L_b&=Db-q(\dot e+pe/2)+2Y\dot v-2X\delta q .
\end{aligned}
$$
第二行用到归一化电、磁梯度的散度贡献 $pX/2+qY$ 和 $pY/2-qX$。对 $z=(v,w,e,b)$，$A=(p,q,2X,2Y)$，直接展开有
$$
\begin{aligned}
|\dot z|^2+z\cdot L_z={}&
(\dot v+qw+Xe+Yb)^2+(\dot w-qv+Ye-Xb)^2\\
&+(\dot e-Xv-Yw-qb/2)^2+(\dot b-Yv+Xw+qe/2)^2\\
&+\tfrac14\sum_{i<j}(A_i z_j-A_j z_i)^2
+\tfrac34(pw-qv+2Ye-2Xb)^2 .
\end{aligned}
$$
`aligned_squares` 和 `aligned_nonneg` 验证了恒等式及非负性。

### 2.3 垂直分量与标量

用 $e,b$ 表示某一垂直电磁方向分量，$u_1$ 表示配对的标量分量，s 为相应奇异值。记 $z=(e,b,u_1)$。将 §2.1 的电磁方程和标量方程线性化得到
$$
\begin{aligned}
L_e&=De+q(\dot b+pb/2)-2s(X\dot u_1+qYu_1),\\
L_b&=Db-q(\dot e+pe/2)+2s(Y\dot u_1-qXu_1),\\
L_{u_1}&=2s\left[sZu_1+X(\dot e+pe/2)-Y(\dot b+pb/2)\right].
\end{aligned}
$$
所以
$$
\begin{aligned}
|\dot z|^2+z\cdot L_z={}&
(\dot u_1-s(Xe-Yb))^2\\
&+(\dot e-qb/2+su_1X)^2+(\dot b+qe/2-su_1Y)^2\\
&+(pe/2-qb/2+su_1X)^2+(pb/2+qe/2-su_1Y)^2\\
&+(Ye+Xb)^2+(1-s^2)(Xe-Yb)^2 .
\end{aligned}
$$
$s=1$ 仍非负。取 $p=q=Y=0,\ X=e=1,\ b=u_1=\dot e=\dot b=0,\ \dot u_1=s$ 则只剩 $1-s^2$。因此这个**任意代数输入**非负的判据是精确的。但这些数未必来自真实黑洞上的全局扰动，不能把 $s>1$ 解释成物理失稳。对应 `transverse_squares` 和 `universal_iff`。

### 2.4 从非负性到零核

把平行和各配对模式的 $|z|^2$ 相加，记为 m。两方向相加给出 $\mathcal L m\ge0$。$v$ 与 U 在端点有界，$E,B$ 带 $\sqrt S$，w 带 S，因为 $\delta Y=S^2\delta d$，$\delta\chi_i=S\delta c_i$ 且 $\psi_i=S b_i$。平方后 m 在轴和视界正则，无穷远趋零。于是 $S m_y$ 在两极为零，$\Delta m_r$ 在视界为零。设 $\bar m(r)=\int_{-1}^1m(r,y)\,dy$，则
$$
(\Delta\bar m')'=\int_{-1}^1\mathcal L m\,dy\ge0 .
$$
在开区间做分部积分再取端点极限，平方和等于连续的 $\mathcal Lm/2$，端点赋值不影响积分。故 $\bar m$ 非减、非负且趋零，只能恒零。所有场在开区域消失，连续性再补齐边界。`zero_kernel` 使用了上轮的径向单调性定理。

## 3. 有界逆与统一的参数邻域

### 3.1 带电时必须保留的三角项

沿用[收敛证明](rotation-convergence.md)的加权偶函数空间，固定有限 $m\ge10,\ 0<\eta<1$，$W=r^{-8/15}$，取 $r=h(1+\cosh \xi)/2$。F 为 [RotationCoupling.eqs](../LeanSmallProblems/BlackHoles/RotationCoupling.lean) 的具体实现，参数块输出 $(J,Q)$，各场用 $(x,\sigma,c,b,d)/W$。$L=r^2e^x$，$X=SL$。选比较算子保留[中性点的对角块](rotation-kerr-branch.md) §2.1，另把如下项完整保留。表内写除权前的物理变量，系数均在出发点取值。
$$
\begin{array}{c|l}
\text{行}&\text{非对角项}\\ \hline
c_i & E_i\partial_y(-\delta x+\alpha_i\cdot\delta\sigma)\\
b_i & B_i\partial_y(-\delta x-\alpha_i\cdot\delta\sigma)\\
d & -2N\partial_y\delta x-4\sum_i[E_i\partial_y\delta b_i+b_i(\mathcal L_4-2)\delta c_i]
\end{array}
$$
这里恢复[上轮方程的记号](rotation-coupling.md)，$E_i=\partial_y\chi_i,\ B_i=\partial_y\psi_i$，$\mathcal L_4=\mathcal L-2y\partial_y$。尤其最后一行含二阶导数，不能直接当作紧项。

端点除法保证 $\partial_y$ 在所需两层空间之间有界。各对角块有界可逆，依次解 $(x,\sigma)$、$(c,b)$ 和 d 即得比较同构。剩余的参数列为有限秩。其余项只含零阶、$\partial_\xi$ 或 $S\partial_y$，各系数及所需导数在尾部衰减。具体而言，电磁能与扭转能乘 $L^{-1}, L^{-2}$，电磁两行的额外交叉系数乘 $L^{-1}$ 或衰减场导数。扭转行的剩余项均含至少一个衰减场或其导数。由截断和紧嵌入，差为紧算子。整个导数为指标零的 Fredholm 算子。结合 §2.4 得有界逆。[RotationBridge.charged](../LeanSmallProblems/BlackHoles/RotationBridge.lean) 在这些输入下证明正则性和逐方向的收敛结论。

### 3.2 旧加权模型恰好达到等号

对正权重 $p_i$，$\sum_i p_i=1$，标量空间取 $\sum_i p_i U_i=0$，范数平方为 $\sum_i p_i U_i^2$。耦合向量代表该空间的取值泛函。令 $n_i=\pm\sqrt{p_i}$，则
$$
\sum_i n_i^2\alpha_i=0,\qquad |TU|^2=\sum_i p_i U_i^2=|U|^2 .
$$
见 `weighted_balance` 和 `weighted_isometry`。变回旧电荷 $Q_i=\sqrt{p_i}e_i$，恰是所有 $|e_i|$ 相同的方向。单个耦合向量不必短，例如等权 n 个场时其长度为 $\sqrt{n-1}$。起作用的是按电荷加权后的整个算子。

旧静态解族也可放入同一残差坐标。令 $A_i=(r+q_i)^2$，$e_i^2=q_i(h+q_i)$，取非负根。上轮变量与本文变量满足
$$
v_i=x+\log(r^2/A_i)-\sigma_i,\qquad
\delta x=\sum_i p_i\delta v_i\quad(\delta Q=0).
$$
电磁势按 $\sqrt{p_i}$ 缩放，扭转势不变。取标量方程的加权坐标差，引力行减去第 i 个标量行正好得到旧 $v_i$ 方程，静态项由 $\mathcal L\log(S A_i)=-2e_i^2/A_i$ 抵消。此固定电荷换元及行变换有界可逆。参数变化时新添的电荷列是有限维的，首块仍为恒等。因此[旧静态零核及有界逆证明](rotation-convergence.md)适用。静态与平衡旋转族在 $J=0$、$|e_i|$ 相等处一致，此时 $L=(r+q_i)^2$，标量为零。

### 3.3 把局部解选成同一支

设 K 是上述正则出发点的一组紧集，按 $(J,Q)$ 唯一标记。因此 F 在 K 上单射，像为 $((J,Q),0)$。F 在每个出发点附近是解析同构。先用紧性把 K 包在一个 F 单射的开集 U 中。否则可取两列距 K 趋零且像相同、点不同的剖面，紧性给出两个极限点，由 K 上单射它们相同，与该点附近单射矛盾。然后把 U 内的局部逆拼起来，得到包含 $F(K)$ 的开邻域上的解析逆。$F(K)$ 紧，所以有共同的正邻域半径。这个顺序很重要，仅知道每一点有局部逆，并不能直接指定任意两个原先选取的大邻域都相容。见 `glue`。

例如对旧加权模型，固定 $q_*,J_*<\infty$，同时取
$$
\{(0,Q):|Q|\le q_*\}\ \cup\
\{(J,tn):|J|\le J_*,\ |t|\le q_*,\ n_i^2=p_i\}.
$$
第二部分在 $t=0$ 包括 Kerr 族，各部分相交处剖面相同。显式剖面在加权空间连续，故像紧。于是任意电荷静态路线、快速旋转小电荷路线和有限旋转平衡路线在共同邻域内相容。给定 $h,J,Q$ 的标准 Kerr–Newman 试探参数由
$$
M^2=\tfrac12(C+\sqrt{C^2+4J^2}),\quad C=h^2/4+|Q|^2,\quad a=J/M
$$
确定，始终有 $M^2-a^2-|Q|^2=h^2/4>0$。这里的 M 在不平衡时只是试探场参数。

加入耦合矩阵时用扩展映射 $(\alpha,z)\mapsto(\alpha,F_\alpha(z))$。其导数为分块下三角算子。固定耦合时导数可逆，即可逐块求逆。

[RotationParameters](../LeanSmallProblems/BlackHoles/RotationParameters.lean) 还验证了实际残差表达式对整个耦合矩阵联合解析。特别地，$\alpha=0$ 时一切 Q 都平衡，T 恒零。任意预先选定的 $|Q|\le q_*, |J|\le J_*$ 对应一个紧的正则出发点族，因而存在统一的 $\epsilon>0$，使 $\|\alpha\|<\epsilon$ 时整块范围都有解。这里固定场数与 h。扩大范围或减小 h 后 $\epsilon$ 可能缩小。

## 4. 耦合超过判据时的例外集合

固定一个平衡方向 n，取 $k(t)$ 为同一 h、J 下的显式解，$Q=tn$。$t\mapsto k(t)$ 在整条实轴局部实解析。在任意有限 t 的邻域内，把 $1/r$ 放在 $[0,1/h]$，上轮 §5 的有理表达式去掉衰减因子后具有一致正的分母下界，对数只作用到正函数。可缩小参数邻域使相应幂级数在固定阶函数空间收敛。故 $A(t)=DF(k(t))$ 是实解析算子族。由 §3.1 它处处为指标零的 Fredholm 算子。$A(0)$ 在真空 Kerr 点可逆，见[前文](rotation-kerr-branch.md)。

在任一点 $t_0$，设核和余核维数均为 d。用有界投影选择核的坐标 V，并取 U 把 $\mathbb R^d$ 同构地映至值域的一个补空间。令
$$
\mathcal A(t)=
\begin{pmatrix} A(t)&U\\ V&0\end{pmatrix}.
$$
在 $t_0$ 先用第一行的余核部分确定附加变量，再在核的补空间解值域分量，最后用 V 确定核分量。这给出有界逆。由 Neumann 级数，附近仍可逆且逆解析。取逆矩阵右下块 $D(t)$。由 $\mathcal A(t)(x,0)=(0,Vx)$ 对核向量成立，有
$$
\ker A(t)=0\quad\Longleftrightarrow\quad \det D(t)\ne0.
$$
反向的对应是 $c\in\ker D(t)$ 时取 $(x,0)=\mathcal A(t)^{-1}(0,c)$。$d=0$ 时行列式为一。

令 S 为正则参数集合。若 $t_0\in\overline S$，局部行列式不可能在某邻域恒零，故去心小邻域内处处正则。这说明 $\overline S$ 既开又闭，且包含零，因而是实轴。所有奇异点均孤立且没有有限聚点。由紧性得定理 C。[RotationExceptions](../LeanSmallProblems/BlackHoles/RotationExceptions.lean) 证明了分块等价、行列式解析性、孤立及紧集有限性。局部增广算子的构造为本节纸笔输入。这个论证只适用于已知的解析出发点族，不能直接套到尚未构造的不平衡大电荷曲线上。

## 5. 定量判断标量是否被激发

固定一个紧的正则平衡族。对附近参数，用同样 h、J 和全部新电荷写出常标量 Kerr–Newman 试探场 $z_*$。记 $R=r+M-h/2$，
$$
T_*=\frac{R^4-6a^2R^2y^2+a^4 y^4}{(R^2+a^2y^2)^3}.
$$
根据[此前的精确代入](rotation-kerr-branch.md) §3，只有标量行存在偏差，除权后为 $-2\mathbf B T_*/W$。试探场靠近紧族，$T_*/W$ 的目标范数一致有界。对真解 z 和试探场使用共同解析逆的小球 Lipschitz 估计，给出
$$
\|\sigma/W\|_{m+2,\eta}\le\|z-z_*\|_Z\le C_0|\mathbf B|.
$$
这里取最大积范数。逆导数在紧像上有界，由连续性可取共同的小球半径并在球内用中值不等式。试探场与真解的像可通过缩小参数邻域落入同一个球，见 `uniform_lipschitz` 和 `trial_error`。

为得到下界，记 $\mathcal S(z)$ 为未除权标量方程右端。在固定参数下，$r^2\mathcal S(z)$ 由有界的 $r^2/L$、指数和电磁能构成。$x,\sigma,c,b$ 及所用加权导数在同参数两场之差中都带 W，$E_i$ 的常数电荷项抵消，径向能使用 $\Delta f_r^2=f_\xi^2$。故在一致有界的剖面邻域内逐点有
$$
|r^2(\mathcal S(z)-\mathcal S(z_*))|\le C_1 W\|z-z_*\|_Z.
$$
又 $r^2\mathcal S(z_*)=2\mathbf B r^2 T_*$，$r^2T_*=1+O(1/r)$ 一致成立。取一个足够大的固定 $r_0$，便有
$$
|r_0^2\mathcal L\sigma(r_0,0)-2\mathbf B|\le|\mathbf B|.
$$
该点取值算子 $\sigma/W\mapsto r_0^2\mathcal L\sigma(r_0,0)$ 有界，记其范数上界为 $D>0$。三角不等式给出 $|\mathbf B|\le D\|\sigma/W\|_{m+2,\eta}$，见 `detection`。两边同时保留了不平衡因子，对几乎抵消的电荷也成立。

## 6. 可复核范围

- 四模块共 26 条公开定理，Lean MCP 核对主定理，逐项公理检查只出现 propext、Classical.choice、Quot.sound。全仓构建通过，保留原 Erdős #677 警告，未枚举。
- Lean 证明的是写明假设的定理。几何线性化与奇异值分解的对应、具体 Hölder 空间和紧余项、角向通量输入、局部有限维增广构造和远场估计仍是纸笔论证。整套证明尚未独立复核。本文没有确定数值邻域宽度、全局唯一性、极端解或一般闭式解。
- 背景可参见 [Yazadjiev 的轴向约化与单场唯一性](https://arxiv.org/abs/1009.2442)、[Kerr–Newman 综述](https://arxiv.org/abs/1410.6626)及[一般单场耦合的旋转数值研究](https://arxiv.org/abs/2506.15798)。本轮检索与这些对照不足以认定首创。
