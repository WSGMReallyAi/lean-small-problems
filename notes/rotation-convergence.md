# 任意阶慢旋转级数的收敛性

后续的[耦合矩阵与有限旋转解](rotation-coupling.md) 讨论哪些多场耦合能独立选取，以及局部级数何时能与显式解核对。

## 1. 定理和证据范围

采用[轴向约化方程](rotation-orders.md)第 2 节的记号。固定四维无轴子理论、任意有限个场、严格正的权重 $p_i$（总和为一）、任意有限的带符号电荷参数 $e_i$ 及非极端视界轴段长度 $h>0$。固定标量在无穷远的值，磁单极为零。令 $q_i\ge0$ 满足 $e_i^2=q_i(h+q_i)$。不要求电荷非零、同号或等大。参数 J 通过扭转势的轴值引入。取

$$
r=\frac h2(1+\cosh s),\qquad y=\cos\theta,\qquad
\Delta=r(r-h),\qquad S=1-y^2,\qquad W=r^{-8/15}.
$$

本文 W 始终指衰减权，和上篇重建时的角向位移函数无关。

**定理（约化边值问题）。** 固定整数 $m\ge0$ 和 $0<\alpha<1$。对下面规定的正则性和边界条件，存在 $R>0$，使静态点出发的递推序列在 $|J|<R$ 内绝对收敛到约化方程的解。收敛在所有场共用的加权 $C^{m+2,\alpha}$ 范数内成立，因而可把极限代回二阶方程。解在静态点的一个邻域内唯一。记四组物理势为 $U=(v,c,b,d)$，加上自旋分量后写成 $z=(J,U/W)$。存在与截断阶数 N 无关的 $L>0$，使

$$
\left\|z(J)-\sum_{n=1}^N J^n z_n\right\|_Z
\le \frac{1}{4L}\left(\frac{|J|}{R}\right)^{N+1}.
$$

R 依赖背景和所选范数。下文给出由逆算子和非线性系数确定 R 的办法，未算出具体背景的数值半径。结论不保证极端极限、任意大自旋或跨所有正则阶数统一的半径。固定轴段长度时 ADM 质量可以改变。本文从约化系统开始，四维约化的物理识别和完整时空重建不属于该定理。

**验证边界。** 本文给出数学证明，用经典椭圆理论处理函数空间中的具体算子。Lean 从抽象 Banach 空间中的有界线性取值及导数算子出发，写出了四组非线性残差，证明了解析性、线性化、角矩归纳、系数递推、误差估计及极限满足方程。最末定理 `RotationMoments.convergence` 仍有具体输入。第 2 至 5 节逐项构造这些输入，文末列出未在 Lean 内实现的部分。以下证明尚未经过独立复核。

## 2. 在同一空间中处理轴和视界

### 2.1 函数空间

记 $B_j$ 为 $\mathbb R_s\times\mathbb S^1_\theta$ 上所有统一 $C^{j,\alpha}$ 的实函数，对 s、$\theta$ 分别为偶函数。角变量按 $2\pi$ 周期延拓，故也关于 $\pi$ 偶。用平坦圆柱坐标，也可使用周期拉回。令

$$
\|f\|_j=\sum_{|\beta|\le j}\frac{\|\partial^\beta f\|_\infty+
 [\partial^\beta f]_\alpha}{\beta!}.
$$

这是完备范数，与通常的统一 Hölder 范数等价。由 Leibniz 公式和 Hölder 乘积不等式，$\|fg\|_j\le\|f\|_j\|g\|_j$。故 $A=B_m$ 是含单位的交换实 Banach 代数。取 $E=B_{m+2}$，场数记为 l，令

$$
Z=\mathbb R\times E^l\times E^l\times E^l\times E,\qquad
Y=\mathbb R\times A^l\times A^l\times A^l\times A .
$$

有限乘积用最大范数。物理场 $f=Wu$ 由 $u\in E$ 表示。偶性给出 $s=0$ 的径向正则性，$u$ 的统一界提供无穷远衰减。角坐标上 $y=\pm1$ 时的导数按极限解释。

### 2.2 端点除法

对任一偶变量 t，$u_t(0)=0$，从而
$$
\frac{u_t(t)}{t}=\int_0^1 u_{tt}(\lambda t)\,d\lambda .
$$
在局部坐标中，混合导数对横向参数直接通过积分，t 导数只多出 $\lambda$ 的幂，Hölder 差商不增。故该运算 $C^{m+2,\alpha}\to C^{m,\alpha}$ 有界。令 $\tau=\tanh(s/2)$，则 $r_s/r=\tau$，$W_s/W=-(8/15)\tau$。用上述公式处理 $s=0$ 和 $\theta=0,\pi$，在其余区域用普通光滑系数，得

$$
u\mapsto u_s/\tau,\quad u\mapsto\coth s\,u_s,\quad
u\mapsto u_y=-u_\theta/\sin\theta
$$

都是 $E\to A$ 的有界线性算子。$S u_y=-\sin\theta\,u_\theta$ 甚至有界到 $B_{m+1}$。这里没有把奇异因子单独看作有界乘子。

### 2.3 与标准椭圆估计的连接

设
$$
\mathcal L_j=\partial_s^2+\coth s\,\partial_s+
  S\partial_y^2-jy\partial_y
=\partial_s^2+\coth s\,\partial_s+
  \partial_\theta^2+(j-1)\cot\theta\,\partial_\theta .
$$

它是 $\mathbb H^2\times\mathbb S^j$ 上对双曲原点径向、球面绕轴不变函数的拉普拉斯算子。$j=2,4,6$ 分别使用相应的球面。圆柱偶函数范数与这些对称子空间的统一局部范数等价。这里给出所需细节，以免将跨维数的正则性作为额外假设。

在原点和球极点用正规坐标。限制到直径显然有界，反向只需证明 $F(x,\xi)=f(|x|,\xi)$ 的延拓估计，其中 $\xi$ 是其他坐标。令 $k$ 是对 $\xi$ 微分后剩余的可用阶数。把所得偶函数在 t 上展开到 k 阶，偶 Taylor 多项式成为 $|x|^{2a}$ 的多项式。若余项为 g，则 $|\partial_t^i g|\le C |t|^{k+\alpha-i}$。在 $x\ne0$ 上，k 阶空间导数是 $|x|^{i-k}\partial_t^i g$ 乘光滑方向因子的有限和，故有连续延拓。比较两点时，间距大于较大半径的一半就用余项估计。其余情形两半径可比，方向变化至多为常数乘间距除以半径。对 $i<k$ 用下一阶导数界，对 $i=k$ 直接用 Hölder 界，得到指数 $\alpha$ 的差商界。比较两个横向参数时，对差函数减去 $k-1$ 阶 Taylor 多项式，余项第 i 阶导数被 $C|\xi-\xi'|^\alpha |t|^{k-i}$ 控制，所减多项式的 k 阶空间导数为零。$k=0$ 直接用 Hölder 界。由此得到所有混合范数的估计。两个径向变量相交处连续应用两次。远离双曲原点时距离函数的一阶导数有界，Hessian 为 $\coth s$ 乘切向投影，后续各阶由微分该公式一致有界。球面其余区域紧致，故常数全局一致。

## 3. 具体残差与 Lean 定义

记 $A_i=(r+q_i)^2$，$L_0=\prod A_i^{p_i}$，静态系数 $a_i=A_i^{-1},m_i=A_i/L_0^2,g=L_0^{-2}$。令 $\lambda_j=0,2,4$ 分别对应 $j=2,4,6$。四个场所用的 j 分别为 $2,4,4,6$。对 $f=Wu$，按下表取 `RotationResidual.Jet` 的四个线性算子。

| Lean 名 | 对应的函数 |
|---|---|
| `val` | $u$ |
| `rad` | $f_s/(\tau W)=u_s/\tau-(8/15)u$ |
| `ang` | $u_y$ |
| `lap` | $(\mathcal L_j-\lambda_j)(Wu)/W$ |

`lap` 中最高阶项就是 $\mathcal L_j u$，其余项为 $2(W_s/W)u_s$ 和 $((W_{ss}+\coth s\,W_s)/W-\lambda_j)u$。后者的系数光滑有界，所有所需导数有界。`Model` 的 `spin` 是首坐标投影。各权重、电荷取常函数，其他系数按下表给出。

| Lean 名 | 具体值 |
|---|---|
| `W, S, y, tau2` | $W,S,y,\tau^2$ |
| `a, m, g` | $a_i/W,m_i/W,g/W$ |
| `ga, gm` | $g/(a_i W),g/(m_i W)$ |
| `la, lm, lg` | $\tau\partial_s\log a_i,\tau\partial_s\log m_i,\tau\partial_s\log g$ |

$h>0$ 时 $r\ge h$，$1+q_i/r$ 有正下界。这些系数都在 A 内，含 $1/W$ 的五类至少按 $r^{-2+8/15}$ 衰减。表中 `a` 等含除权，和静态物理系数相差 W。

令 $\mathcal B:Z\to Y$ 的首行是自旋，其余行是[上篇第 2 节](rotation-orders.md)四个方程左边减右边，再分别除 W。末行先除去物理扭转系数 $g\exp(-2\bar v)$ 并展开散度。具体代换有

$$
E_i=e_i+W(Su_{c_i,y}-2yu_{c_i}),\qquad
B_i=W(Su_{b_i,y}-2yu_{b_i}),
$$
$$
\frac{H}{W\tau}=\mathrm{rad}_d-4W\sum p_i u_{b_i}\mathrm{rad}_{c_i},
\quad N=6J+W\left(Su_{d,y}-4yu_d-4\sum p_i u_{b_i} E_i\right).
$$

故 $c_{i,s}H=W^2\tau^2\mathrm{rad}_{c_i}\mathrm{radialTwist}$，$\partial_y\log(g e^{-2\bar v})/W=-2\sum p_i u_{v_i,y}$。两个电磁行的非线性比值分别为 `ga` 乘 $\exp(v_i-2\bar v)$ 和 `gm` 乘 $\exp(-v_i)$。全部代入即得 [RotationResidual](../LeanSmallProblems/BlackHoles/RotationResidual.lean) 的 `vRow, cRow, bRow, dRow`。常数 $6J$ 总有衰减系数或导数因子相伴。因各行只含有界线性算子、有限和、代数乘法及代数指数，$\mathcal B$ 实解析，$\mathcal B(0)=0$。代码 `analytic`、`static` 和 `linearization` 证明上述代数映射的性质。目标为 $\mathcal B(z)=Jf_*$，$f_*=(1,0,0,0,0)$。

## 4. 可逆的三角算子与紧余项

记 $\mathcal A=D\mathcal B(0)$。本节先用未除权的物理变量写出算子，在 Z 与 Y 上统一以 $u\mapsto W^{-1}\mathcal P(Wu)$ 实现。四个对角块为

$$
\mathcal P=\mathcal L_j+(\partial_s\log w)\partial_s-V,\qquad
(j,w,V)=(2,1,2a_i e_i^2),(4,a_i,2),(4,m_i,2),(6,g,4).
$$

### 4.1 每个对角块的有界逆

取 $\delta=8/15$，$\beta=\partial_r\log w$。有
$$
\frac{\mathcal P W}{W}
=\delta(\delta-1)-\delta^2 h/r-\delta(1-h/r)r\beta-V\le-1/10 .
$$
首行 $\beta=0,V\ge0$。其余行由 $r\partial_r\log g=-4\sum p_i r/(r+q_i)$ 得 $r\beta\ge-4$，且 $V\ge2$。这些标量估计见 [RotationModes](../LeanSmallProblems/BlackHoles/RotationModes.lean) 的 `drift_bound`、`barrier_bound`。

给定 $F\in A$，要解 $\mathcal P f=WF$。在 $\mathbb H^2$ 的半径 R 球乘整个 $\mathbb S^j$ 上施加外球面零 Dirichlet 条件。可直接用散度型
$$
-\operatorname{div}(w\nabla f)+wV f=-wWF .
$$
每个有限区域内 w 有正下界，双线性型 $\int w(\nabla f\cdot\nabla u+Vfu)$ 在 $H^1_0$ 上由 Poincaré 不等式强制，故 Lax–Milgram 给出唯一弱解。唯一性保证旋转对称性。以 $(\pm f-10\|F\|_\infty W)_+$ 作试验函数，利用屏障和 $V\ge0$ 得
$$
|f|\le 10\|F\|_\infty W .
$$
这里的常数独立于区域大小。有限域 Poincaré 常数和 w 的下界无需一致。

由经典局部椭圆正则性与内 Schauder 估计，在距外边界至少一单位的正规坐标小球上，
$$
\|f\|_{C^{m+2,\alpha}(B_\epsilon)}
\le C\left(\|f\|_{C^0(B_{2\epsilon})}
+\|WF\|_{C^{m,\alpha}(B_{2\epsilon})}\right).
$$
所用标准结果可参见 [Gilbarg–Trudinger，第 6、8 章](https://link.springer.com/book/10.1007/978-3-642-61798-0)。若从弱解出发，也可先在有限域上取光滑对称逼近，令右边在较低 Hölder 指数下收敛、原指数范数一致有界。圆柱上的偶周期卷积给出这种逼近。对光滑右边由内正则性应用上式，再取极限，避免假定光滑函数在同指数大 Hölder 空间中稠密。

乘积流形有统一正规坐标半径和统一的几何系数界，$\nabla\log w$ 与 V 的所需导数一致有界。$\log W$ 的正阶导数一致有界，W 在每个固定小球上与中心值可比，故先除以中心值再估计得到 $\|f/W\|_{m+2}\le C'\|F\|_m$，限于距外边界至少一单位的区域。令 R 增大，逐紧集用 Arzelà–Ascoli 及对角子列得到全局解。原 Hölder 半范数界由逐点差商传递。齐次解趋于零，在每个有限域用最大值原理再令半径趋于无穷，得唯一性。因此每一块均为 $E\to A$ 的有界同构。

### 4.2 系统结构

定义 T 保留首行恒等和上述各对角块，另保留两项
$$
v\longmapsto -e_i\partial_y v_i\quad(c_i\text{ 行}),\qquad
b\longmapsto -4\sum p_i e_i\partial_y b_i\quad(d\text{ 行}).
$$
二者按第 2 节有界。给定目标，先读出自旋并解 v、b，再解 c、d，故 $T:Z\to Y$ 是有界线性同构。两项含可能损失两阶的裸 $\partial_y$，没有要求它们紧。

按 `RotationResidual.linearization`，$\mathcal A-T$ 的非零行在物理变量中为
$$
4a_i e_i(S c_{i,y}-2yc_i),\qquad
(g/m_i)e_i\left(6J+S d_y-4yd-4\sum p_j e_j b_j\right).
$$
J 项除 W 后是有限秩。其余部分除 W 后，W 因与角导数交换而消去，只含零阶或 $S\partial_y$，且系数 $a_i,g/m_i$ 及有限阶导数以 $O(r^{-2})$ 衰减。用关于 s 偶的光滑截断，截断上的有界像在 $C^{m+1,\alpha}$ 中有界，因而在 $C^{m,\alpha}$ 中相对紧。后一点也可由 $C^m$ 紧性与最高阶导数的一致 Lipschitz 界插值得到。截断外的算子范数由尾部系数界控制，趋于零。故 $T-\mathcal A$ 紧。这证明了 Lean 中 T 和 `hc` 的具体数学输入。

## 5. 用幂矩验证零核

取 $\mathcal A z=0$。首坐标给出自旋变化为零。对每个 $r>h$ 记 $\langle f\rangle_n=\int_{-1}^1 y^n f(y)\,dy$，在使用的下标范围内定义
$$
u_{i,n}=\langle v_i\rangle_n,\quad
C_{i,n}=\frac{\langle S c_i\rangle_{n-1}}{n+1},\quad
B_{i,n}=\frac{\langle S b_i\rangle_{n-1}}{n+1},\quad
D_n=\frac{\langle S^2d\rangle_{n-2}}{(n+1)(n+2)}.
$$
四列分别从 $0,1,1,2$ 阶开始。下面 $k=n(n+1)$，撇号只表示 r 导数。假定较低阶矩均为零。

### 5.1 径向方程如何得到

令 $\mathcal D=\partial_s+\coth s$，则 $\mathcal D\partial_s=\partial_r(\Delta\partial_r)$。在任意紧的内部 r 区间上可以将两次径向求导移入角积分。角向算子 $L_j=S\partial_y^2-jy\partial_y$ 对权 $S^{j/2-1}$ 自伴，因为
$$
S^{j/2-1}L_j f=\partial_y(S^{j/2} f_y).
$$
两次分部积分时，$f,f_y$ 有界，端点因子消失。在逼近端点的内部区间上做计算再取极限即可。对 $l\ge0$，
$$
L_j y^l=l(l-1)y^{l-2}-l(l+j-1)y^l .
$$
次数为负的零系数项一律省略。代入 $l=n,n-1,n-2$，连同 $0,-2,-4$ 的常数项，三种角向对角系数依次为 $-k,-k,-(k-2)$，其余全是低阶矩。

跨行项分别用
$$
\begin{aligned}
\langle (S c)_y\rangle_n &=-n\langle S c\rangle_{n-1},\\
\langle S v_y\rangle_{n-1}
&=(n+1)\langle v\rangle_n-(n-1)\langle v\rangle_{n-2},\\
\langle S(S d_y-4yd)\rangle_{n-1}
&=-(n-1)\langle S^2d\rangle_{n-2},\\
\langle S^2 b_y\rangle_{n-2}
&=(n+2)\langle S b\rangle_{n-1}-(n-2)\langle S b\rangle_{n-3}.
\end{aligned}
$$
这些恒等式解释了 `RotationMoments.mode` 中的两个分母。单极 $n=0$ 给出 $(\Delta u_i')'=2a_i e_i^2 u_i$。$n\ge1$ 省略阶数下标后，
$$
\begin{aligned}
(\Delta u_i')'&=(k+2a_i e_i^2)u_i+4a_i e_i k C_i,\\
(\Delta a_i C_i')'&=a_i(k C_i+e_i u_i),\\
(\Delta m_i B_i')'&=k m_i B_i+g e_i T_n,\\
(\Delta g D')'&=g T_n\quad(n\ge2),\\
T_n&=(k-2)D+4\sum p_i e_i B_i .
\end{aligned}
$$
$n=1$ 时设 $D=0$ 并去掉独立的 D 方程。以上推导只用有限个矩，不涉及球谐级数的逐项微分。

### 5.2 端点、归纳和完备性

所有物理场及 s 导数在无穷远都是 $O(r^{-\delta})$，在 $s=0$ 处场有界、s 导数为 $O(s)$。因 $\Delta\partial_r=\sqrt\Delta\,\partial_s$，各个场值乘对应通量在视界为 $O(s^2)$，在无穷远至多为 $O(r^{1-2\delta})=O(r^{-1/15})$。定阶的角积分保持这些估计。单极本身在无穷远也趋零。以上给出 `Projected` 的全部微分、连续性和端点输入。

每个 $n\ge1$ 的偶模式能量包含
$$
(k-2a_i e_i^2)u_i^2+4a_i(kC_i+e_i u_i)^2,
$$
其中 $a_i e_i^2\le q_i/(h+q_i)<1$。奇模式的势能项为 $4\sum p_i k m_i B_i^2+gT_n^2$。通量恒等式、单极及偶极的退化情形由 [RotationModes](../LeanSmallProblems/BlackHoles/RotationModes.lean) 处理。`Projected.zero_at` 按 n 强归纳，推出全部矩为零。

若连续实函数 f 的所有幂矩为零，由 Weierstrass 逼近，选多项式 p 满足 $\|p-f\|_\infty<\epsilon$，则
$$
0\le\int f^2\le 2\int p f +2\epsilon^2=2\epsilon^2 .
$$
故 f 恒为零。分别用于 $v_i,S c_i,S b_i,S^2 d$，由开区间正性及端点连续性恢复各场。代码 `determinate`、`recover`、`Projected.vanishes` 已证明这一步。最后，字段取值映射 `fields` 由 $f=Wu$ 给出，W 在有限点严格为正，偶周期对称性和连续性保证内域取值决定整个函数。结合自旋分量，得到 `faithful`。至此 $\mathcal A$ 的核为零。

由 $T^{-1}\mathcal A=I-T^{-1}(T-\mathcal A)$ 和 Fredholm 择一定理，$\mathcal A$ 存在有界逆 M。Lean 的 `linear_inverse` 得到的等价映射取正向 $\mathcal A$，其 `symm` 对应本文 M。整个证明只需要一个全局有界逆，未把每个模式的唯一性当作全局逆估计。

## 6. 直接证明递推收敛

### 6.1 一组不依赖阶数的常数

令 $e=M f_*$（和带下标的电荷 $e_i$ 不同），$G(z)=z-M\mathcal B(z)$。有 $G(0)=0,DG(0)=0$。取 G 在零点的连续多线性展开 $P_k$，于是方程写成

$$
z=J e+\sum_{k\ge2}P_k(z,\ldots,z).
$$

取 $d>0$ 使展开在 $\|z\|<d$ 表示 G，再取小于多线性级数半径的 $\rho>0$。存在 $C>0$ 使 $\|P_k\|\le C\rho^{-k}$。也可以直接从第 3 节的有限表达式得界，对有界线性项取算子范数乘 $\rho$，常数项取范数，和与乘积使用三角不等式及次乘性，指数用标量指数级数，最后计入 M 的范数。一个可用的选择为

$$
L=\max(1,C)\max(1,\rho^{-1})^2+d^{-1},
\qquad b=\frac1{4L},\qquad R=\frac1{6L(1+\|e\|)}.
$$

对 $k\ge2$，$1\le k-1$ 且 $k\le2(k-1)$，故 $\|P_k\|\le L^{k-1}$，且 $b<d$。由几何级数，
$$
R\|e\|+\sum_{k\ge2}\|P_k\|b^k
\le\frac1{6L}+\frac1L\sum_{k\ge2}4^{-k}
=\frac1{4L}=b .
$$

[RotationConvergence](../LeanSmallProblems/BlackHoles/RotationConvergence.lean) 的 `remainder`、`geometric`、`converge` 以及 [RotationSeries](../LeanSmallProblems/BlackHoles/RotationSeries.lean) 的 `geometric_budget` 证明这一选取可行。无需把未知解的解析性作为输入。

### 6.2 有限和估计

令 $z_0=0$，按下式定义 $z_n$，
$$
z_n=\mathbf1_{n=1} e+
\sum_{k=2}^n\ \sum_{\substack{i_1+\dots+i_k=n\\i_j\ge1}}
P_k(z_{i_1},\ldots,z_{i_k}).
$$

每个 $i_j\le n-1$，递推良定且唯一。乘回 $\mathcal A$，此式等价于逐阶在原残差中抽取 J 的系数。特别地，首坐标一次项为 1，其余阶为零。定义 $B_N=\sum_{n=1}^N R^n\|z_n\|$。$B_0=0$，并且
$$
B_{N+1}\le R\|e\|+\sum_{k=2}^{N+1}\|P_k\|B_N^k\le b
\quad\text{只要 }B_N\le b.
$$

第一步按 k 汇总所有正整数元组。去掉总次数限制，把每个下标独立放宽到 $1,\dots,N$，右边成为有限乘积。此时尚未交换任何无穷和。归纳得到所有 $B_N\le b$，即在 $|J|\le R$ 时绝对收敛。对 $|J|<R$ 记 $q=|J|/R$，直接估计尾部得
$$
\|z(J)-z^{[N]}(J)\|\le q^{N+1}b,\qquad
 z^{[N]}=\sum_{n=1}^N J^n z_n .
$$

### 6.3 极限满足方程

令 $G_N=\sum_{k=2}^N P_k$，在对角线上求值。对 $N\ge1$，展开有限多线性乘积并按总次数重新分组。次数不超过 N 的部分由递推完全抵消。其余项次数至少为 $N+1$，故
$$
\|Je+G_N(z^{[N]})-z^{[N]}\|
\le q^{N+1}\sum_{k=2}^N\|P_k\|B_N^k
\le q^{N+1}b .
$$
每个固定 k 的项由连续性收敛，全体以可求和的 $\|P_k\|b^k$ 控制。因此 $G_N(z^{[N]})\to G(z)$。令 N 趋于无穷即得 $\mathcal B(z)=J f_*$。有限和与尾项界见 `Recurs.mass_bound` 和 `Recurs.error`。代回方程的步骤见 `Recurs.defect`、`Budget.poly_limit`、`Recurs.solves` 和 `all_orders`。

还可以直接估计截断解代回完整方程的残差。由 $B_N\le b$ 得 $\|z^{[N]}\|\le qb$，故在这个点，$G-G_N$ 的范数至多为 $q^{N+1}\sum_{k\ge2}L^{k-1}b^k=q^{N+1}b/3$。与上式相加，再乘回 $\mathcal A$，得到纸笔推论
$$
\|\mathcal B(z^{[N]})-J f_*\|_Y\le \tfrac43\|\mathcal A\|\,b\,q^{N+1}\qquad(N\ge1).
$$

还有直接的唯一性检验。半径 b 的闭球内，用多线性伸缩差分依次替换每个输入，G 的 Lipschitz 常数不超过
$$
\sum_{k\ge2} k L^{k-1} b^{k-1}=\frac1{(1-1/4)^2}-1=\frac79<1 .
$$
故此球内解唯一。这一显式常数为纸笔补充，原有 [RotationBranch](../LeanSmallProblems/BlackHoles/RotationBranch.lean) 另证局部唯一性的抽象版本。

## 7. 可复核范围

- [RotationMoments](../LeanSmallProblems/BlackHoles/RotationMoments.lean) 的 `convergence` 调用 `RotationResidual.convergence`，再调用 `RotationConvergence.converge`，最终使用 `RotationSeries.all_orders`。形式结论 `Converges` 同时给出逆导数、系数来源、正半径、绝对可和、和满足方程及每一阶的误差界。
- Lean 假设是给定 Banach 空间和有界取值算子、一份比较同构 T、紧余项证明、取值忠实性以及线性化齐次解满足 `Projected`。圆柱 Hölder 空间的实例、Lax–Milgram 与 Schauder 估计、截断紧性、场的投影分部积分及端点估计在上文以数学论证完成，尚未在 Lean 内构造。尤其不能把 §4 的椭圆理论称为已由内核验证。
- 本次用 Lean MCP 检查诊断、证明目标和主要定理。四个新增模块 28、4、8、5 条公开定理逐条检查公理，仅使用 propext、Classical.choice、Quot.sound。全仓构建通过，保留原 Erdős #677 既有警告。没有新增公理、sorry 或 native_decide，未运行数值枚举。
