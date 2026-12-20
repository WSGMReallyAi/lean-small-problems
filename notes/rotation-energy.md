# 有限旋转与非零耦合下，独立电荷展开的显式下界

[后续条件证明](rotation-spacetime.md)用辅助球面的角向模式处理轴与视界，恢复原变量的端点正则性，并给出四维度规和规范场的重建公式。

## 1. 结论与适用范围

[上轮的电荷半径](rotation-radius.md)在平衡直线上是精确的。只改一个电荷通常会破坏平衡，原有的显式解随即失效。本稿用比较原理逐阶控制场和梯度能量，得到不依赖未知 Schauder 常数的半径。代价是改变了所控制的范数。本文是一份待独立复核的条件证明稿。

**问题。** 采用[无轴子、多标量、指数耦合模型](rotation-coupling.md) §3 的约化方程。固定轴段长 $h>0$ 和角动量 $J$，从非极端 Kerr–Newman 平衡解出发。初始质量 $M$，旋转参数 $a=J/M$，电荷 $Q=q n$，$q=|Q|>0$，$|n|=1$，$M^2=a^2+q^2+h^2/4$。任意有限个实标量及电磁场，固定耦合向量 $\alpha_i$，要求
$$
\sum_i n_i^2\alpha_i=0,\qquad
\sum_i n_i^2(\alpha_i\cdot U)^2\le |U|^2\quad\text{对所有标量向量 }U.
$$
令 $Q(t)=Q+tV$，$V$ 是任意实单位向量。只在初始点要求平衡。

**输入。** 沿用[带电背景证明](rotation-bridge.md) §2–3 的线性化分解、端点正则性和可逐阶求解性。具体只需每阶存在具备该文边界条件、允许下文微分运算的系数。旧分支在未知小邻域的解析性足以给出这些输入。下文不假定它在所算半径内已经存在。

**常数。** 记 $k=M-h/2$，$P=h+k$，以及
$$
W=\frac{2k}{h}+\frac{2a^2}{hP},\quad P_m=\frac{q|a|}{P^2},\quad
C=\max\left(2,\sqrt W,\frac{2q|a|}{hP}+P_m W\right),
$$
$$
d=\max(1,4P_m),\qquad A=\max\left(1,\frac{1+\max_i|\alpha_i|}{2}\right),
\qquad B=A^2 C^2.
$$

**定理。** 对 §3 的归一化差场 $Z=\sum_{j\ge1}t^j Z_j$，下列下界对所有 $V$ 有效。
$$
\boxed{\rho=\frac{q}{1640\,B(1+30B)d}},\qquad
\sum_{j\ge1}\rho^j\sup_{r\ge h,\ |y|\le1}\frac rh|Z_j(r,y)|
\le\frac1{820 A B}.
$$
这里 $y=\cos\theta$。在 $|t|\le\rho$ 上级数一致绝对收敛，梯度在开外部的紧集上按 $L^2$ 绝对收敛。和在开外部满足约化方程，且在严格较小圆盘上有内部光滑收敛。标量是 $Z$ 的直接分量。对任意 $N\ge0$，
$$
\left|\sigma(t)-\sum_{j=1}^N t^j\sigma_j\right|
\le \frac{h}{820 A B r}\left(\frac{|t|}{\rho}\right)^{N+1}.
$$

**双电荷例子。** 取 $\alpha_1=1,\alpha_2=-1$，$Q_1=Q_2=1/(2\sqrt2)$，$M=1$，$a=4/5$，则 $h=\sqrt{11}/5$，$A=d=1,C=2,B=4$。因此
$$
\rho=1/1587520\simeq6.29913\times10^{-7}.
$$
只把 $Q_1$ 加上 $10^{-7}$ 也在范围内。截到八阶的标量场误差小于 $2\times10^{-11}h/r$。本文没有计算八阶系数本身。这个半径只是充分下界，远小于上一稿沿平衡方向的精确半径。

## 2. 让同一个比较函数控制下一阶所需的能量

置 $x=h/r$，$S=1-y^2$，$\Delta=r(r-h)$。所有梯度内积都使用
$$
\nabla=(\sqrt{\Delta}\partial_r,\sqrt S\partial_y),\qquad
\mathcal L=\operatorname{div}\nabla=\partial_r(\Delta\partial_r)+\partial_y(S\partial_y)
=x^2\partial_x((1-x)\partial_x)+\partial_y(S\partial_y).
$$
散度相对 $dr\,dy$，即 $\operatorname{div}(F_1,F_2)=\partial_r(\sqrt\Delta F_1)+\partial_y(\sqrt S F_2)$。

### 2.1 源项与梯度的估计

对非负源 $F$，记 $F\preceq K$ 表示有比较函数 $G$ 满足
$$
0\le G\le Kx,\qquad -\mathcal L G\ge F .
$$
函数在压紧方形上连续，无穷远为零，正 $x$ 处满足 [RotationBarrier.Field](../LeanSmallProblems/BlackHoles/RotationBarrier.lean) 的导数及通量条件。由 $x>0$ 的开区域延到轴和视界时取连续极限。以下用三类界。

- 场值用普通上确界，必要时显式保留衰减 $x$。
- 一阶量 $D$ 的界为 $b$，指 $|D|^2\preceq b^2$。
- 方程源项 $F$ 的界为 $K$，指 $|F|\preceq K$。有限维向量与矩阵均用欧氏长度或 Frobenius 范数。

同类的界可以相加。若一阶量的界为 $a_1,a_2>0$，则乘积的源项界为 $a_1a_2$，因为
$$
|D_1||D_2|\le \frac{a_2}{2a_1}|D_1|^2+\frac{a_1}{2a_2}|D_2|^2.
$$
对 $|D_1+D_2|^2$ 用同一不等式即可。界为零时相应量恒零。有界场乘一阶量或源项只需乘上场值界。

### 2.2 带源的平方和

设某阶的归一化差场为 $Z_j$，$m=|Z_j|^2$，线性化右侧的外力长度为 $F$。用[此前两组平方和](rotation-bridge.md)的各向贡献之和 $\mathcal E$。[上轮长度估计](rotation-radius.md) §2 的证明逐阶适用，因为它只使用外力长度。于是
$$
\mathcal L(m/2)\ge\mathcal E-\sqrt m F,\qquad
\mathcal L(\sqrt{m+\epsilon^2}-\epsilon)\ge-F\quad(\epsilon>0).
$$
具体地，对每个加权方向 $i$，将一阶导数换成 $\nabla_iZ_j-\lambda Z_j$。反对称项抵消，得 $\mathcal E_i-2\lambda\langle Z_j,\nabla_iZ_j\rangle+\lambda^2m\ge0$，再取 $\lambda=\langle Z_j,\nabla_iZ_j\rangle/(m+\epsilon^2)$。各阶 $m$ 在端点满足通量条件，尽管个别场带 $\sqrt S$。

若 $F\preceq K$，取其比较函数 $G$。比较原理后令 $\epsilon$ 趋零，得到 $\sqrt m\le G\le Kx$。再取
$$
H=KG-m/2,\qquad 0\le H\le K^2x,\qquad
-\mathcal L H\ge KF+\mathcal E-\sqrt m F\ge\mathcal E .
$$
因此 **$\sqrt{\mathcal E}$ 的一阶量界同样是 $K$**。这使得下一阶的梯度乘积仍有同类的源项界。上述比较和乘积规则见 [RotationPotential](../LeanSmallProblems/BlackHoles/RotationPotential.lean)。

## 3. 固定背景与非线性方程

### 3.1 背景的显式界

背景写作 $u_0=\log g_{\phi\phi}=\log(Sr^2)+x_0$，$L=r^2e^{x_0}$，$R=r+k$，$\Sigma=R^2+a^2y^2$。取公共电、磁势 $\chi,\psi$，使初始各场为 $n_i\chi,n_i\psi$，扭转势记为 $Y_0$。设
$$
p=\nabla u_0,\quad X=e^{-u_0/2}\nabla\chi,\quad Y=e^{-u_0/2}\nabla\psi,\quad
\beta=e^{-u_0/2}\psi,\quad \omega=e^{-u_0}(\nabla Y_0-4\psi\nabla\chi).
$$
空间内积和电荷指标缩并下文按维度理解。由[显式公式](rotation-coupling.md) §5，$R^2\le L\le R^2(1+a^2/R^2)^2$，$\psi=qaRS/\Sigma$。用 $\log(1+t)\le t$ 得
$$
0\le x_0\le W x,\quad |\beta|\le q|a|\sqrt S/R^2\le P_m\le1/2,\quad
-\mathcal L x_0=2(|X|^2+|Y|^2)+|\omega|^2 .
$$
其中 $2q|a|\le q^2+a^2\le P^2$。故 $(X,Y,\omega)$ 合在一起的一阶量界为 $C$。由 $W x_0-x_0^2/2$ 得 $|\nabla x_0|^2\preceq W^2$。又 $|\nabla\log(Sr^2)|\le 2/\sqrt S$，$\beta\nabla\log(Sr^2)$ 的长度至多 $2q|a|x/(hP)$。由于 $-\mathcal L x=x^2$，可得 $\beta p$ 的一阶量界为 $2q|a|/(hP)+P_m W\le C$。直接把 $p$ 当成有界系数会在轴上出错。

### 3.2 吸收改变的电荷边界值

令 $m_i=n_i+tV_i/q$，$\delta=\sum_i m_i^2-1$。只用下式引入新电荷，背景中的 $X,Y,\beta,p,\omega$ 始终固定。以下式定义 $Z=(v,U,e,b,w)$。
$$
\begin{aligned}
u&=u_0+v,\qquad \sigma=U,\\
\chi_i&=m_i\chi+e^{u_0/2}e_i/2,\qquad
\psi_i=m_i\psi+e^{u_0/2}b_i/2,\\
Y_{\rm tw}&=Y_0+4\sum_i m_i\psi\,(\chi_i-m_i\chi)+e^{u_0}w .
\end{aligned}
$$
每阶 $e,b$ 带 $\sqrt S$，$w$ 带 $S$，且 $Z(0)=0$。记 $D_\pm f=\nabla f\pm pf/2$，
$\mathcal D f=\nabla f+pf$，$F_i=m_i X+D_+ e_i/2$，$G_i=m_iY+D_+ b_i/2$。把实际扭转一形式除以背景 $e^{u_0}$ 后得到
$$
g=\omega+\mathcal D w+2\sum_i m_i(e_iY-b_i X)-\sum_i b_i D_+e_i+T,\qquad
T=-4\delta\beta X .
$$
扭转势中的修正项消去了含 $m_i\beta D_+e_i$ 的交叉项。记 $\operatorname{div}_p H=\operatorname{div}H-p\cdot H$。由 $\operatorname{div} X=p\cdot X/2+\omega\cdot Y$ 和 $\nabla\beta=Y-p\beta/2$，
$$
\operatorname{div}_p T=-4\delta(Y\cdot X-\beta p\cdot X+\beta\omega\cdot Y).
$$
括号里第一项的源项界为 $C^2/2$，第二项为 $C^2$，第三项为 $P_m C^2/2$。因此除去 $\delta$ 后的界为 $7C^2$。

## 4. 各行方程与系数的逐项核算

令 $\eta_i^\pm=-v\pm\alpha_i\cdot U$，$D_0=|p|^2/4+|\omega|^2/2+|X|^2+|Y|^2$。在复参数延拓时，下列场方程的平方与点积按双线性延拓，估计才用复范数。重力和标量行右侧为
$$
\begin{aligned}
\mathcal L v&=-2\sum_i(e^{\eta_i^+}F_i^2+e^{\eta_i^-}G_i^2)-e^{-2v}g^2-\mathcal L u_0,\\
\mathcal L U&=2\sum_i\alpha_i(e^{\eta_i^+}F_i^2-e^{\eta_i^-}G_i^2).
\end{aligned}
$$
两个 Maxwell 行定义 $M_i^e=(\mathcal L-D_0)e_i$，$M_i^b=(\mathcal L-D_0)b_i$，其右侧为
$$
\begin{aligned}
M_i^e&=2[-\nabla\eta_i^+\cdot F_i+e^{\eta_i^-}g\cdot G_i-m_i\omega\cdot Y],\\
M_i^b&=2[-\nabla\eta_i^-\cdot G_i-e^{\eta_i^+}g\cdot F_i+m_i\omega\cdot X].
\end{aligned}
$$
在 $\operatorname{div}_p g=2\nabla v\cdot g$ 中用 $(\operatorname{div}-p/2)\,D_+e_i=M_i^e$ 消去电势二阶导数。扭转行成为
$$
\begin{aligned}
(\mathcal L+\mathcal L u_0-|p|^2)w
={}&2\nabla v\cdot g-\operatorname{div}_p T+\sum_i(D_- b_i\cdot D_+ e_i+b_i M_i^e)\\
 &-2\sum_i m_i[D_-e_i\cdot Y-D_-b_i\cdot X-\omega\cdot(e_i X+b_i Y)] .
\end{aligned}
$$
这里 $\mathcal L u_0$ 是乘法系数。各行中关于 $Z$ 的一次项移到左边，给出[上一稿的 Jacobi 方程](rotation-bridge.md)。例如扭转行最后一项展开后恰给出平行模式的 $pY+2\omega X$ 和 $-pX+2\omega Y$ 项。有关乘积、漂移和背景界见 [RotationEnergyFrame](../LeanSmallProblems/BlackHoles/RotationEnergyFrame.lean)。

### 4.1 从平方和控制一阶量

若某阶源项界为 $z$，则 $\sup|Z_j|\le z$，$\sqrt{\mathcal E}$ 的一阶量界为 $z$。令 $H_0=(|X|^2+|Y|^2+|\omega|^2)^{1/2}$。逐方向查看前文平方和的前几项，它们是导数加反对称矩阵乘场。平行块的矩阵 Frobenius 范数平方为 $2(5|\omega|^2/4+2|X|^2+2|Y|^2)$，配对块为 $2(|\omega|^2/4+s_i^2(|X|^2+|Y|^2))$，其中 $s_i\le1$ 是耦合奇异值。每块的算子范数至多 $2H_0$，正交直和不引入场数因子。

其余平方中，平行块含 $(pw-\omega v,pe-2Xv,pb-2Yv)/2$ 的长度平方，配对块含 $(pe-\omega b+2s_i XU_i,pb+\omega e-2s_i YU_i)/2$ 的长度平方。故
$$
|\nabla Z_j|\le\sqrt{\mathcal E}+2H_0|Z_j|,\quad
|p(w_j,e_j,b_j)|\le 2\sqrt{\mathcal E}+2H_0|Z_j| .
$$
对配对块中的修正项可直接用 Frobenius 范数界 $\sqrt{2|\omega|^2+4s_i^2(|X|^2+|Y|^2)}$。

因此由 $C\ge2$，下面三个一阶量的界分别为
$$
\nabla Z_j:\ 3Cz,\qquad D_\pm(e_j,b_j):\ 4Cz,\qquad\mathcal D w_j:\ 6Cz .
$$

## 5. 把无限多个非线性乘积化成一个实变量估计

令 $z=\sum_{j\ge1}z_j \tau^j$ 为各阶源项界的形式级数，$\ell=d\tau/q$ 记电荷改变量的界，$s=Az+\ell$。这里 $\tau$ 是记录次数的非负变量。所有上界均逐系数理解，在代入 $z$ 之前先按场与电荷的总次数分组。对每个固定次数只有有限个乘积。

把一阶量界除以 $C$，源项界除以 $C^2$。记
$$
H=1+2s,\qquad G=1+8s+4s^2,\qquad E=(1-2s)^{-1}.
$$

- $(F_i,G_i)_i$ 的联合一阶量界至多 $1+\ell+2z\le H$。每个指数的系数由 $\exp(2s)$ 控制，逐系数再用 $E$ 控制。这里对不同场的指数取统一上界，电磁指标的求和用平方和或 Cauchy 不等式。
- $g$ 的一阶量界至多 $1+6z+2z(1+\ell)+4z^2+2\ell+\ell^2\le G$。最后两项用 $4P_m\le d$ 和 $|\delta|$ 的系数界 $2\tau/q+(\tau/q)^2$。
- Maxwell 两行合起来的源项界至多 $M_*=2(6sH+EGH-1)$。常量及 $m_i$ 单独改变而其余因子不变的项在方程中精确抵消，估计只扣掉常量。$\nabla\eta_i^\pm$ 的一阶量界由 $6s$ 控制。

为看清一次项，先只变动电荷，令 $Z=0$。重力和标量的电磁部分合计至多 $8A\ell$，重力的扭转平方贡献至多 $4\ell$。Maxwell 只剩 $T$ 与背景电磁量的乘积，至多 $4\ell$。扭转行的 $\operatorname{div}_p T$ 至多 $14\ell$。所以全部一次外力可用 $30A\ell$ 控制。

对于总次数至少二的项，合并各行的界并提出 $A\ge1$ 后，保留下式中次数至少为二的部分。
$$
\begin{aligned}
P_*(s)={}&4EH^2+EG^2+M_*\\
 &+6sG+10s(1+s)+7(2s+s^2)+16s^2+sM_* .
\end{aligned}
$$
第二行依次来自扭转方程的 $\nabla v$ 项、含 $m_i$ 的混合项、$\operatorname{div}_p T$、两导数乘积和 $b_i M_i^e$。例如混合项中 $D_-$ 与电磁背景缩并给出 $4z$，$\omega$ 与场和背景缩并给出 $z$，再乘 $2(1+\ell)$。这里先删去总次数零与一的单项式，再代入各阶场界。故无需对代入后的级数做带负号的估计。

直接通分得到非负系数的级数
$$
\begin{aligned}
P_{\ge2}(s)&=P_*(s)-5-108s
=\frac{s^2(401-66s-64s^2)}{1-2s}\\
&=401s^2+736s^3+\frac{1408s^4}{1-2s}\le410s^2
\qquad (0\le s\le1/100).
\end{aligned}
$$
最后一个不等式是实数值估计。逐系数使用的是前面的非负展开。恒等式和实数值界见 [RotationEnergyRadius](../LeanSmallProblems/BlackHoles/RotationEnergyRadius.lean)。

## 6. 有限阶归纳、求和和方程

### 6.1 半径与误差

按次数递推，可直接选取非负的界
$$
z_j=C^2 A\,[\tau^j]\big(30\ell+P_{\ge2}(Az+\ell)\big).
$$
右侧只用严格低阶系数。§2 的比较结论保证第 $j$ 阶实际场及能量都受 $z_j$ 控制。于是 $s=Az+\ell$ 满足
$$
s=(1+30B)\ell+B P_{\ge2}(s).
$$
令 $S_N$ 为前 $N$ 阶在 $\tau=\rho$ 的部分和，$S_0=0$。只要 $S_N\le b_*=1/(820B)$，即有
$$
S_{N+1}\le (1+30B)d\rho/q+B P_{\ge2}(S_N)
\le b_*/2+410B b_*^2=b_* .
$$
其中 $B\ge4$ 保证 $b_*<1/100$。由非负性可取极限。这给出 §1 的结论，余项只要从第 $N+1$ 阶起提出共同因子 $(|t|/\rho)^{N+1}$ 即得。[RotationEnergyOrders](../LeanSmallProblems/BlackHoles/RotationEnergyOrders.lean) 从逐阶有序乘积界推出该归纳和绝对收敛，不需事先假定无穷和存在。Lean 中 $c(n)$ 表示 $\rho^{n+1}[\tau^{n+1}]s$。

### 6.2 求和后在外部满足方程

取开外部 $r>h, |y|<1$ 中任一紧集 $K$。若 $F\preceq L$，取非负光滑紧支撑函数 $\varphi\ge1$ 于 $K$，分部积分给出
$$
\int_K F\,dr\,dy\le\int G(-\mathcal L\varphi)\,dr\,dy
\le L\int x|\mathcal L\varphi|\,dr\,dy .
$$
一阶量界因而控制局部 $L^2$ 范数。按 §4 逐阶应用可得归一化场的级数在局部 $H^1$ 中绝对收敛。由于场本身还一致绝对收敛，指数可在一致范数下求和，梯度乘积可在局部 $L^1$ 中求和。把每阶方程对紧支撑试验函数积分再相加即得弱方程。开外部内变量换元光滑可逆。

**内部正则性的细节。** 在 $r=h(1+\cosh \xi)/2$、$y=\cos\theta$ 的内部坐标，主部为普通二维 Laplace 算子，漂移在紧集上有界。上述复参数和 $Z$ 满足 $|\Delta_{\rm flat}Z|\le C_K(1+|\partial Z|^2)$。对 $|t|\le\rho$，联合连续性给出共同的连续模。取半径 $l$ 的内部圆盘上同边值的调和延拓 $H_l$。试验 $Z-H_l$，复分量分开作实内积，得
$$
\int|\partial(Z-H_l)|^2\le C_K\operatorname{osc}_{B_l}Z\left(l^2+\int|\partial Z|^2\right).
$$
试验函数连续且在边界为零，延零后先向盘内收缩再磨光，可按一致和 $H^1$ 两个范数逼近。用调和函数的能量缩放，$\Phi(l)=\int_{B_l}|\partial Z|^2$ 满足
$\Phi(\lambda l)\le 2\lambda^2\Phi(l)+C_K\operatorname{osc}_{B_l}Z(l^2+\Phi(l))$。先取固定小 $\lambda$，再缩小 $l$，使 $\Phi(l)$ 的系数至多 $\lambda^{3/2}/2$。几何迭代得 $\Phi(l)=O(l^{3/2})$，各常数在较小紧集上一致。

故右侧的绝对积分在同样圆盘上也为 $O(l^{3/2})$。局部截断后作二维对数势，梯度核为 $O(1/l)$，其导数为 $O(1/l^2)$。两点距离为 $\delta$ 时，在 $2\delta$ 内按缩小的环带求和得 $O(\sqrt\delta)$，外部按扩大的环带用导数界亦得 $O(\sqrt\delta)$。余下的调和部分在更小盘内光滑。因此局部有一致 $C^{1,1/2}$ 界，再用内部 Schauder 估计逐阶提高。每个严格内圆盘上，参数 Cauchy 公式结合这些界给出任意固定阶空间导数的局部一致收敛。

## 7. 验证边界

[RotationEnergyExample](../LeanSmallProblems/BlackHoles/RotationEnergyExample.lean) 把源项比较和逐阶乘积假设接到双电荷算例。其 `eighth` 给出 $|t|\le10^{-7}$ 时的八阶误差界。五个新增模块共 34 条公开定理，Lean MCP 核查主要结论，逐项公理检查仅有 propext、Classical.choice、Quot.sound。全仓构建通过，另有原 Erdős #677 警告。未作数值枚举。

Lean 核对了抽象比较、若干代数恒等式、背景常数、标量级数与条件误差界。把具体方程及几何边界条件接到这些定理，特别是 §3–5 的完整投影和逐项范数估计以及 §6.2 的极限与正则性，仍是纸笔论证。本稿不主张优先权。

归一化场在视界和轴上连续并保留逐项的零值条件。现有界没有控制把 $e,b,w$ 除以消失因子后在端点的全部导数。因此还不能把同一个数当成原加权 Hölder 空间的半径，也未由此证明整个区间的四维黑洞重建或唯一性。
