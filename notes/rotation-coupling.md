# 多电荷旋转黑洞的耦合与闭式解

后续的[有限旋转 Kerr 分支](rotation-kerr-branch.md) 允许任意固定非极端背景自旋，给出了小电荷下的标量分布和全外部投影符号。

## 1. 三种自由度

电荷决定黑洞带多少电，耦合决定每种电磁场怎样影响标量场，角动量决定旋转。允许改变其中一项，并不自动放开另外两项。任意阶表示可以一直算下去，收敛意味着在一定范围内有真解，两者都不保证能写成有限公式。

| 问题 | 电荷 | 耦合 | 旋转及结论 |
|---|---|---|---|
| [此前的局部问题](rotation-convergence.md) | 任意有限个，固定后可很大 | 加权族，向量间有约束 | 小角动量下约化解收敛 |
| 本文 §3 | 任意有限个，独立且足够小 | 任意固定实矩阵，见下述作用量 | 小角动量下约化解联合解析 |
| 本文 §4 至 §5 | 满足平衡条件 | 同上 | 整个非极端区间的 Kerr–Newman 嵌入 |
| 完整目标 | 任意独立取值 | 同上 | 有限旋转的通用闭式解，仍未解决 |

**核心判据。** 第 i 个规范场的电荷为 $Q_i$，耦合向量为 $\boldsymbol\alpha_i$。定义
$$
\mathbf B(Q)=\sum_i Q_i^2\boldsymbol\alpha_i .
$$
它同时决定两个结果。若 $\mathbf B=0$，可保持标量为常数，直接写出有限旋转解。若 $\mathbf B\ne0$，小电荷分支的标量场在二阶就会变化。单纯把某个电荷反号不会改变这个判据。

例如，一个标量、两种耦合 $+1,-1$，平衡恰好要求 $|Q_1|=|Q_2|$。如果两个耦合都为 $+1$，只有全零电荷能平衡。如果耦合全为零，电荷完全独立，有限旋转解直接成立。平衡条件限制的是常标量做法，对变标量闭式解没有给出不可能性定理。

## 2. 什么叫任意耦合

取四维、无轴子、无势能的 Einstein–Maxwell–多标量理论。规范场和标量场各有任意有限个，记为 $n$ 和 $k$，在无穷远把标量值平移到零并规范化各电磁场。选定电荷的符号约定与[前文](rotation-orders.md)一致。取
$$
\mathcal L=\mathcal R-\tfrac12|\partial\boldsymbol\sigma|^2
-\sum_i e^{-\boldsymbol\alpha_i\cdot\boldsymbol\sigma} F_i^{\,2},
\qquad \boldsymbol\alpha_i\in\mathbb R^k.
$$
耦合矩阵的每个实数元素均可指定。没有放开到任意场依赖函数、非对角规范动能、磁单极或含轴子的理论。通常单场记号 $-2|\partial\varphi|^2-e^{-2\gamma\varphi}F^2$ 对应 $\sigma=2\varphi,\alpha=\gamma$。

[旧加权理论](slow-rotation.md)在 $\sum_i p_i\sigma_i=0$ 的子空间上用内积 $\langle u,v\rangle=\sum_i p_i u_i v_i$，正权重总和一。改用正交归一坐标并把 $F_i$ 乘 $\sqrt{p_i}$ 后，耦合向量是取值泛函的代表元
$$
(\boldsymbol\alpha_i)_j=\frac{\delta_{ij}}{p_i}-1,\qquad
\langle\boldsymbol\alpha_i,\boldsymbol\alpha_j\rangle=
\frac{\delta_{ij}}{p_i}-1.
$$
因而任意两个不同向量的内积固定为 $-1$。单个带电组的权重 P 可以给出任意 $\gamma^2=1/P-1$，这和同时任意选择多个耦合向量有区别。若沿用旧电荷 $e_i$，则 $Q_i=\sqrt{p_i}e_i$，于是
$$
B_j=e_j^2-\sum_i p_i e_i^2 .
$$
所以旧族中常标量平衡恰好要求所有 $|e_i|$ 相等，包括全零情形。上述加权恒等式已在 [RotationBalance](../LeanSmallProblems/BlackHoles/RotationBalance.lean) 证明。

## 3. 任意固定耦合矩阵的局部分支

### 3.1 约化方程

固定非极端轴段长 $h>0$，用 $r=\tfrac h2(1+\cosh s)$，$y=\cos\theta$，$S=1-y^2$，$\Delta=r(r-h)$。取 $X=g_{\phi\phi}=S L$，设
$$
L=r^2e^x,\quad
\chi_i=Q_i y+S c_i,\quad \psi_i=S b_i,\quad
Y=2J(3y-y^3)+S^2 d .
$$
采用前文的轴向势约定。令 $u=\log X$，$\mathcal Q=dY-4\sum_i\psi_i\,d\chi_i$。相应靶度规为
$$
G=\tfrac14(du^2+|d\boldsymbol\sigma|^2)
+\sum_i e^{-u}\left(e^{\boldsymbol\alpha_i\cdot\boldsymbol\sigma}d\chi_i^2+
e^{-\boldsymbol\alpha_i\cdot\boldsymbol\sigma}d\psi_i^2\right)
+\tfrac14e^{-2u}\mathcal Q^2.
$$
电势是对偶势，故其指数与磁势相反。本文的局部定理从这个约化问题起算。用 $dr\,dy$ 和梯度内积 $\Delta f_r g_r+S f_y g_y$ 变分。记
$$
\begin{aligned}
E_i&=\chi_{i,y},& B_i&=\psi_{i,y},&
H&=d_r-4\sum_i b_i c_{i,r},\\
N&=6J+S d_y-4yd-4\sum_i b_i E_i,&
w_i^\pm&=L^{-1}e^{\pm\boldsymbol\alpha_i\cdot\boldsymbol\sigma},&
g&=L^{-2}.
\end{aligned}
$$
此处 $H$ 用 r 导数，前文的 s 版本等于 $\sqrt\Delta H$。$B_i$ 是磁势导数，与粗体 $\mathbf B$ 不同。定义
$$
\mathcal E_i=w_i^+(S\Delta c_{i,r}^2+E_i^2),\quad
\mathcal M_i=w_i^-(S\Delta b_{i,r}^2+B_i^2),\quad
\mathcal L_2 f=\partial_r(\Delta f_r)+\partial_y(S f_y).
$$
由 $\mathcal L_2\log(Sr^2)=0$，引力和标量方程为
$$
\begin{aligned}
\mathcal L_2 x&=-2\sum_i(\mathcal E_i+\mathcal M_i)-g(S^2\Delta H^2+S N^2),\\
\mathcal L_2\boldsymbol\sigma&=2\sum_i\boldsymbol\alpha_i(\mathcal E_i-\mathcal M_i).
\end{aligned}
$$
扭转方程为 $\partial_r(\Delta g H)+\partial_y(g N)=0$。用它消去电势变分中的散度后，两个 Maxwell 方程为
$$
\begin{aligned}
\partial_r(\Delta w_i^+ c_{i,r})+\partial_y(w_i^+ E_i)
 &= g(S\Delta b_{i,r} H+B_i N),\\
\partial_r(\Delta w_i^- b_{i,r})+\partial_y(w_i^- B_i)
 &=-g(S\Delta c_{i,r} H+E_i N).
\end{aligned}
$$

### 3.2 线性化、收敛和统一半径

**定理。** 对每个固定矩阵、固定 $h>0$、固定 $m\ge0$ 和 $0<\eta<1$，存在 $\epsilon>0$，使得 $\max(|J|,\max_i|Q_i|)<\epsilon$ 时，§3.1 在中性静态点附近有局部唯一的约化解，关于所有参数联合实解析。数值大小在固定单位下比较，也可先用 h 无量纲化。半径不要求对所有耦合强度、场数或 h 一致。

**证明。** 沿用[收敛证明 §2、§4.1](rotation-convergence.md)的圆柱偶函数空间 $E=C^{m+2,\eta}$、$A=C^{m,\eta}$，衰减权 $W=r^{-8/15}$。未知量是参数 $(J,Q)$ 及 $(x,\boldsymbol\sigma,c,b,d)/W$。残差首块输出参数，场方程先把电磁两行分别除以 $w_i^\pm$，扭转行除以 g，然后各行除 W。以 $\tau=\tanh(s/2)$，$\mathcal L_j=\mathcal L_2-(j-2)y\partial_y$，线性化的各对角块在除权前为
$$
\begin{array}{c|c}
x,\sigma_a & \mathcal L_2\\
c_i,b_i &\mathcal L_4-2-2\tau\partial_s\\
d &\mathcal L_6-4-4\tau\partial_s .
\end{array}
$$
其余线性块为零。电荷随参数一起在零点线性化，故 $E_i$ 的常数项为零。$6J$ 在扭转散度中被角导数消去，其余出现位置均乘一个零点消失的量。这解释了耦合矩阵为何从一阶导数中消失。

[RotationCoupling](../LeanSmallProblems/BlackHoles/RotationCoupling.lean) 中 `Data` 的 `lap` 是表中对应算子作用到物理场后再除 W，`val, rad, ang` 分别给出 $f/W,f_s/(\tau W),f_y/W$，`U, V` 为 $r^{-2}/W,r^{-4}/W$。`logJet` 对 $-x\pm\boldsymbol\alpha_i\cdot\boldsymbol\sigma$ 作同样的取值或求导。展开扭转行时要把 $c_i$ 的漂移项加回，并保留 $\partial_s\log(r^{-4})=-4\tau$ 乘 H 中乘积项产生的系数 16。这两项均出现在 `dEq` 中。

由前文的端点除法估计，这些都是有界的取值和导数算子。剩余系数属于 A。各对角块取前文 $(j,w,V)$ 分别为 $(2,1,0),(4,r^{-2},2),(6,r^{-4},4)$，有相同的屏障 $\mathcal P W/W\le-1/10$。前文有限域弱解、内部 Schauder 估计和穷竭证明直接给出有界逆。因此参数恒等块及这些有限个对角块的直积 T 是同构。本次不需要额外的紧性或耦合模式零核假设。

记总残差为 F。Lean 证明了 $F(0)=0$、F 解析以及 $DF(0)=T$。解析逆函数定理给出局部双侧逆，作用到 $((J,Q),0)$ 即得结论。再取 $z-T^{-1}F(z)$ 的 k 阶多线性系数 $P_k$，按前文 §6 选 $L_*>0$ 使 $\|P_k\|\le L_*^{k-1}$（$k\ge2$）且 $1/(4L_*)$ 小于展开邻域半径。令
$$
r_*=\frac1{6L_*(1+\|T^{-1}\|)}.
$$
对最大范数不超过一的任意参数方向 p，令 $(J,Q)=t p$。则 $r_*\|T^{-1}(p,0)\|\le 1/(6L_*)$。同一个有限和估计对每个方向成立。$|t|<r_*$ 时递推绝对收敛，和满足方程，且
$$
\|z(t)-z^{[N]}(t)\|
\le \frac1{4L_*}\left(\frac{|t|}{r_*}\right)^{N+1}.
$$
逆函数邻域如有必要可以再缩小。以上联合逆和沿任一方向的统一估计分别对应 `joint` 与 `uniform`。

### 3.3 最先出现的标量项

令 $(J,Q)=t(j,q)$。一阶场剖面全为零，原因是上面的对角块可逆，参数贡献已在轴值中单列。因此 $E_i=t q_i+O(t^2)$，磁势导数从二阶或更高阶开始。把标量方程取 $t^2$ 系数，
$$
\mathcal L_2\boldsymbol\sigma_2=2\mathbf B(q)/r^2,\qquad
\boxed{\boldsymbol\sigma(t)=-\frac{2t^2}{hr}\mathbf B(q)+O(t^3)} .
$$
右边的候选系数在视界正则、无穷远衰减，直接求导得到方程，唯一性来自标量对角块。`radial` 和 `response_zero` 核对了径向方程和零值条件。这里的展开沿联合小参数方向进行，不是固定大电荷时的自旋二阶展开。

## 4. 有限旋转的常标量解

若标量恒为零，四维标量方程要求 $\sum_i\boldsymbol\alpha_i F_i^2=0$。通常的渐近平坦纯电渐近条件下，正交标架中电场主项为径向 $Q_i/R^2$，磁场为 $O(R^{-3})$，因而 $F_i^2=-2Q_i^2/R^4+o(R^{-4})$。取首项即得 $\mathbf B(Q)=0$。此必要性甚至不要求内域各场成比例。

反过来，设 $\mathbf B(Q)=0$。记 $q^2=\sum_i Q_i^2$，给定 $M>0$ 与旋转参数 a，满足 $M^2>a^2+q^2$。取 $J=Ma$ 及
$$
\Sigma=R^2+a^2 y^2,\quad K=R^2+a^2,\quad
P=2MR-q^2,\quad \Delta=K-P,\quad D=K^2-a^2\Delta S .
$$
取标准 [Kerr–Newman 度规](https://arxiv.org/abs/1410.6626)，并令
$$
\begin{aligned}
ds^2&=-\frac{\Delta}{\Sigma}(d\tau-aS\,d\phi)^2+
\frac{S}{\Sigma}(K\,d\phi-a\,d\tau)^2+
\Sigma\left(\frac{dR^2}{\Delta}+d\theta^2\right),\\
A_i&=\frac{Q_i R}{\Sigma}(d\tau-a S\,d\phi),\qquad
\boldsymbol\sigma=0 .
\end{aligned}
$$
各 Maxwell 方程线性，各应力张量按 $Q_i^2$ 缩放，相加恰好重现总电荷平方为 $q^2$ 的应力。标量源逐点为公共电磁不变量乘 $\mathbf B(Q)$，所以也为零。全零电荷取真空 Kerr。这给出整个非极端参数范围内的一族显式解，使用了已知的 Einstein–Maxwell 解。

若一个开集内所有电荷都能任意独立变化且仍保持平衡，令第 i 个电荷分别加、减 t。对应两次源之和减去原源的两倍，恰为 $2t^2\boldsymbol\alpha_i$。故全部耦合向量都必须为零。这是 `axis` 的内容。它说明放开耦合后，要想覆盖一般独立电荷，必须允许标量随空间变化。

## 5. 两条路线的交点

为了在固定 h 下比较，令
$$
\begin{aligned}
h&=2\sqrt{M^2-a^2-q^2},&R&=r+M-h/2,\\
M^2&=\tfrac12\left(C+\sqrt{C^2+4J^2}\right),& C&=h^2/4+q^2,\qquad a=J/M .
\end{aligned}
$$
则 $\Delta=r(r-h)$，小参数时 $M$ 是解析的。对 §4 的解取
$$
\begin{aligned}
L&=D/\Sigma,& x&=\log(L/r^2),& \omega&=aP/D,\\
\chi_i&=Q_i y K/\Sigma,& c_i&=Q_i a^2 y/\Sigma,& b_i&=Q_i aR/\Sigma,\\
d&=2a^3 y(M\Sigma+q^2 R)/\Sigma^2 .
\end{aligned}
$$
这些公式在轴和视界上正则。外部 $P>0$，$D=K\Sigma+a^2SP>0$。$x,b_i,d,c_i$ 至少按 $r^{-1}$ 衰减。把各式写成 $1/r\in[0,1/h]$ 和 y 的函数，除去首个 $1/r$ 后分母在中性点附近有统一正下界，故在 §3 的加权空间中趋于零。

### 5.1 Maxwell 与扭转方程

令 $A_{0i}=Q_i R/\Sigma$，$\widetilde A_{0i}=-Q_i a y/\Sigma$。直接求导有
$$
\begin{aligned}
A_{0i,R}-\omega\psi_{i,R}&=-E_i/L,&
A_{0i,y}-\omega\psi_{i,y}&=\Delta c_{i,R}/L,\\
\widetilde A_{0i,R}+\omega\chi_{i,R}&=-B_i/L,&
\widetilde A_{0i,y}+\omega\chi_{i,y}&=\Delta b_{i,R}/L,\\
\omega_R&=-N/L^2,&\omega_y&=\Delta H/L^2 .
\end{aligned}
$$
每行取混合偏导的差，即得到 §3.1 的两个 Maxwell 方程和扭转方程。为便于对照 [RotationKerr](../LeanSmallProblems/BlackHoles/RotationKerr.lean)，其中 `Q` 表示 $q^2$，`F` 表示 $\Delta$，`Z` 表示 $\Sigma$。定义分子
$$
\begin{aligned}
U&=R^2-a^2 y^2,& E_*&=K U,& B_*&=-2a R y K,\\
C_*&=-2a^2 R y,&G_*&=-a U,& H_*&=-2a^3 P y,\\
N_*&=a(P D_R-2M D).
\end{aligned}
$$
$(E_i,B_i,c_{i,R},b_{i,R})=Q_i(E_*,B_*,C_*,G_*)/\Sigma^2$。前两行代入后，提取公共因子 $Q_i/(D\Sigma^2)$，括号内就是 `electric` 与 `magnetic`，零电荷也成立。扭转定义给出 $H=H_*/\Sigma^2,\ N=N_*/\Sigma^2$，通分到 $\Sigma^3$ 后由 `radial_twist`、`polar_twist` 验证。这两式尤其核对了 $Y$ 的 $2J(3y-y^3)$ 归一化。

### 5.2 引力方程及分支相等

$E_*^2+B_*^2=K^2\Sigma^2$，$C_*^2+G_*^2=a^2\Sigma^2$。由于 $\mathcal L_2\log r^2=2$，把 $x=\log D-\log\Sigma-2\log r$ 代回引力方程，乘 $D^2\Sigma^2$ 后恰为
$$
\begin{aligned}
0={}&\Sigma^2\mathcal N(D)-D^2\mathcal N(\Sigma)-2D^2\Sigma^2\\
&+2q^2(K^2+S\Delta a^2)D\Sigma+S(S\Delta H_*^2+N_*^2),\\
\mathcal N(f)={}&f\mathcal L_2 f-\Delta f_R^2-S f_y^2 .
\end{aligned}
$$
`energies` 与 `gravity` 证明这些多项式恒等式。标量方程各源均有因子 $Q_i^2$，故由平衡消去。于是显式解确实满足同一约化问题。固定 h、取足够小的平衡电荷及角动量，§3 的局部唯一性保证显式解与解析递推的和一致。这个论证不能推出同一 Taylor 级数收敛到整个非极端区间。

## 6. 验证范围

- [RotationCoupling](../LeanSmallProblems/BlackHoles/RotationCoupling.lean) 证明抽象有界导数算子下的非线性残差、解析性、静态值、对角线性化、条件联合逆和统一收敛估计。具体 Hölder 空间与对角同构用前文纸笔估计。
- [RotationBalance](../LeanSmallProblems/BlackHoles/RotationBalance.lean) 证明平衡代数、加权族约束、二阶径向公式及其消失条件。[RotationKerr](../LeanSmallProblems/BlackHoles/RotationKerr.lean) 验证通分后的代数恒等式。坐标变换、取导并化简到这些恒等式、四维方程约化、渐近必要性及应用局部唯一性是纸笔推导。
- Lean MCP 检查主要定理，全仓构建通过。三模块分别有 5、10、7 条公开定理，公理检查只出现 propext、Classical.choice、Quot.sound。未枚举。未进行独立复核或首创性认定。
- 尚待解决的是不平衡电荷下变标量时空的完整重建、向更大旋转的延拓和通用闭式表达。Kerr–Newman 路线在此提供了可精确比对的特例。
