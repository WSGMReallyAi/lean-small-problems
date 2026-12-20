# 任意阶慢旋转与小角动量解析分支

这是[一阶慢旋转](slow-rotation.md)的后续研究。下面是待独立复核的证明稿。研究对象为四维、渐近平坦、定常轴对称、无轴子理论，有限个纯电荷，允许为零、相等或带符号。固定正权重 $p_i$（总和一）、无穷远标量值、各电荷 $e_i$ 和非极端视界在 Weyl 轴上的长度 $h>0$。沿分支固定的是轴段长度，ADM 质量一般会变。

**后续进展。** [任意阶慢旋转级数的收敛性](rotation-convergence.md) 补全了第 2 至 5 节约化边值问题的收敛证明，给出截断误差及 Lean 验证范围。第 6 节的时空重建仍需单独复核。

**候选结论。** 在这些参数固定时，下面的约化场方程在静态解附近有局部唯一、关于总角动量 J 实解析的解。每个 Taylor 系数只涉及有限个角向模式。可以先用低阶系数生成源，再解同一个静态线性化问题。第 6 节给出重建外部度规和检查视界的办法。没有给出收敛半径的数值下界、任意大自旋或极端极限的结论，也没有证明整个时空的全局因果结构。

**证明层次。**

| 内容 | 状态 |
|---|---|
| 约化后各角向模式的零核，含单极、偶极；统一幂权屏障；Kerr 二阶源项检验 | [RotationModes.lean](../LeanSmallProblems/BlackHoles/RotationModes.lean) 已证 |
| 从解析性、单位减紧算子型导数及零核推出局部解析解和唯一性 | [RotationBranch.lean](../LeanSmallProblems/BlackHoles/RotationBranch.lean) 已证抽象条件定理 |
| 多场非线性约化，具体函数空间的映射性质、椭圆估计、投影和重建 | 本文纸笔推导，尚未形式化或独立复核 |

## 1. 为什么有研究价值

[Horne–Horowitz §4](https://arxiv.org/abs/hep-th/9203083) 有任意膨胀子耦合的一阶旋转解。[Yazadjiev §3](https://arxiv.org/abs/1009.2442) 给出轴向约化及一定耦合范围内的唯一性方法。[Herdeiro、Radu、dos Santos Costa Filho](https://arxiv.org/abs/2506.15798) 用数值方法研究一般耦合的旋转黑洞，并指出纯电单膨胀子理论中已知的两种闭式情形为 $\gamma=0,\sqrt3$。另有 [Weinstein](https://arxiv.org/abs/gr-qc/9412036) 关于 Einstein–Maxwell 调和映射的先例。

这里的可检验推进是同时处理任意多电荷、任意阶和局部收敛。单个等大带电组占权重 $P\in(0,1)$ 时，取 $\gamma^2=(1-P)/P$，两组标量为 $2\gamma\varphi,-2\varphi/\gamma$，有效电磁场为 $\sqrt P F$，即得到任意正实耦合的单膨胀子理论。此时无电荷组的规范场取零。这给出与已知数值工作的直接比较对象。这里不依赖整个靶空间处处非正曲率。

## 2. 把静态解放在固定区域内

作用量及 $e_i^2=q_i(h+q_i)$、$q_i\ge0$ 沿用[上一节工作](slow-rotation.md)。设

$$
r=\tfrac h2(1+\cosh s),\quad y=\cos\theta,\quad
\Delta=r(r-h),\quad S=1-y^2,\quad
\rho=\sqrt{\Delta S},\quad z=(r-h/2)y .
$$

$s\ge0$，$dr/ds=\sqrt\Delta$。Weyl 轴上 $s=0$ 是视界，$y=\pm1$ 是两段旋转轴。约化方程以轴向 Killing 场 $\eta=\partial_\phi$ 为基准，$X=g_{\phi\phi}$。取 $d\psi_i=i_\eta F_i$、$d\chi_i=-i_\eta(e^{-\sigma_i}\star F_i)$。选取取向，使静态 $\chi_i=e_i y$。扭转一形式 $Q=\star(\eta^\flat\wedge d\eta^\flat)$ 写为

$$Q=dY-4\sum_i p_i\psi_i\,d\chi_i.$$

因为 $dQ=-4\sum p_i d\psi_i\wedge d\chi_i$，这与 Yazadjiev 式 (12)–(15) 的对称势只差符号约定及全微分。用 $u_i=\log X-\sigma_i$，$\bar u=\sum p_i u_i=\log X$。轴向约化的靶度规为

$$
G=\tfrac14\sum_i p_i\,du_i^2+
\sum_i p_i\left(e^{-u_i}d\chi_i^2+e^{u_i-2\bar u}d\psi_i^2\right)
+\tfrac14 e^{-2\bar u}Q^2.
$$

这是对该文式 (24)–(25) 的多场推广。标量项加上 $d\log X$ 的平方恰为第一项，电磁场分别按 $p_i$ 加权，混合 Ricci 方程给出上面的共用扭转形式。作用量密度为 $\Delta G_{rr}+S G_{yy}$，测度 $dr\,dy$，这里下标代表拉回。等价地使用 $\sinh s\,ds\,dy$，略去常数，令 $|df|^2=f_s^2+S f_y^2$。变分取在区域内部，静态轴奇异项无需积分到轴上。

定义对角变量和归一化势

$$
A_i=(r+q_i)^2,\quad u_i=\log(S A_i)+v_i,\quad
L_0=\prod_i A_i^{p_i},\quad L=L_0e^{\bar v},\quad X=S L,\quad
\bar v=\sum_i p_i v_i ,
$$

$$
\chi_i=e_i y+S c_i,\qquad \psi_i=S b_i,\qquad
Y=2J(3y-y^3)+S^2 d .
$$

两轴的电势差确定电荷，$\psi_i$ 两端为零，无磁单极。$Y$ 的轴值为 $\pm4J$，下文以无穷远拖曳项核对 J。静态点 $J=0$ 时所有新未知量为零。

为便于复算，记

$$
a_i=A_i^{-1}e^{-v_i},\quad m_i=A_i e^{v_i}L^{-2},\quad g=L^{-2},
\qquad E_i=e_i+S c_{i,y}-2y c_i,\quad B_i=S b_{i,y}-2y b_i ,
$$

$$
H=d_s-4\sum p_i b_i c_{i,s},\qquad
N=6J+S d_y-4y d-4\sum p_i b_i E_i .
$$

此时 $Q_s=S^2 H$，$Q_y=S N$。设 $\mathcal D f=\partial_s f+\coth s\, f$，
$\mathcal L_j f=\mathcal D f_s+S f_{yy}-j y f_y$，它是 $\mathbb H^2\times\mathbb S^j$ 上的径向及绕轴不变拉普拉斯算子。置 $M_i=m_i(S b_{i,s}^2+B_i^2)$。直接变分并用扭转方程消去电势方程中的散度，得到

$$
\begin{aligned}
\mathcal L_2 v_i={}&-2a_i(S c_{i,s}^2+E_i^2)+2 A_i^{-1}e_i^2+
  2M_i-4\sum_j p_j M_j-g(S^2H^2+S N^2),\\
\mathcal L_4 c_i-2c_i+(\log a_i)_s c_{i,s}+(\log a_i)_y E_i
 ={}& (g/a_i)(S b_{i,s}H+B_i N),\\
\mathcal L_4 b_i-2b_i+(\log m_i)_s b_{i,s}+(\log m_i)_y B_i
 ={}&-(g/m_i)(S c_{i,s}H+E_i N),\\
\mathcal D(g H)+\partial_y(g N)={}&0 .
\end{aligned}
$$

比较静态项时用 $\mathcal L_2\log(S A_i)=-2e_i^2/A_i$。末行除以 g 后为

$$
\mathcal L_6 d-4d+(\log g)_s H+(\log g)_y N
-4\sum_i p_i\left[b_i(\mathcal L_4 c_i-2c_i)+b_{i,s} c_{i,s}+b_{i,y}E_i\right]=0 .
$$

这样写避免在轴上逐项除 S。保留 J 的一次项，取 $b_i$ 与 y 无关、$v_i=c_i=d=0$，即得上轮的一阶磁势方程和拖曳源。这里 $b_i$ 含 J，上轮用的是单位 J 的系数。

## 3. 每一阶共用的线性化没有零模

本节 $a_i,m_i,g$ 均取静态值，撇号为 r 导数。在线性齐次问题中固定 J，不变动轴上的边界数据。用 Legendre 多项式 $P_\ell(y)$，记 $k=\ell(\ell+1)$。依次用 $P_\ell,P_\ell',P_\ell',P_\ell''$ 展开 $v_i,c_i,b_i,d$（多项式上的撇号为 y 导数）。这些分别是球维数 2、4、4、6 的绕轴不变正交基，可由 Legendre 方程求导及权 $1,S,S,S^2$ 下多项式稠密性看出。投影用

$$
(SP_\ell')'=-kP_\ell,\qquad
(S^2P_\ell'')'=-(k-2)SP_\ell'.
$$

边界项由光滑性及 S 的零点消失。跨基底的微分亦可在投影积分中分部积分，不要求高阶导数的逐项级数收敛。

### 偶扇区

每个场单独处理，省略下标，记 $u,c$ 为模式系数。方程为

$$
(\Delta u')'=(k+2ae^2)u+4a e k c,\qquad
(\Delta a c')'=a(kc+eu).
$$

$k=0$ 时只有第一式，右边为 $2ae^2 u$。若 $\ell\ge1$，则

$$
\begin{aligned}
(\Delta u u'+4k\Delta a c c')'={}&
\Delta(u')^2+4k\Delta a(c')^2\\
&+(k-2ae^2)u^2+4a(kc+eu)^2.
\end{aligned}
$$

关键在 $ae^2=q(h+q)/(r+q)^2<1$，因此 $k-2ae^2>0$，对任意电荷大小都成立。单极用 $(\Delta u u')'=\Delta(u')^2+2ae^2 u^2$，无电荷时用无穷远衰减排除常数。

### 奇扇区

令 $T=(k-2)d+4\sum_i p_i e_i b_i$。有

$$
(\Delta m_i b_i')'=k m_i b_i+g e_i T,\qquad
(\Delta g d')'=g T\quad(\ell\ge2).
$$

$\ell=1$ 时没有 d，置 $d=0$ 并删去第二式。相应恒等式为

$$
\begin{aligned}
\left(4\sum_i p_i\Delta m_i b_i b_i'+(k-2)\Delta g d d'\right)' =
4\sum_i p_i m_i\left(\Delta (b_i')^2+k b_i^2\right)
+(k-2)\Delta g(d')^2+g T^2 .
\end{aligned}
$$

对第 4 节的解空间，$s=0$ 时各径向 s 导数为 $O(s)$，$r\to\infty$ 时未知量和 s 导数为 $O(r^{-\delta})$，$\delta>1/2$。因 $\Delta\partial_r=\sqrt\Delta\,\partial_s$，所有左边括号在两端都趋于零。故括号恒零，开区间中各平方项为零，逐模式排除了核。代码 `zero_energy`、`background`、`monopole`、`even_mode`、`odd_mode` 从这些径向方程及端点条件出发。

## 4. 控制所有模式的逆算子（纸笔）

逐模式唯一性本身不足以证明级数收敛。以下直接在乘积流形上取得有界逆，避免估计逐阶分母。

**空间。** 固定 $0<\alpha<1$、一个足够大的有限整数 $m$（例如 16）及 $\delta=8/15$。$C^{j,\alpha}_\delta$ 使用乘以 $r^\delta$ 后的统一局部 Hölder 范数，取乘积流形固定小半径的正规坐标球，限制到 $\mathbb H^2$ 径向、球上绕轴不变的闭子空间。令 $\mathcal X$ 为各未知量 $C^{m+2,\alpha}_\delta$ 的有限乘积，$\mathcal Y$ 为相同分量的 $C^{m,\alpha}_\delta$。视界是双曲平面的原点，没有在 $s=0$ 额外指定 Dirichlet 值。变量采用各自行对应的球维数。

**不同球维数间的估计。** 对只依赖极角的函数，任意上述有限球维数之间同阶范数等价。远离极点这是坐标换元。极点附近用正规坐标 $x$，$\theta=|x|$ 或 $\pi-|x|$。沿直径限制得到偶函数 $f(t)$。反向的径向延拓 $f(|x|)$ 在相同 Hölder 阶有界。具体地，对每个横向变量导数先沿直径取偶 Taylor 多项式，$t^{2j}$ 延拓成 $|x|^{2j}$。减去多项式后，余项的第 i 阶径向导数为 $O(|x|^{k+\alpha-i})$，k 为剩余可用阶。笛卡尔第 k 阶导数是这些径向导数乘 $|x|^{i-k}$ 及光滑方向因子的和。比较两点时，间距至少为较大半径一半则直接用余项界，否则用半径可比和方向差界。横向变量的 Hölder 差可对差函数使用低一阶 Taylor 积分余式，系数由最高阶导数的横向差控制。故该延拓也适用于带双曲平面参数的混合范数。

特别地，$\partial_y$ 损失至多两阶，因极点附近它是光滑偶因子乘 $\partial_t/t$，而 $f'(t)/t=\int_0^1 f''(\xi t)\,d\xi$。$S\partial_y=-\sin\theta\,\partial_\theta$ 只损失一阶。$\mathcal D$ 与径向导数组合用双曲平面的拉普拉斯和梯度内积解释，不能把 $\coth s$ 单独视为光滑系数。

**非线性映射。** 把第 2 节四行移至左端，末行用展开式，得 $\mathcal F:\mathbb R\times\mathcal X\to\mathcal Y$。角导数均在上述损失范围内，径向一阶项均成对出现。$a_i,m_i,g$ 分别有 $r^{-2},r^{-2},r^{-4}$ 的衰减，$g/a_i,g/m_i$ 都有 $r^{-2}$ 衰减。对数导数直接拆为静态系数和 v 导数。常数 $6J$ 在末行的 $\partial_y N$ 下消失，在其他项中均乘衰减因子。用 Hölder 乘法估计和指数幂级数可知 $\mathcal F$ 在零点附近实解析，$\mathcal F(0,0)=0$。

**对角逆。** 线性化 $\mathcal A=\mathcal F_{\mathcal X}(0,0)$ 中将各行按 $v,c,b,d$ 排列，把下列算子取为对角部分

$$
\mathcal P=\mathcal L_j+(\log w)_s\partial_s-V,\qquad
(j,w,V)=(2,1,2a_i e_i^2),\ (4,a_i,2),\ (4,m_i,2),\ (6,g,4).
$$

系数均取静态值。令 $\beta=(\log w)'$，后三行满足 $r\beta\ge-4$，因为 $r(\log g)'=-4\sum p_i r/(r+q_i)$。对 $W=r^{-\delta}$，

$$
\frac{\mathcal P W}{W}=
\delta(\delta-1)-\delta^2 h/r-\delta(1-h/r) r\beta-V\le-1/10 .
$$

第一行用 $\beta=0,V\ge0$，其余用 $V\ge2$。这给出一个与模式数无关的共同屏障。`barrier_deriv`、`drift_bound`、`barrier_bound` 已检验该估计。

在双曲半径 R 球乘整个球面上以外边界零值解 $\mathcal P f=F$。经典椭圆 Dirichlet 理论适用，系数光滑且 $V\ge0$，由唯一性解保留对称性。最大值原理用 $\pm10\|r^\delta F\|_\infty W$ 给出与 R 无关的点态界。固定半径球上的内 Schauder 估计给出相同权的高阶界，因为正规坐标下几何和漂移系数一致有界、权在球内可比且对数导数一致有界。在距外边界至少一单位的区域取估计，逐紧集抽子列并让 R 趋于无穷。较低 Hölder 指数下的局部收敛与原半范数界给出所需全局解。齐次解因在无穷远一致趋零，由最大值原理为零。故各对角块有界可逆。

**从三角部分到全系统。** 保留 $v\to c$ 的 $-e_i\partial_y v_i$ 及 $b\to d$ 的 $-4\sum p_i e_i\partial_y b_i$。它们是有界的下三角项，不必假定紧性。连同对角部分得到可逐行求逆的 $\mathcal T$。其余项为 $c\to v$ 的 $4a_i e_i(S c_{i,y}-2y c_i)$，和 b 行中的

$$
(g/m_i)e_i\left(Sd_y-4yd-4\sum p_j e_j b_j\right).
$$

它们至多损失一阶，静态系数及其导数在尾部衰减。截断至紧集时由多余一阶的 Hölder 嵌入得到紧性，截断误差在算子范数下趋零。因此 $\mathcal A-\mathcal T$ 紧。第 3 节给出 $\ker\mathcal A=0$，Fredholm 择一定理给出有界逆。这里没有从每个有限模式可逆直接跳到无限维可逆。

## 5. 收敛与逐阶算法

给增广映射
$$
\mathcal B(J,U)=(J,\mathcal T^{-1}\mathcal F(J,U)).
$$
由第 4 节，$D\mathcal B(0,0)=I-K$，其中 K 是紧算子（J 的导数只多一个有限秩项）。若 $Kx=x$，先由首分量得到 $\delta J=0$，再用第 3 节得到 $\delta U=0$。`RotationBranch.fredholm`、`local_solve`、`branch` 证明在上述假设下有解析局部逆，代入 $(J,0)$ 得到唯一的小解 $U(J)$。因此若第 2–4 节的具体识别成立，则在某个 $|J|<\epsilon(h,p,e)$ 内 Taylor 展开在 $\mathcal X$ 中收敛。这里只固定一个有限 m，未用对所有 m 一致的半径。

写 $U(J)=\sum_{n\ge1}J^n U_n$。可操作的递推是

$$
\mathcal A U_n=-[J^n]\,\mathcal F\!\left(J,\sum_{j=1}^{n-1}J^jU_j\right).
$$

右边只用已知项，包括 $n=1$ 的直接旋转源。可用普通幂级数乘法和指数递推 $n[\exp v]_n=\sum_{j=1}^n j v_j[\exp v]_{n-j}$。每阶右侧是 y 的有限多项式，因为已经消去了除 S 的奇异项。第 3 节按同一 $\ell$ 成闭块，源中没有的模式由零核消失，故每阶只需求有限多个径向系统。存在性来自有界逆。$J\mapsto-J$ 时 $b,d$ 反号，$v,c$ 不变。局部唯一性保证相应的奇偶阶消失。赤道反射结合 $c,d$ 反号也保持方程，故 $v,b$ 关于 y 偶、$c,d$ 关于 y 奇。

**每阶的规模。** 更精确地，令负次数上界表示零多项式。第 n 阶满足
$$
\deg_y v_{i,n}\le n,\quad \deg_y c_{i,n},\deg_y b_{i,n}\le n-1,\quad
\deg_y d_n\le n-2 .
$$
用归纳法。在已知各阶赋予的次数界下，指数因子第 j 阶次数至多 j，$E_i,B_i$ 至多 j，$H,N$ 分别至多 $j-2,j-1$。$6J$ 也符合后一个界。径向导数保次数，$\partial_y$ 降一次，S 增两次，$\mathcal L_j$ 不增次数。逐项代入第 2 节，四行的源项分别满足上述四个次数界，特别是 $S^2H^2$ 和 $S N^2$ 都至多 n 次。基底 $P_\ell,P_\ell',P_\ell',P_\ell''$ 的次数依次为 $\ell,\ell-1,\ell-1,\ell-2$，故 $\ell>n$ 时整个块的源都为零。由零核完成归纳。结合反射性质，每阶只需 $\ell=n,n-2,\ldots$，偶阶解偶扇区，奇阶解奇扇区。这个上界不含场数，奇扇区单个径向块的维数仍随场数增长。

**独立的二阶核对。** 真空时 $q_i=0$，令 $a_{\rm K}=J/M$，Kerr 轴段长 $h=2\sqrt{M^2-a_{\rm K}^2}$。Boyer–Lindquist 半径为 $r+M-h/2$。从 $X/S=r_{\rm BL}^2+a_{\rm K}^2+2Mr_{\rm BL}a_{\rm K}^2S/(r_{\rm BL}^2+a_{\rm K}^2 y^2)$ 展开得到

$$
v_2=\frac4{h^2}\left(\frac2{hr}+\frac1{r^2}+\frac{hS}{r^3}\right).
$$

`kerr_second` 直接微分验证 $\partial_r(\Delta\partial_r v_2)+\partial_y(S\partial_y v_2)=-36 S/r^4$，恰好是扭转 $6J$ 的平方源。这是固定轴段的检验，若固定质量，坐标换元会不同。

## 6. 从约化势到时空的检查（纸笔，尤其需要复核）

### 拖曳与电势

写 $A^{(i)}=A_{\tau i}d\tau-\psi_i d\phi$。在开矩形中积分

$$
W_r=-gN,\quad W_y=\sqrt\Delta\,gH,\qquad
A_{\tau i,r}-W\psi_{i,r}=-a_i E_i,\quad
A_{\tau i,y}-W\psi_{i,y}=\sqrt\Delta\,a_i c_{i,s}.
$$

闭性分别是扭转方程和 c 方程，取无穷远常数为零。$N=6J+O(r^{-\delta})$，故 $W=2J/r^3+O(r^{-3-\delta})$，给出 $g_{\tau\phi}\sim-2J S/r$。$s=0$ 时 $W=W_H$ 及 $A_{\tau i}-W_H\psi_i$ 在视界为常数，取规范使后者为零。

### 轨道空间度规

记 $a_*=h/2$，$D_*=a_*^2(\sinh^2s+\sin^2\theta)$。度规为
$$
ds_{\rm spacetime}^2=-\frac{\Delta}{L}d\tau^2+
S L(d\phi-Wd\tau)^2+
\frac{e^{2\mu}}{X}(d\rho^2+dz^2).
$$

用 $G$ 的拉回和
$$
\mu_\rho=\rho(G_{\rho\rho}-G_{zz}),\qquad
\mu_z=2\rho G_{\rho z}
$$
积分，闭性由约化调和映射的应力恒等式给出。静态时 $e^{2\mu_0}=S L_0^2/D_*$，写 $f=\mu-\mu_0$。末项化为 $L_0 e^{2f-\bar v}(dr^2/\Delta+d\theta^2)$。下面给出端点相容性的局部检验。

用 $z+i\rho=a_*\cosh(s+i\theta)$，记 $\delta G$ 为拉回相对静态的差。有

$$
(\partial_s-i\partial_\theta)f=
\frac{i\sinh s\sin\theta}{\sinh(s+i\theta)}
(\delta G_{ss}-\delta G_{\theta\theta}-2i\delta G_{s\theta}).
$$

轴上 $\delta G_{\theta\theta}$ 中的 $\cot^2\theta$ 已消掉，$\delta G_{s\theta}$ 唯一可能的极点是 $\tfrac12\cot\theta\,\bar v_s$。这是因为 $u_i=\log S+\log A_i+v_i$，电磁势的 s 导数含 S，角向导数含 $\sin\theta$，扭转势带更多消零因子。故 $f_s=\bar v_s$ 在两轴成立。无穷远导数为 $O(r^{-\delta})$，积分常数可取 $f\to0$，从而两轴均有 $f=\bar v$，周长与半径之比趋于 $2\pi$。视界内部 $s=0$ 时右侧趋零，所以 $f=f_H$ 为常数。

**轴与视界相交处。** 以北端为例，令 $\zeta=s+i\theta$。把上式右边写成 $A(\zeta,\bar\zeta)/\zeta$。分子中的极点已被 $\sin\theta$ 约去，$\zeta/\sinh\zeta$ 正则，A 可由径向对称性延拓，且 $A=O(|\zeta|^2)$。由于 f 实且微分闭，
$$
\bar\zeta\,\partial_{\bar\zeta} A
=\zeta\,\partial_\zeta\bar A .
$$
取有限阶 Taylor 多项式，左边纯 $\bar\zeta^j$ 项的系数为 $j A_{0j}$，右边没有这种项，所以 $A_{0j}=0$，常数项也为零。等式在开象限成立足以比较多项式。故分子 Taylor 多项式可除以 $\zeta$，余项除后损失一阶，可用余项各导数的阶数逐项控制。南端改用 $\pi-\theta$。这排除了仅沿轴或仅沿视界检查可能遗漏的方向依赖。由反射对称，f 关于局部径向坐标为偶。在固定高阶的空间里保留足够多阶导数改用 $r-h$ 和轴旁的距离平方。

**视界正则性。** 令 $C_H=L_0(h)e^{f_H}$，用
$$
dv=d\tau+C_H\,dr/\Delta,\qquad
d\tilde\phi=d\phi+W_H C_H\,dr/\Delta .
$$
因 $L L_0 e^{2f-\bar v}=L_0^2 e^{2f}$ 在视界为 $C_H^2$，径向极点抵消，且 $W-W_H=O(r-h)$。电势径向项同理由视界规范消极点。横截面面积和表面引力为 $4\pi C_H$、$h/(2 C_H)$。此处论证外侧正则极限，未建立最大解析延拓。

**渐近阶。** $v_i$ 方程右侧一致为 $O(r^{-2})$。换成三维平直拉普拉斯，$r^2\Delta_{\mathbb R^3}v_i=\mathcal L_2 v_i+h\,\partial_r(r\partial_r v_i)$，故平直源为 $O(r^{-3-\delta})$。在内部作平滑截断后用 Newton 势，分近远区估计得 $v_i=c_i^\infty/r+O(r^{-1-\delta})$，其中 $c_i^\infty$ 为常数。由局部缩放的椭圆估计，s 与球面导数有相应控制。代回 f 的微分式即有 $f=O(1/r)$。这一步使最初用于构造解的较弱幂权与通常渐近平坦的度规衰减相容。

## 7. 证据边界与复核次序

- Lean MCP 诊断及主定理抽查通过，全仓 `lake build` 通过，原 Erdős #677 的警告保留。新增两模块 9+3 条公开定理逐条 `#print axioms`，仅有标准三公理，无新增公理、sorry 或 native_decide。未枚举。
- 优先复核第 2 节多场约化的系数和势的取向、第 4 节跨球维数的 Hölder 映射及紧性、第 6 节轴和视界角点的正则性。抽象解析定理没有在 Lean 内自动验证这些输入。固定轴段长不等于固定 ADM 质量，若换作固定质量还需控制参数依赖及换元。
- 检索覆盖多电荷、任意膨胀子耦合、旋转、调和映射、存在性、任意阶慢旋转及 Lean 等组合。已有静态族、单场一阶解、旋转数值解、调和映射及唯一性工作。暂未定位同一多场命题的完整证明或 Lean 实现，不能据此认定首创。
