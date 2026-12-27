# 任意光滑正单标量势的缺失质量临界可和性

**后续进展。** [树形反例与临界指数反求](rotation-tree.md) 给出 §19 计数问题的反例，并能预设一段范围内的临界指数和临界处的收敛性。

## 1. 主结论与前提

固定 $D\ge4$、静态球对称渐近平坦外区、单实标量、非零通量及无穷远标量值，光滑正有效势 $\phi$ 不设导数增长限制。取 $V=2\sqrt\phi$，以 $V(0)=1$ 为质量单位。研究质量下确界 $w_*$ 以上没有光滑正面积非极端解的质量。允许再加入光滑极端解。

**分析定理。** 在[约束重建](rotation-floor.md)与[两侧排序](rotation-stair.md)的输入下，除去有限例外，每侧按重建标量端点 $e_i$ 递增、质量 $m_i$ 递减排列。对任意这样的无限列及任取子列重新编号，有
$$
 \boxed{\displaystyle\sum_i \exp(e_i/2)\sqrt{m_i-m_{i+1}}<\infty .}  \tag{1}
$$
[整组稿 §§9–11](rotation-packing.md) 的同一个光滑正势给出全部 $b>1/2$ 时距离权重 $\exp(b e_i)$ 下的真实发散。因此在上述模型和分析前提下，非负普适距离指数恰为 $[0,1/2]$。

关键新估计把局部端点高度与其前后一段累计损失联系起来。对 $\tau_i\ge1$ 且相对高度差 $d_i$ 很小的端点，取辅助核的衰减指数 $b=1/16$（与上段的距离权指数分开），有
$$
 \sqrt{d_i}\le C\int_{-1}^{\infty}\exp(-bt) f(\tau_i+t)\,dt .     \tag{2}
$$
右侧使用整条共同极限轨道。近端点的比较另获得一个 $\sqrt{d_i}$ 因子。这两步一起消去[射击稿](rotation-shoot.md)的长段常数退化和短段对数损失。

**另一个推论。** §§16–19 另用三个端点比较，推出从任一充分靠后的起点 $k$ 往后，除至多一次跳跃，所有质量间距的总长至多为 $Cw_*\exp(-\tau_k)$。这里 $\tau_k\ge e_k$ 是极限轨道的公共参数。对固定任意 $p>0$，公共参数间距至少 $e^{-a\tau_i}$ 的部分已得无权 $p$ 次幂可和，其中 $0<a<p$ 任取。

本文是待复核的分析证明。Lean 验证分解式、比较与求和等环节。场方程到真实缺失的重建和连续论证没有全部形式化。无权间距 $0<p<1/2$ 的完整分类 及一般旋转问题仍开放。

## 2. 数学输入与适用边界

沿用[射击稿 §§1–3](rotation-shoot.md)，$T$ 是该稿的标量距离，$H$ 是面积半径的 $D-3$ 次幂。每侧分别反射到正射线，$\mathcal E(H_i)=m_i$，$2H_i=V(e_i)$，$H_i$ 严格下降。$H_\infty>0$ 时 (1) 已由[整组稿 §6](rotation-packing.md)证明。以下 $H_\infty=0$。零参数各支及其共同极限为
$$
 w_i^2+q_i^2=U^2+P^2=V^2,\quad
 (w_i)_T=-q_i/2,\quad U_T=-P/2 ,
$$
$w_i(0)=m_i,\ w_i(e_i)=V(e_i),\ U(0)=w_*$。记录低值性质给出 $V(T)>V(e_i)$ 于 $T<e_i$。开段上 $q_i>0$，所有有限位置 $U,P>0$。置
$$
 v=P/U,\quad \alpha=(1+v^2)^{-1},\quad\beta=1-\alpha,
 \quad \tau=\log(Bw_*/U),\quad F=\tau-T .
$$
$B(0)=1,\ (\log B)_T=1/(2v)$。点表示对 $\tau$ 求导。由[临界权稿 §3](rotation-chord.md)，
$$
 \dot T=2\alpha v,\qquad -\dot{\log U}=\beta,\qquad
 f=\dot F=\alpha(v-1)^2,\qquad |\beta-1/2|\le\sqrt{f/2}.
$$
写 $\tau_i=\tau(e_i),\ d_i=V(e_i)/U(e_i)-1$。因 $e_i\to\infty,\ \dot T\le1$，公共参数覆盖整个正半轴。在 $T\le e_i$，
$$
 0<w_i/U-1\le d_i\exp(\tau-\tau_i).
$$
任意后支 $j>i$，令 $G_{ij}=(V(e_i)-w_j(e_i))/U(e_i)$。由割线比较，
$$
 \exp(e_i/2)\sqrt{m_i-m_j}\le
 \exp(-F(\tau_i)/2)\sqrt{w_* G_{ij}},\qquad 0<G_{ij}\le d_i.    \tag{3}
$$

**真实缺失的两项输入。** 一是上述约束等号给出的面积重置，二是所有 $0<h<m_i$ 的正向射击均先退出。后者见[整组稿 §2](rotation-packing.md)的首次事件连通性。光滑常值截断候选一般缺少这些条件。

## 3. 只计算会使射击显著变慢的区域

设 $\tau_i\ge1$，$0<d=d_i\le d_0$，$d_0$ 为充分小的绝对常数。局部以 $U(e_i)$ 为单位归一化全部速度和 $V$，中心移至 $e_i$。取 $0<L\le1/100$，
$$
 A_L=\int_{-2L}^{L} f(\tau_i+t)\,dt .
$$
令 $\omega_d(v)$ 在 $v\le4\sqrt d$ 为一，在 $v\ge5\sqrt d$ 为零，中间线性。定义
$$
 \nu_L=\int_{\tau_i-2L}^{\tau_i+L}\omega_d(v)\dot T\,d\tau
 \le C\sqrt d\, A_L .                                        \tag{4}
$$
因为在支撑上 $f$ 有绝对正下界且 $\dot T\le10\sqrt d$。以下假设 $A_L\le\epsilon L$，$\epsilon$ 充分小。

**精细入口估计。** 在中心之前取标量截面 $T_0$，写 $E=w_i-W$，$W=\sqrt{u^2-k^2},\ u=2B_{h,y},\ k=h B_h,\ p=B_h T_y$ 为非极端射击量。令
$$
 X=E(T_0)+L k(T_0)^2 .
$$
只要 $X/L$ 和 $\nu_L/\sqrt X$ 足够小且 $X>0$，有
$$
 c X\le E(e_i)\le C X,\qquad L k(e_i)^2\le C X .               \tag{5}
$$
这里和下文 $c,C$ 可在不同公式中取不同正常数。

核对[射击稿 §§4–5](rotation-shoot.md)的两处修改。选前截面时要同时控制 $\omega_d$ 和旧的 $\omega$（在 $v\le9/10$ 为一，在 $v\ge19/20$ 为零）。在原证明的左区间上，对这两个权分别除以各自在窗口内的标量积分后相加，零积分的项略去。取从 $-7L/4$ 开始的该和减 $8/L$ 的原函数最大点，得到 $T_0-e_i\in[-7L/4,-5L/4]$，每个前缀的两种平均值均至多为相应总积分的 $8/L$ 倍。

## 4. 精细入口与短间距定理

前缀中 $v\ge9/10$ 至少占一半，照旧有
$$
 E(T)\ge c X(T-T_0)/L,\qquad p^2\ge w_i E.
$$
另一方面，在 $v\ge4\sqrt d$ 时，因为 $w_i/U\le1+d$，有 $q_i\ge P/2$，所以 $p\ge P/2$。这给出
$$
 \int_{T_0}^{e_i}\frac{dT}{p}
 \le C L+C\sqrt{\frac L X}
       \int_{T_0}^{e_i}\frac{\omega_d\,dT}{\sqrt{T-T_0}}
 \le C(L+\nu_L/\sqrt X).
$$
第一项用 $\dot T/P=2\alpha/U$，未要求 $v$ 处处远离零。如前先截到 $k=1/4$，积分上界使截断不发生。再积分[射击稿式 (6)](rotation-shoot.md) 的速度差方程即得 (5)。

**短间距的改进。** 若 $0<\tau_j-\tau_i\le L$，则
$$
 \boxed{\quad\sqrt{G_{ij}}\le C\nu_L\le C\sqrt d\, A_L .\quad} \tag{6}
$$
在[射击稿 §§6–9](rotation-shoot.md)中把 $g$ 换成 $L\omega_d/\nu_L$（零积分时取零）。在首次接触前，比较曲线 $Y$ 满足 $Y/U\le 1+2d$。确实，当 $1\le Y/U\le 2$，相对超额的导数至多为自身的 $5/2$ 倍，惩罚只会降低导数，见[临界权稿 §3](rotation-chord.md)。若降到一以下则不能向上穿回。因而在 $v\ge4\sqrt d$ 上，留在下方的射击有 $p\ge P/2$。正常部分的逆速度积分至多 $5L$，余下由同一反向间隙积分得 $C\nu_L/\rho$。于是原证明的常数次序不变，得 $\min(G_{ij},L)\le C\nu_L^2$。由 (4) 去掉截断。这里不加端点间任何计数假设。

## 5. 长距离问题的反设与归一化方程

证明存在绝对 $C,d_0>0$ 使 (2) 对 $\tau_i\ge1,\ 0<d_i\le d_0$ 成立。反设不成立，可取 $d=d_i\to0$ 的反例列，允许跨不同的势。令 $t=\tau-\tau_i$，以下省略 $f$ 的平移，
$$
 \int_{-1}^\infty e^{-bt} f(t)\,dt=o(\sqrt d),\quad
 x(t)=de^t,\qquad j(t)=\frac{f(t)}{\sqrt d\,e^{bt}},\quad
 \int_0^\infty j=o(1),\qquad b=1/16 .                        \tag{7}
$$
对任何固定 $C_*$，$0\le t\le\log(1/d)+C_*$ 上 $\int f=o(d^{1/2-b})$，$\int\sqrt f=o(1)$。不要求 $v$ 点态接近一。

用 $U(T)$ 作运动单位，非极端射击写为 $r=W/U,\ s=k/U$，令 $p_y=\sqrt{1+v^2-y^2}$ 表示壳内任意高度 $y$ 的归一化速度。特别地 $p_r=p/U$。在射击正向且尚未退出时，由径向系统得
$$
 \begin{aligned}
 \dot r&=\beta r-\alpha v p_r-a s^2,&
 a&=\frac{\alpha v p_r}{r(r+\sqrt{r^2+s^2})},\\
 \dot s&=(1+g)s,&
 g&=\alpha\left(\frac{v\sqrt{r^2+s^2}}{p_r}-1\right).
 \end{aligned}                                               \tag{8}
$$
在 $r\ge1$ 时 $g\ge0,\ 0\le a\le\beta/2$。若 $r$ 降到一以下，不可能再向上跨越一，因为在 $r=1$ 时 $\dot r=-a s^2<0$。定义退出后 $r=0$，按[射击稿 §3](rotation-shoot.md)在紧参数区间上连续。

## 6. 比较曲线和必须控制的比值

令辅助曲线为 $R=1+z$，初值 $z(0)=d-\kappa^2d^2/B(0)$，满足
$$
 \dot R=\beta R-\alpha v p_R-J .
$$
在首次 $p_R=0$ 前解此式。$J>0$ 将分两段选取。写 $D=R-r$。凡 $1\le r\le R$，
$$
 \dot D=c D+a s^2-J,\quad
 c=\beta+\frac{\alpha v(R+r)}{p_R+p_r},
 \qquad 1\le c\le 1+2R(1+g).                               \tag{9}
$$
仅需在终止于接触 $D=0$ 的留在下方的段上进行估计，因为该段必有 $r\ge1$。若 $D$ 在整个比较段非负，且在碰壳前取零，则可将 $r\ge1$ 的区间稍向右延长。

取 $\theta=1/32$，固定小量 $\sigma>0$，第一阶段到 $T_*=\log(\sigma/d)$。在此阶段令
$$
 \begin{aligned}
 \zeta&=B_0e^{-\theta t}+x^\theta,\qquad B=4+\zeta,\\
 \Delta&=2B\zeta(1+j)+|\beta-1/2|,\qquad
 K=\kappa x\exp\left(\int_0^t\Delta\right),\\
 J&=(\beta/2+\zeta(1+j))K^2,\qquad
 Q=\frac{K^2+B D}{s^2}.
 \end{aligned}                                               \tag{10}
$$
$B$ 在这里是比较系数，区别于 §2 的几何函数。$B_0$ 是足够大的固定数，由 (5) 取定。常数选择顺序见 §13。$\int_0^{T_*}\Delta\le C(B_0)$，因为两种指数尾都可积且 $\int j,\int\sqrt f=o(1)$。故
$$
 \kappa x\le K\le C(B_0)\kappa x .
$$
这个可积的额外增长率是长段估计所需的关键。若只用一个固定大增长率，越过长度 $\log(\sigma/d)$ 后将损失一个 $d$ 的幂。

## 7. 第一阶段的高度及初始余量

在 $0\le t\le T_*$ 或首次碰壳之前，
$$
 x/2\le z\le2x .                                             \tag{11}
$$
事实上，$\dot z=(1+\lambda)z-J$，其中
$$
 \lambda=\frac{\alpha(z+1-p_R/v)}{1+p_R/v}\ge0 .
$$
若 $0<z\le1$，由 $v^2-p_R^2=z(2+z)$ 得 $\lambda\le C(z+f)$。在 $v\ge1/2$ 用差平方，在 $v<1/2$ 用 $f\ge1/5$。先停在 (11) 首次可能失效处，则 $\int\lambda\le C(2\sigma+o(1))$。另一方面
$$
 \int_0^t e^{-u}J(u)\,du\le C(B_0)\kappa^2 d\,x(t).
$$
取 $\sigma$ 足够小、$\kappa$ 足够小即得严格的 (11)。

固定入口长度 $L=1/100$。在 (5) 的前截面，参数从零增加到在该截面退出时，$X$ 从零连续增至至少一，中间允许折返。取首次达到上限与此前最后一次达到下限之间的全带
$$
 a_0\kappa^2d^2\le X\le b_0\kappa^2d^2 .
$$
$a_0$ 小，$b_0$ 大，均固定。由 (4)、(7) 得 $\nu_L=o(d)$，故 (5) 对全带有效。记 $E_0=1+d-r(0)$。存在与 $a_0,b_0,\kappa$ 无关的固定常数使
$$
 c_1X\le E_0\le C_1X,\qquad
 c_1 X\le s(0)^2\le C_1 X,\qquad B_0 E_0\ge4s(0)^2 .
$$
其中下界利用 $k^2\ge w_i^2-W^2\ge E_0$，最后一项用足够大的 $B_0$。初始偏移特意选为 $K(0)^2/B(0)$，因而
$$
 Q(0)=B(0)E_0/s(0)^2\ge4.
$$
同时仍可固定足够小的 $a_0$ 使小端 $D(0)<0$。

## 8. 在比值可能失守以前控制增长

以下在从零开始、$1\le r\le R$ 的任意第一阶段区间上，先假设 $Q\ge1,\ \int_0^t g\le1$。因此
$$
 s^2\le K^2+B D\le C(B_0)x,\qquad
 \dot D\le C(B_0)(1+g)D-\zeta(1+j)K^2 .                      \tag{12}
$$
后一式用 (9)、$a\le\beta/2$ 和 (10)。对 $0\le u\le l\le t,\ l-u\le1$ 用积分因子往回推，得
$$
 D(u)\ge c(B_0)\kappa^2 x(u)^2\zeta(u)
                  \int_u^l(1+j)\,dr .                        \tag{13}
$$
因为 $\zeta$ 在一个单位段内只相差固定倍数。特别是 $D$ 在段内不能为零。

**估计 $g$。** 在 $v^2\ge16x$ 时，$p_r^2\ge v^2-5x\ge v^2/2$。若 $v\ge1/2$，由差平方及 $s^2\le Cx$ 得 $g\le C(B_0)x$。若 $v<1/2$，用 $g\le C(B_0)\le C'(B_0)f$。余下区域 $v^2<16x$ 有 $f\ge c>0$，且 $p_r^2\ge R^2-r^2\ge 2D$，故 $g\le C(B_0)\sqrt{x}/\sqrt D$。

在任意整数起点 $n$ 的 $[n,l]\subset [0,t]$，$l\le n+1$。记 $x_n=x(n),\ \zeta_n=\zeta(n)$。余下区域的积分由 (13) 控制为
$$
 \frac{C(B_0)\sqrt d\,e^{bn}}{\kappa\sqrt{x_n\zeta_n}}
 \int_n^l \frac{j(u)}{\sqrt{\int_u^l(1+j)}}\,du
 \le\frac{C(B_0)}{\kappa}\sqrt{\int_0^\infty j}\,
       \frac{e^{-(1/2-b)n}}{\sqrt{\zeta_n}} .
$$
最后把分母中的 $1+j$ 降成 $j$，用剩余积分的平方根作原函数。可先在分母的根号内加正数再令它降至零。$\kappa$ 固定后此式在所有 $n$ 上一致为 $o(1)e^{-\theta n}$，因为 $1/2-b>3\theta/2$。

## 9. 比值严格保持，长段不损失幂次

由 (7) 对 $n\le T_*$ 有 $\int_n^{n+1}\sqrt f=o(1)e^{-\theta n}$，因为 $\int_n^{n+1}f\le o(1)\sqrt d\,e^{bn}$ 且 $1/4>b/2+\theta$。结合 §8，
$$
 \int_n^l(g+\sqrt f)\le C(B_0)x_n+o(1)e^{-\theta n}.           \tag{14}
$$
逐段相加得 $\int_0^t g\le C(B_0)\sigma+o(1)<1/2$。逐段乘以指数核后又得
$$
 \int_0^t e^{-(t-u)}(g+\sqrt f+x)\,du
 \le C(B_0)x(t)+o(1)e^{-\theta t}.
$$

由 (8)–(10) 微分，
$$
 \dot Q\ge -(1+2g)Q+B a+\dot B\,D/s^2
  +[1+2\Delta-B(\beta/2+\zeta(1+j))]K^2/s^2 .
$$
方括号非负，$\dot B\ge-\theta\zeta$。而
$$
 0\le\beta/2-a\le C(z+s^2).
$$
确实，$\beta(1-p_r/v)\le\alpha(r^2-1)$，且 $r(r+\sqrt{r^2+s^2})-2\le C(z+s^2)$。故在 $1\le Q\le2$ 时
$$
 \frac{d}{dt}(Q-1)\ge -(Q-1)+\zeta/8-C(B_0)(g+\sqrt f+x).   \tag{15}
$$

假设 $Q$ 首次在 $t$ 降到一，从此前最后一个 $Q=2$ 的时刻 $s_0$ 积分到 $t$。正项为
$$
 e^{-(t-s_0)}+\tfrac18\int_{s_0}^t e^{-(t-u)}\zeta(u)\,du
 \ge c(B_0)\zeta(t).
$$
长于一个单位取最后一段，短于一个单位取首项。负项至多 $C(B_0)x(t)+o(1)e^{-\theta t}$。取 $\sigma$ 充分小，因为 $x\le\sigma^{1-\theta}\zeta$，这给出矛盾。与 $\int g$ 的严格改进一起，首次失效法消掉 §8 的两个临时假设。

## 10. 终段不再随高度差变长

若比较曲线在 $T_*$ 前已经碰壳，无须终段。否则写 $u=t-T_*$，取
$$
 L_*=\log(8/\sigma),\quad K_*=K(T_*),\qquad
 J=M K_*^2\exp(Mu),\quad 0\le u\le L_* .                     \tag{16}
$$
$M$ 为常数，和物理质量无关。允许 $J$ 在拼接点跳变，所有积分分两段做。不论 $M$ 多大，选定后可用足够小的 $\kappa$ 保证
$$
 \int_0^{L_*}J\,du\le\sigma/4,\qquad \sup J\le1/8 .
$$
由 $\dot z\ge z-J$ 得 $z\ge(\sigma/4)e^u$。接触前 $R$ 一致有界，因为 $\dot R\le R$。由 (7)，终段 $v\to1$ 依测度收敛，故在 $L_*$ 之前必有首次碰壳，否则临近末端 $R>\sqrt{1+v^2}$ 在正测度集上成立。

**终段的临时上限。** 对仍有 $1\le r\le R$ 的段，先设 $\int_0^u g\le N$，$N$ 仅依赖 $L_*$，稍后确定。因初值带及第一阶段结论，
$$
 s(T_*+u)\le C\sqrt{b_0}\kappa\sigma\exp(1+L_*+N)\le1 ,
$$
最后用充分小的 $\kappa$。另一方面 $Q(T_*)\ge1$，$D(T_*)\le D(T_*+u)+\int_0^u J$。代入 $s$ 的精确增长式，
$$
 s(T_*+u)^2\le C_*(D(T_*+u)+K_*^2 e^{Mu}).
$$
这里 $C_*$ 只依赖 $B_0,L_*,N$，无须依赖 $M,b_0,\kappa$。取 $M>C_*+1$，由 (9)
$$
 \dot D\le C'(1+g)D-K_*^2 e^{Mu}.
$$
积分到任意 $l\le L_*$ 的受控段末端，得到
$$
 D(T_*+u)\ge c_* K_*^2(l-u),\qquad
 g(T_*+u)\le C_*/(K_*\sqrt{l-u})\quad(u<l).                 \tag{17}
$$
此处重用常数记号。第二式用 $\alpha v\le1/2$ 和 $p_r^2\ge2D$。

## 11. 终段上限的选择没有循环

证明 $N$ 可以先于 $M,b_0,\kappa$ 选定。假设反例列中不断出现 $\int_0^l g=N$ 的首次时刻。取子列 $l\to l_0$，并将终段的 $R$ 在各自的 $l$ 之后作常值延伸。$|\dot R|$ 一致有界，因 $\alpha v p_R\le1$。取一致极限，$v\to1$ 可取到几乎处处，且 $K_*$ 沿子列收敛。由有界收敛，极限段满足
$$
 1\le R_\infty\le\sqrt2,\qquad
 \dot R_\infty=\tfrac12(R_\infty-\sqrt{2-R_\infty^2})-J_\infty,
 \qquad 0\le J_\infty\le1/8 .
$$
令 $G=2-R_\infty^2$。在 $\sqrt G\le1/4$ 的部分，$\dot R_\infty\ge1/4$，故 $\dot G\le-1/2$。这一部分只能是末段。于是
$$
 \int_0^{l_0}\frac{du}{\sqrt G}\le4L_*+1 .
$$
由 $s\le1,\ 1\le r\le R$，对几乎所有 $u<l_0$ 有 $\limsup g\le 2/\sqrt G$。传递到积分时，任意离开右端的紧段用 (17) 控制，最后长度 $\delta$ 的积分为 $O(\sqrt\delta/(\kappa\sigma))$，因为 $K_*\ge\kappa\sigma$。先对反例列取极限，再令 $\delta\downarrow0$。若 $l_0=0$ 仅用末段估计即可。

因此选 $N=10(L_*+1)$ 就给出矛盾。这个论证与[射击稿 §12](rotation-shoot.md)的差别在于移动归一化已将 $K_*$ 保持在固定正尺度。允许 $d\to0$，只需先固定 $\kappa$。故 (17) 对每个足够靠后的反例中所有符合次序的射击段成立，否则可逐个选出违反上限的射击并按上文取子列。

## 12. 大端射击和整段参数的矛盾

在大端 $X=b_0\kappa^2d^2$，取 $b_0$ 充分大，初始 $D>0$。如果后来第一次有 $D=0$，在此前的段上必有 $1\le r\le R$，因为 $r$ 低于一后不可能追上 $R>1$。

先看第一阶段。在这种段上 (9) 和 $s(t)\ge s(0)e^t$ 给
$$
 D(t)\ge e^t D(0)+s(0)^2\int_0^t e^{t+u}a(u)\,du
                         - C(B_0)\kappa^2 x(t)^2 .
$$
若 $t\le1$，初值项已经足够。若 $t\ge1$，最后一个单位段内，除去长度 $o(1)$ 的部分，$v\in[9/10,11/10]$，且 $R\le1+2\sigma$。由 (12)，$s^2\le C(B_0)\sigma$，故 $a\ge c>0$ 在这部分成立。于是只要 $b_0$ 超过固定阈值，
$$
 D(t)\ge c b_0\kappa^2 x(t)^2 .
$$
若首个零点落在终段，取 $t=T_*$ 用此界。终段 $\int J\le C(B_0)e^{M L_*}\kappa^2\sigma^2$，取更大的固定 $b_0$ 即排除，因为 $\dot D\ge-J$。这就证明大端 $D$ 始终为正。

**取最小值。** 令 $t_b$ 为辅助曲线首次碰壳时刻。对每个射击参数，$D(t_b)>0$，这是因为尚未退出时 $p>0$，已退出时 $r=0$。小端 $D(0)<0$，大端最小值为正，故有中间参数满足 $D\ge0$ 且在某处 $t<t_b$ 取零。此处 $r=R>1$，向右稍延伸仍有 $r\ge1$。由 (13) 或 (17) 得 $D(t)>0$，拼接点用终段公式。矛盾。故 (7) 所设的反例列不存在，(2) 得证。

## 13. 常数和量词核对

1. 取入口长度 $1/100$，由 §4 确定入口常数，再定 $B_0$ 和小端 $a_0$。
2. 在 $0<\kappa\le1$ 下，$K\le C(B_0)\kappa x$。§§7–9 中 $x,\sigma$ 前面的常数仅依赖 $B_0$ 和入口的固定常数。先选 $\sigma$ 使这些项足够小。含 $1/\kappa$ 的误差始终乘以反例列中趋零的量。
3. 用 $\sigma$ 定 $L_*,N$，再定 $M$。用终段惩罚的总倍数选大端 $b_0$。之后取足够小的固定 $\kappa$ 以控制终段 $J,s$。从此才取 $d\to0$ 的极限。
4. 若没有 $C,d_0$ 对所有符合条件的 $0<d\le d_0$ 成立，可对每个整数 $n$ 要求 $d\le1/n$ 且右侧积分小于 $\sqrt d/n$。这正是 (7) 的反设。因此 (2) 给统一常数，尽管本文不追求其数值。

**使用范围。** 极小化输入保证有序重建支。长段的矛盾只使用零支、极限支和每个正参数先退出，可以直接用于满足这些条件的同类射击系统。未假设对 $h$ 求导，也未排除参数带中发生折返。证明并不声称窄谷附近存在一个固定的 $h$ 对所有质量通用。

## 14. 在一组内消除短间距的对数损失

按 $\tau_i\in[n,n+1)$ 编组，取 $n\ge13$。定义
$$
 E_n=\int_{n-12}^{n+12}f,\quad W_n=\exp(-F(n)/2),\quad
 P_n=\int_{n-1}^\infty e^{-b(u-n)} f(u)\,du .
$$
仅需处理 $E_n$ 足够小且 $d_i\le d_0$ 的起点。其他项的总和已由[射击稿 §§13–14](rotation-shoot.md)控制，那里对每个固定正高度差分别计数。缩小 $d_0$ 使 §4 也适用。由 (2)，$\sqrt{d_i}\le C P_n$。

**长间距。** $\tau_{i+1}-\tau_i>L_0=1/100$ 的起点在每组至多 101 个。由 (3)，这些所选项的总贡献至多 $C W_n P_n$。

**短间距。** 记 $l_i=\tau_{i+1}-\tau_i\le L_0$。若
$$
 \int_{\tau_i-2l_i}^{\tau_i+l_i} f\le\epsilon l_i ,
$$
则由 (3)、(6) 得
$$
 \exp(e_i/2)\sqrt{m_i-m_{i+1}}
       \le C W_n\sqrt{d_i}\,l_i\le C W_n P_n l_i .
$$
现在只需对原来的间距长度求和。它们内部互不相交，总长至多 $1+L_0$。扩大后的窗口可以重复覆盖同一个低速区任意多次，不影响这个上界。

**其余短间距。** 按[射击稿 §15](rotation-shoot.md)取截断到 $[n-12,n+12]$ 的 $f$ 的非中心极大函数。其大于 $\epsilon/10$ 的开集总长至多 $40 E_n/\epsilon$（§20 给出与 Lean 对应的四倍覆盖），取组损失上限足够小使此长度小于 $L_0$。每个剩余短间距两端都在同一开分量内。下一节直接核对整组的面积费用。

## 15. 高损失分量与整列求和

设一个开分量长 $r$，其中所选间距最早的起点是 $i$，最晚的终点是 $j$。$[\tau_i-2r,\tau_i+r]$ 含该分量的边界点，故 $A_r\le3r\epsilon/10$。它在未截断区内。由 (6) 得 $G_{ij}\le C r^2$。又由 $V\dot T\le2U$，
$$
 2(H_i-H_j)\le U(e_i)(G_{ij}+r)\le C U(e_i)r .
$$
在当前低损失组中，由[射击稿 §14](rotation-shoot.md) 的带权面积界，每项至多为 $C W_n(H_k-H_{k+1})/H_k$，且相应 $H_k\ge c U(e_i)$。故分量总贡献至多 $C W_n r$。合计所有分量即得 $C W_n E_n$。这里用到了真实重置。

**共同积分。** §§14–15 把每一低损失组的所选项总和控制为 $C W_n(E_n+P_n)$。窗口重叠有界且 $0\le f\le1$，所以
$$
 \sum_n W_n E_n\le C\int_0^\infty e^{-F(u)/2}f(u)\,du\le2C.
$$
对 $u\ge n$，因 $F(u)-F(n)\le u-n$，
$$
 W_n e^{-b(u-n)}\le
 \exp(-b F(u)/2)\exp(-b(u-n)/2).
$$
对 $n-1\le u<n$ 同式允许一个固定常数。因此非负积分换序并求几何级数得
$$
 \boxed{\displaystyle
 \sum_n W_n P_n\le C_b\int_0^\infty e^{-bF(u)/2}f(u)\,du
 \le 2C_b/b .}                                               \tag{18}
$$
不用假设 $F(\infty)$ 有限。这里用的是指数核的总和有界，未要求原窗口具有有限重叠次数。与固定正高度差和高损失组的旧估计合并，证明 (1)。

## 16. 任意三个端点不能连续大幅下降

**三点定理。** 还有一个不依赖 (1) 的结论。写 $V_i=V(e_i),\ U_i=U(e_i)$。对同一无限列中充分靠后的任意 $k<i<j$，有绝对常数 $C$ 使
$$
 \begin{aligned}
 \min(V_k-V_i,V_i-V_j)&\le C U_k,\\
 \min(m_k-m_i,m_i-m_j)&\le C w_*\exp(-\tau_k).
 \end{aligned}                                               \tag{19}
$$
这里允许任意大的 $d_i$。$H_\infty>0$ 也包括在内。此时仍在有限紧段取有序极限得到 $U,P>0$，用的是[临界权稿 §2](rotation-chord.md)中不涉及无穷远极限的部分。仍有 $\tau\ge T$。可略去有限头部使 $m_i>V_k$，因为固定一个正距离 $a$，所有充分靠后的 $k$ 满足 $V_k\le w_k(a)\to U(a)<w_*\le m_i$。

只需证第一行。由 (3) 之前的割线比较，每一对 $k<i$ 都有
$$
 B(e_k)(m_k-m_i)\le V_k-w_i(e_k)\le V_k-V_i.
$$
再用 $B$ 递增、$U_k/B(e_k)=w_*e^{-\tau_k}$ 即得第二行。

**证明第一行。** 在 §§16–17 内，所有高度和速度除以 $V_i$，用标量距离 $T$ 作参数。用下标 $k$ 表示取值于 $e_k$，为避免与下标混淆，这两节将射击量 $hB_h$ 写为 $K_h$。现在 $V_i=1$，记
$$
 \rho=\min(V_k-1,1-V_j)\in(0,1).
$$
反设 $U_k\le\epsilon\rho$，$\epsilon>0$ 待选为绝对小常数。设 $b$ 是 $e_i$ 后首次 $V=1-\rho/2$ 的位置。因端点创下记录低值，$[e_k,b]$ 上 $V\ge1/2$。$U\le U_k\le1/4$，所以 $1+V\le6P$。故
$$
 \int_{e_k}^b(1+V)\,dT\le12U_k\le12\epsilon\rho,\qquad
 1\le w_i(e_k)\le1+6\epsilon\rho.                            \tag{20}
$$
以下对质量 $m_i$ 发出的整段射击使用真实缺失的先退出条件。

## 17. 从较早的端点选择入口

**联合控制。** 在 $e_k$ 处读 $X=E(e_k)=w_i(e_k)-W(e_k)$。对 $K_h(e_k)\le1/4$，
$$
 c\rho K_h(e_k)^2\le X\le K_h(e_k)^2 .                       \tag{21}
$$
上界由 $u\ge w_i$ 直接得。为证下界，在左侧选 $t_0$ 使 $w_i(t_0)=w_i(e_k)+\rho/8$。因 $m_i>V_k\ge1+\rho$，此点存在。由记录低值和 (20)，在 $[t_0,e_k]$ 有
$$
 V\ge1+\rho,\quad 1\le w_i\le1+\rho/4,\qquad
 q_i^2\ge\rho,\qquad \int_{t_0}^{e_k}q_i\,dT=\rho/4.
$$
因 $p\ge q_i$，有 $\int dT/p\le\int q_i\,dT/\rho=1/4$。又 $u\le2$，故 $K_h\ge cK_h(e_k)$。用[射击稿 §3 式 (6)](rotation-shoot.md) 中的正项 $E'\ge cK_h^2 q_i$ 积分即得 (21)。从零参数走到截面退出时，$K_h(e_k)$ 连续地从零走到至少一。取第一次达到 $1/4$ 以前的参数，$X$ 能连续走到至少 $c\rho/16$。

**比较。** 令 $\eta(e_k)=\kappa\rho^2$，$\eta'=L\eta(1+V)/\rho$。从 $Y(e_k)=w_i(e_k)-\eta(e_k)$ 出发，按[射击稿 §§6–7](rotation-shoot.md) 解 $Y'=-\sqrt{V^2-Y^2}/2-\eta'$ 到首次碰壳。只要 $12L\epsilon\le\log 2$，就有 $\eta\le2\kappa\rho^2$。取 $\kappa<1/16$。由 (20) 始终有 $Y\ge1-2\kappa\rho^2-6\epsilon\rho>1-\rho/2$，所以必在 $b$ 以前碰壳。

取 $X$ 从 $\kappa\rho^2/2$ 到 $3\kappa\rho^2$ 的闭参数带，取首次达到大端和此前末次达到小端。其存在只需 $3\kappa<c/16$。若 $D=Y-W\ge0$ 且 $W\ge1/4$ 至 $s$，先截至 $\int_{e_k}^s dT/p\le1$。由 (21) 和 $K_h$ 的增长方程，先停到 $K_h=1$，则 $u\le2$，$K_h^2\le C X/\rho\le C\kappa\rho$。固定 $\kappa$ 足够小便排除此停点。

## 18. 排除两次下降及任意幂推论

在上述段内 $D+\eta\ge X$。用固定充分大的 $L$ 吸收 $K_h^2$ 项，
$$
 D'\le (2/p+C V/\rho)D-\kappa\rho .
$$
由 (20) 往回积分，$D(t)\ge c'\kappa\rho(s-t)$，其中 $c'>0$ 绝对。由 $p^2\ge Y^2-W^2\ge D/2$ 及 (20)，
$$
 \int_{e_k}^s dT/p\le C'\sqrt{\epsilon/\kappa}<1 .
$$
依次取 (21) 的绝对常数、$L$、小 $\kappa$、最后小 $\epsilon$。以上严格改进消去临时截断。大端由 $D+\eta\ge X$ 始终在下方，小端一开始在上方。首次碰壳时所有射击严格在下方。由 §12 的最小值论证，必有某条射击留在下方且在碰壳以前取等号，向右稍延长用反向积分即矛盾。这证明了 (19)。这里 $C$ 与端点及中间峰谷的数量无关。

**只可能有一次大跳跃。** 恢复原单位，记 $b_k=Cw_*e^{-\tau_k}$。令 $j\to\infty$，则对所有 $i>k$，
$$
 \min(m_k-m_i,m_i-w_*)\le b_k .
$$
取首个 $i>k$ 使 $m_i-w_*\le b_k$。除 $(i-1,i)$ 的跳跃外，其余从 $k$ 起的间距总长至多 $2b_k$。若一开始就落在低端，直接用尾长即可。

**任意正幂。** 对 $p>0$ 写 $D_i=m_i-w_*$，$g_i=m_i-m_{i+1}$。由 $\min(g_i,D_{i+1})\le b_i$，
$$
 g_i^p\le b_i^p+D_i^p-D_{i+1}^p .                            \tag{22}
$$
因此对任意下标子集 $I$，若 $\sum_{i\in I}e^{-p\tau_i}<\infty$，则 $\sum_{i\in I}g_i^p<\infty$。特别是所有 $\tau_{i+1}-\tau_i\ge\delta$ 的项，任一固定 $\delta>0$，其起点至少按 $\delta$ 线性分离，故对每个 $p>0$ 都可和。用分离子列重新计算间距也成立。判据还允许 $\tau$ 单位区间内的端点数次指数增长，无需标量距离下的同类计数假设。

## 19. 结论、反例和下一个问题

**距离指数。** (1) 对任意子列重新编号成立。若两侧都有端点，每个质量去重后选一侧，合并后的下一间距至多为同侧下一间距。有限例外另计。加入光滑极端解只会删点。由[整组稿](rotation-packing.md)的长指数段构造，所有 $b>1/2$ 的普适结论都失败。这里保留该构造的原分析假设。

**无权指数。** 令 $0<p<1/2$。Hölder 给出
$$
 \sum_i g_i^p
 \le\left(\sum_i e^{e_i/2}\sqrt{g_i}\right)^{2p}
 \left(\sum_i e^{-p e_i/(1-2p)}\right)^{1-2p}.
$$
现在有两个不同的充分检验，分别看 $e_i$ 的较高指数矩和 (22) 中 $\tau_i$ 的较低指数矩。可把下标按两者较小项分开再用，故只要
$$
 \sum_i \exp\{-p\max(\tau_i,e_i/(1-2p))\}<\infty
$$
就能求和。还可以把 (22) 用在 $\tau_{i+1}-\tau_i\ge e^{-a\tau_i}$ 的部分。每个整数区间 $[n,n+1)$ 至多有 $1+e^{a(n+1)}$ 个这样的起点，所以对每个 $0<a<p$ 该部分均可和。未解范围已缩至公共参数间距指数小的部分。

**路线复盘。** 本轮先尝试给每个端点分配互不重叠的低速区。不同尺度的前窗口可以重叠，简单放大估计留下对数。进一步比较壳上的实际速度发现，只有 $v$ 与 $\sqrt d$ 同阶或更低的区域需要计入。长距离改用 $Q$ 后，临界区中的主增长率恰好匹配，余下误差分两端按指数积分。独立的三点论证又把比较曲线的起点移到更早的端点，避开了 $d_i$ 无界的困难。

**旋转推广的缺口。** (8) 需要两条轨道在同一标量位置共用精确的速度平方和，(19) 还用到记录低值与参数区间的先退出性。一般旋转时角向梯度与扭转项会随轨道改变，尚无这两项输入。可先检验[整组稿 §§11–13](rotation-packing.md) 的相对误差条件，绝对误差小并不足够。

**下一个可检验的问题。** 在极密的一组中，按 $-\log g_i$ 分层，能否用所有中间有序支的速度和先退出条件，排除同一 $\tau$ 单位段内指数多个相近的大间距？目标是对每个 $\eta>0$ 证明 $\#\{i:g_i\ge e^{-r}\}=O_\eta(e^{\eta r})$，或构造违反它的同一光滑原势。这与无权全部正幂可和等价，一个方向逐项计数，反向按整数 $r$ 分层求和。(19) 已把每一层限制在 $\tau\le r+O(1)$ 加至多一个例外。仅有总长控制还允许把同一长度分成极多小块。反例方向必须证实先退出及真实失解，截断候选不足以判定。

## 20. 查重与定理复用

**物理输入。** 在[既有对照](rotation-prior.md)基础上，按固定电荷和无穷远标量、给定质量的存在性、径向射击、质量间距与指数压缩检索 alphaXiv，核对下列预印本的相关原文。这里的有效势来自电荷和标量依赖的规范耦合，没有另加标量自相互作用势或宇宙学常数。

- [Heidenreich，2006.09378v2](https://arxiv.org/abs/2006.09378v2)，式 (5.31)–(5.32c) 给出一般维度的径向方程。取黑洞、单标量，按[台阶势稿 §2](rotation-stair.md)变换坐标，再按[射击稿 §3](rotation-shoot.md)变换变量，用作 §§2–5 的起点。正文第 34–35 页讨论大质量时的一一性和相同质量可能多解，脚注 30 说明局部级数计数的解析性要求。本文没有由参数个数推断整段覆盖。
- [Chen、Chew、Kunz，2603.16701v1](https://arxiv.org/abs/2603.16701v1) 讨论双荷标量化黑洞的冷、热及降温分支，以 $f(\varphi)=\exp(\alpha\varphi^3)$ 展示降温。一个标量化分支的终点本身不能判定固定读数下所有正则解的缺失。
- [He、Liu，2611.39491v1](https://arxiv.org/abs/2611.39491v1) 的 $1/2$ 出现在外部荷质比与内部 Kasner 参数的临界标度中。其退化情形改变该指数。文中的量与 (1) 使用的标量端点距离及质量间距不同。

**直接复用。** 本地 Physlib 关键词检索未定位同一缺失质量比较定理。项目锁定的 [Mathlib Vitali 覆盖定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Covering/Vitali.lean#L198) 可直接接入 §14。对有限开区间族，以 $a=\epsilon/10$ 表示平均损失门槛，$\mu$ 是截断后的 $f\,du$。若各区间满足 $a|I|\le\mu(I)$，取不交子族，使四倍同心放大覆盖原族。于是
$$
 a\left|\bigcup I\right|\le 4\sum_{I\ {\rm selected}}\mu(I)
 \le4\mu(\mathbb R).
$$
极大函数严格超水平集的每一紧子集都由这样的有限族覆盖。由内正则性即得 §14 的上界。这一替换只改变常数，有限族结论已在 Lean 复用上述定理验证。

**检索结论。** 本次核对的材料中没有找到可直接代替 (1) 或 (19) 的同假设定理。检索并不穷尽，不能据此判断原创性。

## 21. Lean 核验范围

本稿新增十个模块，共 40 条定理。这里列出所证的数学内容，标明应用时须由分析证明提供的输入。

- [ActiveSpeed](../LeanSmallProblems/BlackHoles/RotationFloorActiveSpeed.lean) 验证速度下界、局部化因子与短间距的合计。
- [MovingScale](../LeanSmallProblems/BlackHoles/RotationFloorMovingScale.lean) 验证 (8) 的代数分解、割线及主系数误差。
- [RatioBarrier](../LeanSmallProblems/BlackHoles/RotationFloorRatioBarrier.lean) 验证初始比值、补偿量、导数展开与 (12)、(15) 的关键代数不等式。
- [LongMargin](../LeanSmallProblems/BlackHoles/RotationFloorLongMargin.lean) 给定带内微分不等式和累计损失界，证明比值不能降到一。
- [KernelTail](../LeanSmallProblems/BlackHoles/RotationFloorKernelTail.lean) 核验衰减率、几何求和、速度上界与终段吸收。
- [Discount](../LeanSmallProblems/BlackHoles/RotationFloorDiscount.lean) 验证指数权搬移、望远镜求和与向后取项的几何卷积。
- [CriticalSeries](../LeanSmallProblems/BlackHoles/RotationFloorCriticalSeries.lean) 给定各组有限和估计，证明 (1)。对应 §15 将 $n\ge1$ 改标为 $n-1$，用区间 $[n-1+j,n+j]$ 上 $e^{-F/32}f$ 的积分作离散项。例外组与局部费用另作可和项。
- [Triple](../LeanSmallProblems/BlackHoles/RotationFloorTriple.lean) 验证左入口速度、短段长度、碰壳条件、(19) 从高度到质量的传递及至多一次大跳跃。
- [Separated](../LeanSmallProblems/BlackHoles/RotationFloorSeparated.lean) 从三点质量界取极限，推导 (22)，并证明指数矩充分条件和分离列全部正幂可和。
- [CoverLoss](../LeanSmallProblems/BlackHoles/RotationFloorCoverLoss.lean) 从 Mathlib 的 Vitali 覆盖定理推出任意有限损失测度的有限区间族长度估计。紧集逼近仍由分析论证给出。

**核验边界。** Lean MCP 逐文件诊断和逐定理核验通过，独立 Lake 黑洞入口构建通过，独立公理检查只出现三个标准公理。MCP 结果返回后有异步清理提示。未做数值枚举。径向重建、连续射击、窗口选择、积分极限、几何分组及各估计在真实轨道上的联合应用仍为分析证明，待独立复核。本稿不作一般旋转、多标量或文献优先权主张。
