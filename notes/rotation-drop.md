# 有限旋转下零电荷场的消失、出现与临界共存

后续的[普通轴标量判据](rotation-lens.md)把这里尚未解决的强耦合外轴问题归约到标量场的局部振幅或加权能量。

## 1. 从所有一阶数据转向全局极小映射

前稿的[矩阵障碍 (N)](rotation-face.md)针对在每组一阶数据上都成立的点态比较。这里利用另一项信息。给定全部电荷和角动量后，可以改变若干场同时保留这些数据，全局极小映射必须经得住这样的能量比较。

沿用[直接法](rotation-direct.md)中四维定常轴对称的 Einstein–Maxwell–多标量模型，拉氏量为
$$
 16\pi\mathcal L=\mathcal R-\tfrac12|d\sigma|^2-\sum_i e^{-\alpha_i\cdot\sigma}F_i^2 .
$$
场数任意有限，无磁单极、轴子或标量势。固定非极端轴段长 $h>0$、有限实角动量 $J$ 和独立实电荷 $Q_i$，不指定质量。本文的“极小”均为固定这组数据的约化能量全局极小。

**消失定理。** 把指标分成保留组 $I$ 和零电荷组 $N$，$Q_i=0$ 对每个 $i\in N$ 成立。若
$$
 \boxed{\max_{i\in N}|\alpha_i|\le\sqrt3,\qquad
 \alpha_i\cdot\alpha_j=0\quad(i\in N,\ j\in I),}
$$
则所有极小映射中 $N$ 的电磁势都为零。组内的行数、夹角和秩均无额外限制。保留组的电荷及行长任意。另有一个不要求正交的判据，任一非零的零电荷场必须满足
$$
 \boxed{\operatorname{osc}(\alpha_i\cdot\sigma)>\log4.}
$$

**出现定理。** 固定 $J\ne0$。让正交零电荷组的行按 $s\beta_i$ 同时放大，$B=\max|\beta_i|>0$。存在有限阈值 $s_*\ge\sqrt3/B$，其下所有极小映射的该组消失，其上每个极小映射的该组至少有一行非零。若保留问题在该数据的所有极小映射均正则，则 $s_*>\sqrt3/B$，临界时两类极小映射共存。§§7–9 给出变分公式与证明。

这些是研究稿中的约化结论，部分依赖前稿。强耦合新极小映射的普通轴正则性仍待证明，因此不据此宣称发现新的正则黑洞。

## 2. 保留扭转跳跃的变换

记 $\Delta=r(r-h)$，$S=1-y^2$，$X_0=r^2 S$，$u_0=\log X_0$，$X=X_0e^x$，$u=\log X$。导数内积取 $\Delta f_r g_r+S f_y g_y$，积分测度 $dr\,dy$，$r>h,-1<y<1$。记
$$
 \begin{aligned}
 \Theta&=dY-4\sum_i\psi_i\,d\chi_i,& Z&=\Theta/(2X),\\
 E_i^\pm&=X^{-1}e^{\pm\alpha_i\cdot\sigma}|df_i^\pm|^2,&
 f_i^+&=\chi_i,\quad f_i^-=\psi_i .
 \end{aligned}
$$
[容许类](rotation-direct.md)要求有限能量
$$
 \mathcal E=\int\left[\tfrac14(|dx|^2+|d\sigma|^2)+\sum_i(E_i^++E_i^-)+|Z|^2\right].
$$
两轴迹为 $(\pm Q,0,\pm4J)$，$x,\sigma$ 远端归零。先把 $dx$ 换成 $du$，只在内矩形比较密度，称为完整密度。§5 再回到有限能量。

仅对 $i\in N$ 作如下定义。选权 $b_i$，置
$$
 \begin{aligned}
 a_i&=e^{b_i/2}\chi_i/\sqrt X,& c_i&=e^{-b_i/2}\psi_i/\sqrt X,\\
 p_i&=e^{b_i/2}d\chi_i/\sqrt X,& q_i&=e^{-b_i/2}d\psi_i/\sqrt X,\\
 D&=\sum_N(a_i^2+c_i^2),& L&=du/2,\\
 R&=\sum_N(a_ip_i+c_iq_i),& C&=\sum_N(c_ip_i-a_iq_i).
 \end{aligned}
$$
将 $N$ 中的势置零，保留 $I$ 的全部势，同时取
$$
 \widehat Y=Y-2\sum_N\psi_i\chi_i,\qquad \widehat X=X f(D).
$$
补偿项在两轴均为零，扭转微分变为 $\widehat Z=(Z+C)/f(D)$。令 $V=\sum_N(a_i^2-c_i^2)db_i/2$，则 $dD=2(R-DL+V)$。逐个正交方向用 Bessel 不等式，
$$
 R^2+C^2\le D\,E,\qquad E=\sum_N(p_i^2+q_i^2).
$$
两个系数向量 $(a,c)$ 和 $(c,-a)$ 正交且等长。以下平方均按一个方向计算，最后求和。

## 3. 全部耦合长度不超过根号三的零电荷组

只限制 $N$ 的行长。取 $b_i=\alpha_i\cdot\sigma$，$f(D)=\sqrt{1+D}$。令 $\sigma_N$ 为 $\sigma$ 到 $N$ 的耦合行张成空间的正交投影，$\widehat\sigma=\sigma-\sigma_N$。因正交条件，所有保留行的指数不变，分母 $X$ 只会增大。记 $s_0=|d\sigma_N|/2$，则
$$
 |V|\le\sqrt3 D s_0,\quad
 \widehat L=\frac{(2+D)L+R+V}{2(1+D)},\quad
 \widehat Z=\frac{Z+C}{\sqrt{1+D}} .
$$
对 $D>0$，连续用两次 Cauchy 不等式，
$$
 \begin{aligned}
 (R+V)^2&\le(D+3D^2)(R^2/D+s_0^2),\\
 [(2+D)L+R+V]^2&\le [(2+D)^2+D+3D^2](L^2+R^2/D+s_0^2),\\
 (Z+C)^2/(1+D)&\le Z^2+C^2/D .
 \end{aligned}
$$
第二行方括号为 $4(1+D)^2-3D$。因此
$$
 \boxed{\quad
 \widehat L^2+\widehat Z^2+
 \frac{3D}{4(1+D)^2}(L^2+R^2/D+s_0^2)
 \le L^2+Z^2+E+s_0^2 .\quad}\tag{1}
$$
在 $D=0$ 处直接有 $\widehat L=L,\widehat Z=Z$，完整密度也不增。§5 证明可将余量保留到积分比较中。

**等号。** 对全局极小映射，余量几乎处处为零。故在 $D>0$ 处各方向均有 $L=R=s_0=0$，从而 $dD=0$。开域中场光滑，所以每个正值连通分支上 $D$ 为正常数，分支也在开域中相对闭。若有这样的分支，则连通性迫使整个开域上 $D$ 为正常数，与 §5 的切片极限矛盾。于是 $D=0$。此时去掉 $\sigma_N$ 只减少梯度能量，远端归零迫使 $\sigma_N=0$。长度等于 $\sqrt3$ 时余量仍严格有效。

## 4. 不要求正交的振幅下界与积分平衡

对任意零电荷组，若有实常数 $b_i$ 使
$$
 |\alpha_i\cdot\sigma-b_i|\le\log2\qquad(i\in N)
$$
在整个开域成立，则该组消失。现在取 §2 的常数权 $b_i$ 和 $f(D)=1+D$，不改变标量场。记 $E_{\rm act}$ 为该组在原密度中的电磁能。由假设 $E\le2E_{\rm act}$，又有
$$
 \widehat L=\frac{L+R}{1+D},\qquad \widehat Z=\frac{Z+C}{1+D}.
$$
对 $D>0$，用 $(D(2+D)L-R)^2\ge0$ 和对应的 $Z,C$ 平方，得到
$$
 \frac{(L+R)^2+(Z+C)^2}{(1+D)^2}
 \le L^2+Z^2+\frac{R^2+C^2}{D(2+D)}
 \le L^2+Z^2+\frac{2 E_{\rm act}}{2+D}.
$$
因此有正余量 $D E_{\rm act}/(2+D)$。在 $D=0$ 处仍可直接比较。应用 §5，极小性使 $D>0$ 的每个连通分支上电磁势为常数。该组至少有一个势为非零常数时，分支不能在开域内终止，由轴迹得矛盾。

对单行取指数函数 $\alpha_i\cdot\sigma$ 值域的中点为 $b_i$，可知非零场必须满足振幅严格大于 $\log4$，特别有 $\sup|\alpha_i\cdot\sigma|>\log2$。无界值域自动满足。这里的振幅指上确界与下确界之差。

**另一项实际约束。** 对任一零电荷行，将 $(\chi_i,\psi_i)$ 换成 $(\sqrt t\,\chi_i,\psi_i/\sqrt t)$，$t>0$。扭转组合及全部边界数据不变。令 $e_i,m_i$ 为该行电、磁能的总积分，极小性要求
$$
 e_i+m_i\le t e_i+m_i/t\quad(t>0),\qquad\text{故}\quad e_i=m_i .
$$
非零行两种能量均正。因标量源为 $2\sum_i\alpha_i(E_i^+-E_i^-)$，任意零电荷组对其全域积分贡献为零。该积分条件允许标量在局部显著变化。

## 5. 回到有限能量，轴上没有遗留代价

这里不预设外轴处处正则。令 $b=\log f(D)\ge0$，$\widehat x=x+b$。完整密度与约化密度的差中只有交叉项随变换改变。因此在内矩形上，约化能量之差加上已证非负余量的积分至多为
$$
 -\frac12\int\langle du_0,db\rangle
 =-\int[(r-h)b_r-y b_y]\,dr\,dy.
$$
取 $a<r<b_1$，$-l<y<l$，$h<a<b_1$，$0<l<1$。分部积分的体积项抵消，剩下
$$
 -(b_1-h)\int_{-l}^{l} b(b_1,y)dy
 +(a-h)\int_{-l}^{l} b(a,y)dy+
 l\int_a^{b_1}[b(r,l)+b(r,-l)]\,dr .\tag{2}
$$

**切片控制。** 令 $H(r)$ 为原能量在固定 $r$ 的角向部分对 $y$ 的积分，$H\in L^1(dr)$。用 $t=\operatorname{arctanh}y$，原权为 $W_i^\pm=e^{\pm\alpha_i\cdot\sigma}/X$。$x,\sigma$ 的两点增量受 $2\sqrt{H(r)|s-t|}$ 控制（按合并范数）。从 $t$ 向同侧无穷端积分，由零迹及 Cauchy 不等式，
$$
 W_i^\pm(t)|f_i^\pm(t)|^2
 \le \int_{\rm tail} W_i^\pm|\partial_s f_i^\pm|^2ds
 \cdot\int_{\rm tail}4e^{-2|s-t|+C\sqrt{H(r)|s-t|}}ds .
$$
最后积分至多 $C e^{C H(r)}$。§4 的常数权至多再乘二。故几乎每条切片上 $D\to0$，且 $0\le b\le C H(r)$，这里用了 $\log(1+C H e^{C H})\le C'H$。

于是 (2) 的侧项趋零，首项可舍去。取 $a\downarrow h$ 使 $(a-h)H(a)\to0$，再穷竭远端，得到全域能量比较。新场的轴迹满足原要求。有限径向能量保证 $\widehat x$ 在远端有 $L^2_y$ 极限，沿 $H(r)\to0$ 的子列由 $L^1_y$ 界识别为零。标量的远端条件由常投影保持。新场开域内光滑，故确为容许竞争者。

## 6. 对任意有限旋转的直接应用

设保留问题在给定 $(h,Q_I,J)$ 下的所有极小映射均满足重建所需的正则性。新增一个满足 §3 条件的零电荷组。扩展问题中，原问题的竞争者可以补零。反过来，由消失定理，每个扩展极小映射都退回保留问题。因而极小值一致，全部扩展极小映射仍正则。

**允许所有电荷都非零。** 应用[外区稿 §8](rotation-section.md)的开放性估计。在固定有限场数下，$(Q,J,A)$ 允许同时作足够小的扰动。此处把 $h$ 归一为一，$Q,J$ 分别除以 $h,h^2$。在紧的基点族上可取共同邻域。邻域内新增电荷、原电荷及耦合方向可以独立改变，正交条件也可以失去。

**一个超过 (N) 的开集。** 取保留行 $\sqrt6 e_0$，其电荷任意，$J$ 为任意给定有限实数。保留问题的正则性采用[单行结果](rotation-joint.md)。在正交空间中先加入至少两条相同的零电荷行 $\sqrt3 e_1$，处于 §3 的等号端点。现在将其中两行改成
$$
 \alpha_1=\sqrt{3+\varepsilon}\,e_1+\varepsilon e_2,\qquad
 \alpha_2=\sqrt{3+\varepsilon}\,e_1-\varepsilon e_2 .
$$
两行长度平方都是 $3+\varepsilon+\varepsilon^2$，内积是 $3+\varepsilon-\varepsilon^2$。[上轮必要条件](rotation-face.md)在这两行上要求
$$
 4+2\varepsilon-2\varepsilon^2
 \le 4+\varepsilon+\varepsilon^2,
$$
在 $0<\varepsilon<1/3$ 时失败。取充分小的正 $\varepsilon$ 和独立非零的小电荷，仍在正则邻域内。严格失败在进一步小扰动下保持。其余新增行也可以独立扰动。

这是一种真正越过全数据比较障碍的应用。它不再需要同一耦合行或固定电荷比例。小量半径依赖基点，尚未给出无界参数族共用的半径。时空应用依赖[边界稿](rotation-edge.md)、[端点稿](rotation-rod.md)、[四维重建](rotation-spacetime.md)及[外区稿](rotation-section.md)的纸笔结果。

## 7. 任意固定保留组与零电荷组的精确分界

令 $N$ 中 $\alpha_i=s\beta_i$，$s>0$，$B=\max_N|\beta_i|>0$，全部 $\beta_i$ 垂直于保留行。固定 $h,Q_I,J$。记保留问题的极小值为 $m_R(J)$，写 $m=m_R(J)$。先假设 $J\ne0$。

将标量分解成沿 $\operatorname{span}\{\beta_i\}$ 的分量 $\sigma_N$ 及其正交补。取 $\tau=s\sigma_N$、$p=s^{-2}$，则各个 $p>0$ 使用同一个容许类，能量为
$$
 \mathcal B(U)+p\mathcal D(U),\qquad
 \mathcal D=\tfrac14\int |d\tau|^2 .
$$
$\mathcal B$ 为其余全部项，零电荷组的指数为 $\beta_i\cdot\tau$。令 $m(p)$ 为扩展问题的极小值。补零给 $m(p)\le m$。若 $\mathcal D=0$，则 $\tau=0$，由 §4 的投影比较有 $\mathcal B\ge m$。这里对任意竞争者使用比较时，§5 的内矩形计算用局部 Sobolev 链式法则即可。具体地，有限能量给各加权微分平方可积，$db$ 的表达式在内矩形被这些微分和 $du,d\sigma$ 的常数倍控制，先截到有界坐标区再取极限。势的乘积满足局部 $W^{1,p'}$，$1<p'<2$，由二维 Sobolev 嵌入和 Hölder 得到。

定义
$$
 \boxed{\quad p_*=\sup_{\mathcal D(U)>0}
 \frac{m-\mathcal B(U)}{\mathcal D(U)},\qquad s_*=\frac1{\sqrt{p_*}} .\quad}
$$
由 §3 及[直接法](rotation-direct.md)的取到性，$p_*\le B^2/3$。§8 将证明 $p_*>0$。于是
$$
 m(p)=m\quad\Longleftrightarrow\quad p\ge p_* .
$$
当 $p>p_*$，任何极小映射的 $\mathcal D=0$，因此整组消失。当 $p<p_*$，每个极小映射都有 $\mathcal D>0$。若该组全部为零，直接去掉 $\tau$ 会降低能量，故至少一行非零。在 $p=p_*$ 时补零解一定是极小映射。若 $J=0$，删除磁、扭转及该组电势并去掉 $\tau$ 即可，不发生这样的转变。

## 8. 用一个闭合电磁回路证明临界强度有限

取一条 $\beta_k\ne0$ 的零电荷行。记 $j=|J|>0$。从保留问题 $J=0$ 的极小映射出发，取 $x\ge0$、磁势和扭转势为零。由[直接法 §10](rotation-direct.md)的构造，在远离两极的四个相隔小区间内让 $(\chi_k,\psi_k)$ 依次走过
$$
 (0,0)\to (0,2\,\operatorname{sgn}(J)\sqrt j)
 \to(\sqrt j,2\,\operatorname{sgn}(J)\sqrt j)
 \to(\sqrt j,0)\to(0,0).
$$
每边取光滑过渡，仅依赖 $y$。从 $Y(-1)=-4J$ 积分 $dY=4\psi_k d\chi_k$，总增量为 $8J$ 且 $\Theta=0$。保留行的电荷不变。

选光滑向量 $d(y)$，在电势、磁势变化处依次分别取 $-\beta_k/|\beta_k|^2$ 和 $+\beta_k/|\beta_k|^2$，两极附近取零。令 $R=s\sqrt j$，
$$
 \tau=2d(y)\log(1+R/r).
$$
电磁能量只在有利的指数权下产生。由 $x\ge0$ 及标量方向正交，有
$$
 \mathcal B-m_R(0)\le Cj\int_h^\infty\frac{dr}{(r+R)^2}\le Cj/R,\qquad
 \mathcal D\le CR .
$$
第二式的径向代价由 $\int_h^\infty R^2/(r+R)^2 dr$ 控制，角向用 $\int_0^\infty\log^2(1+1/t)dt<\infty$。反向直接删除全部磁势、扭转势和零电荷组即可，故
$$
 0\le m(s^{-2})-m_R(0)\le 2C\sqrt j/s .
$$
$m_R(J)>m_R(0)$，否则从 $J\ne0$ 的保留极小映射删除磁势和扭转势时所有被删能量必须为零，导致 $\psi=0,dY=0$，与扭转跳跃矛盾。因而
$$
 \frac{\sqrt3}{B}\le s_*\le
 \frac{2C\sqrt{|J|}}{m_R(J)-m_R(0)}<\infty .
$$
这一节不要求新极小映射已在全部外轴正则。

## 9. 临界共存、能量折点与不会连续消失的场

**附加前提。** 保留问题在给定数据的所有极小映射均正则，并采用[外区稿 §8](rotation-section.md)及[边界稿 §§8–14](rotation-edge.md)的紧性和小能量改善。这包括保留组为空的情形，此时只有真空问题，亦可补一条零耦合零电荷行再用 §3。

取 $p_n\uparrow p_*$，$p_n<p_*$，任取极小映射 $U_n$。$\mathcal D(U_n)\le m/p_n$，所以
$$
 m\le\mathcal B(U_n)+p_*\mathcal D(U_n)
 \le m+(p_*-p_n)m/p_n .
$$
在同一容许类中它们是 $p_*$ 的极小序列。用直接法抽取子列到临界极小映射 $U_*$。因极限总能量等于下确界，直和 $L^2$ 中每个加权梯度强收敛。特别地 $\mathcal D(U_n)\to\mathcal D(U_*)$。

**若极限组消失。** 此时 $\tau_*=0$，极限由正则保留解补零。下述推理只需要这一极限正则。对普通轴及端点，在每个固定中心先选半径使极限能量密度比小于共同改善阈值，再用强收敛传给序列。固定局部参考势时梯度只差已知光滑项。有限覆盖及[边界稿 §§8–9](rotation-edge.md)的邻球和端点切换给标量一致连续性。内点及视界内部用[直接法 §§5–7](rotation-direct.md)的小盘估计和视界能量收缩。参数 $s_n$ 落在紧集，所有这些小能量常数可共用。由局部 $L^2$ 收敛得紧区上一致趋零。远端用边界稿 §§12、14 的共同 $O(r^{-1/2})$ 上界。因此 $\sup|\tau_n|\to0$，与 §4 至少一行的振幅下界矛盾。

故 $\mathcal D_*=\mathcal D(U_*)>0$，临界时同时有补零和非零极小映射，且 $s_*>\sqrt3/B$，否则 §3 直接排除后者。由临界场作试探，
$$
 m(p)\le m-(p_*-p)\mathcal D_*\quad(0<p<p_*).
$$
$m(p)$ 是仿射族下确界，凹且在右侧恒为 $m$。它在 $p_*$ 的左导数至少为 $\mathcal D_*$，右导数为零。此折点针对约化能量。未证明两类场具有相同 ADM 质量或形成动力学稳定的两相。

## 10. 分界随旋转改变时的连续性

固定 $h,Q_I$、两组行向量及对应的标量子空间。只改变 $J$。将 §7 的阈值写成 $s_*(J)$，取 $s_*(0)=+\infty$。翻转 $\psi,Y$ 可知阈值关于 $J$ 为偶函数。

**非零旋转。** 若保留问题在 $J_0\ne0$ 处的所有极小映射均正则，则
$$
 \lim_{J\to J_0}s_*(J)=s_*(J_0).
$$
先固定任意 $s>s_*(J_0)$，扩展问题的极小值严格低于保留问题。以 $\psi,Y$ 同时乘 $J/J_0$，在相同容许类中两类极小值都是 $J^2$ 的有限凹函数，因为仅磁能和扭转能同倍改变。故严格差在附近保持，给出阈值的上极限界。

反过来，取 $0<s<s_*(J_0)$。在 $(s,J_0)$ 所有极小映射均由保留解补零得到。假如存在 $J_n\to J_0$，使扩展问题在固定 $s$ 下有非零组的极小映射，反向缩放到 $J_0$ 后总能量变化趋零。由极小值连续性得到 $J_0$ 处的极小序列，再由 §9 的强收敛和正则极限论证得到 $\sup|\tau_n|\to0$，违反 §4。故附近只能有补零极小映射，这给出下极限界。这里正则性估计用于缩放前的极小映射，缩放只用于能量紧性。

**慢旋转极限。** 若保留问题在 $J=0$ 时的全部极小映射正则，则
$$
 \lim_{J\to0}s_*(J)=+\infty .
$$
固定任意有限的 $s>0$。静态极小值作下界，取静态保留极小映射，补入 $\psi=0$ 和 $Y=2J(3y-y^3)$。由 $x\ge0$，额外代价至多 $4J^2/h^3$。故沿 $J_n\to0$ 的极小映射，直接法紧性和下半连续性迫使极限为静态极小映射，总能量收敛且梯度强收敛。轴迹随 $J_n$ 收敛，由直接法的切片估计传递。再用 §9 排除非零组，即得阈值最终至少为 $s$。

特别地，保留组为空时，以上两条适用于任意固定的非零矩阵方向 $\beta$。这里没有求得 $s_*(J)$ 的数值或证明它对 $|J|$ 单调。

## 11. 结论、开放问题与核验

**实际一阶数据。** 对零电荷行，§4 的电磁积分相等与振幅间隙来自固定数据的极小性。§3 还使一整组势及其导数恒为零，§6 再把这个结果转化为非零电荷的正则邻域。局部一阶数据的全部像集仍未知。

**极小映射的选择。** §7 的分界把所有 $s>0$ 归入同一个变分商。对 $0<p<q$，任意两组相应极小映射满足 $\mathcal D(U_p)\ge\mathcal D(U_q)$，将两个极小性不等式相加即可。对任一非零的零电荷行，同时翻转其电磁势的符号保留能量和边界值，由此获得不同的约化场代表。未对离散对称性取商后的解数作额外主张。

**时空范围。** 在 §6 条件下，结合[四维重建](rotation-spacetime.md)与[因果论证](rotation-section.md)可沿前稿路线处理外区及指定未来端。在 §9 只证明临界非零极小映射存在，没有自动排除它的普通外轴坏点。后续需专门研究这一支。极端情形、一般维度有限旋转、任意矩阵处处正则及通用闭式解仍待解决。

**形式化核验。** 新增四个 Lean 模块，合计 23 项定理。

| 模块 | 已核验部分 |
| --- | --- |
| [DropGram](../LeanSmallProblems/BlackHoles/RotationDropGram.lean) | 任意有限指标的两线性形式联合平方界和标量方向估计 |
| [DropMetric](../LeanSmallProblems/BlackHoles/RotationDropMetric.lean) | 加权投影的严格余量及常数权投影的能量间隙 |
| [DropPhase](../LeanSmallProblems/BlackHoles/RotationDropPhase.lean) | 抽象仿射族的临界上确界、两侧判定、斜率排序与折点不等式 |
| [DropLimit](../LeanSmallProblems/BlackHoles/RotationDropLimit.lean) | 电磁平衡、补偿项、边界和回路估计的代数、给定紧性与间隙前提的共存结论 |

场方程到密度、投影容许性、极限识别、非零回路、开放性和时空应用含纸笔步骤。随附包含 Lean MCP 诊断、核心定理抽核和逐条公理报告。可在包根目录运行

~~~text
lake build
lake env lean checks/drop-axioms.lean
~~~

本文与前稿仍待独立复核，未认定文献优先权。
