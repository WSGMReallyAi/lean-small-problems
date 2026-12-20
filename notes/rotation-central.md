# 任意中心动量的旋转轴极限与最短性

**后续进展。** [任意维静态外区稿 §§12–13](rotation-dimension.md) 给出有限幅度角向判据，并证明整条曲线的所有中心同时角向极小当且仅当每段最短。

## 1. 两种极限共用一个谱值

沿用[几何曲线稿](rotation-profiles.md)的四维定常轴对称问题。非极端视界段长固定，允许任意有限的电磁场数、标量场数、实耦合矩阵、独立实电荷与角动量。无磁单极、轴子和标量势。研究普通外轴点放大所得的整条单位速靶测地线。

本稿允许**任意中心动量**、同一行的电势和磁势同时变化、能量比例变化。给定测地线 $\gamma$、沿线协变导数 $D_\tau$，用[靶空间稿](rotation-section.md)的曲率符号，取
$$
\begin{aligned}
 Q_\gamma(J)&=\int_{\mathbb R}\left(|D_\tau J|^2+
     \langle R(\gamma',J)\gamma',J\rangle\right)d\tau,\\
 \lambda_0(\gamma)&=\inf_{0\ne J\in C_c^\infty}
 \frac{Q_\gamma(J)}{\int_{\mathbb R}\operatorname{sech}^2\tau\,|J|^2\,d\tau}.
\end{aligned}\tag{1}
$$
$J$ 在这里指变分向量场。§§2–4 证明下确界有限，在能量完备化中取到，并且 $\lambda_0\le0$。

| 同一条有参数测地线 | 离轴紧支撑二阶稳定的充要条件 |
| --- | --- |
| 柱形极限 $\tau=\log\rho$ | $\lambda_0=0$ |
| 角向极限 $\tau=\log\tan(\theta/2)$ | $\lambda_0\ge-1/4$ |

另有三个非线性结论。§5 精确消去中心势。§§7–9 证明，所有电磁势恒定、允许任意标量漂移的纯中心测地线都每段最短，当且仅当**所有耦合行长度至多 $\sqrt3$**。§§10–11 用相同的回路排除部分带电磁运动的候选柱形极限。

**范围。** 覆盖上述两种模式中的全部单位速测地线。未证明每个坏点必产生其中一种模式。二阶稳定不足以推出极小性，本稿给出严格反例。时空解释依赖前稿，形式化范围见 §12。

## 2. 不需要除以中心动量的完整方程

设 $W=(L,T)$，$L=\log\sqrt{g_{\phi\phi}}$，$T=\sigma/2$，$e=(1,0)$。记 $a_i=(1,-\alpha_i),\ b_i=(1,\alpha_i)$，扭转势为 $Y$。靶度规为
$$
 |dW|^2+\sum_i(e^{-2a_i\cdot W}d\chi_i^2+
 e^{-2b_i\cdot W}d\psi_i^2)+\tfrac14 e^{-4L}\Theta^2,
 \qquad \Theta=dY-4\sum_i\psi_i\,d\chi_i .
$$
沿线用撇号表示导数，取归一化速度
$$
 x_i=e^{-a_i\cdot W}\chi_i',\quad y_i=e^{-b_i\cdot W}\psi_i',
 \quad z=\tfrac12e^{-2L}\Theta(\gamma'),\quad m=e^{-2L}z .
$$
这里 $m$ 是中心动量，与几何曲线稿的球内质量记号分开。中心坐标是循环变量。用 Euler–Lagrange 方程或[联络表](rotation-section.md)得到
$$
\boxed{\begin{aligned}
 W''&=-\sum_i(a_i x_i^2+b_i y_i^2)-2ez^2,\\
 x_i'&=(a_i\cdot W')x_i+2zy_i,\\
 y_i'&=(b_i\cdot W')y_i-2zx_i,\\
 z'&=2L'z,\qquad m'=0 .
\end{aligned}}\tag{2}
$$
例如 $(e^{-a_i\cdot W}x_i)'=2m\psi_i'$，$(e^{-b_i\cdot W}y_i)'=-2m\chi_i'$。前稿联络表采用负中心余标架，代入时其中心标架分量为 $-z$。两行交换项在 $(x_i^2+y_i^2)'$ 中抵消。因此 $|W'|^2+\sum(x_i^2+y_i^2)+z^2=1$ 由初值保持。

**反向构造。** 任取有限初始点和上述单位速度，从 (2) 解 $W,x,y,z$，积分两势及 $Y'=2e^{2L}z+4\sum\psi_i\chi_i'$ 即可。单位能量保证每个有限时间段上速度有界、各坐标有限，解延拓到整条实线。给定 $m\ne0$ 时初始 $z=m e^{2L}$，若 $L$ 固定须有 $|m|e^{2L}\le1$。允许调 $L$ 时任意实 $m$ 都能实现。这是靶初值问题的实现性。

## 3. 两端指数衰减与有效向量的严格限制

由 $L''=-\sum(x_i^2+y_i^2)-2z^2$ 和 $|L'|\le1$，右侧绝对值全线积分至多二。所以 $W'$ 有端极限，$x_i,y_i,z$ 平方可积，导数有界，故两端均趋零。记
$$
 v_N=W'(-\infty)=(\ell_N,g_N),\qquad
 v_S=-W'(+\infty)=(\ell_S,g_S).
$$
两向量范数为一。若 $m\ne0$，则 $|z|=|m|e^{2L}\to0$，$L$ 在两端趋于负无穷。由凹性 $\ell_N,\ell_S$ **都严格为正**，否则一端的单调方向矛盾。因此 $z$ 指数衰减。$m=0$ 时它恒为零。

**其余速度。** 看正端，记 $v=W'(+\infty)$。把 $(a_i,x_i),(b_i,y_i)$ 统一记为 $(d_j,p_j)$。若 $d_j\cdot v\ne0$，方程 $p_j'=(d_j\cdot W')p_j+f_j$ 中的 $f_j$ 指数衰减，系数最终严格离零。负系数从固定时刻向前积分，正系数从无穷远用有界终值反向积分，均得指数衰减。

对剩余下标集合 $D$，令 $\Pi$ 投影到其 $d_j$ 张成的空间。量 $|\Pi W'|^2+\sum_{j\in D}p_j^2$ 趋零，其导数中内部项抵消，只剩
$$
 2\left\langle\Pi W',-\sum_{j\notin D}d_jp_j^2-2ez^2\right\rangle
 +2\sum_{j\in D}p_j f_j .
$$
这也是指数小量。积分后所有速度分量按指数趋近端值，$W$ 与其渐近直线之差也指数衰减。负端同理。速率可依赖具体曲线。

**回到轴上。** [前稿 §§8–9](rotation-profiles.md)给正线密度端 $\ell=(|p|^2-1)/(1+|p|^2)$，$\kappa=1-\ell$。故 $m\ne0$ 时必有 $|p|>1$，$0<\kappa<1$。角向两端分别成立。柱形两半轴都只读取 $N$ 端。若最大行长至多一，凸包条件已排除这种带正线密度的非零中心动量候选。

## 4. 加权谱值的存在与两种阈值

沿 $\gamma$ 取平行正交标架，以 $u$ 表示 $J$ 的分量，令 $B$ 为 (1) 的曲率二次型矩阵，$\omega=\operatorname{sech}^2\tau$。$B$ 有界且
$$
 B(\tau)\succeq -C e^{-c|\tau|} I .
$$
事实上在齐性正交标架中，纯平直速度的曲率二次型是非负平方和，见[曲率公式 §3](rotation-section.md)。单位球上曲率多项式有界且 Lipschitz，由 §3 即得。换正交标架不影响下界。

记 $N(u)=\int\omega |u|^2$。由 $[-1,1]$ 上取一点控制其值，再沿线积分导数，有 $|u(\tau)|^2\le C_0(N(u)+(1+|\tau|)\|u'\|_2^2)$。故负部在充分远尾部贡献至多 $\frac12\|u'\|_2^2+C_1N(u)$，中部由 $C_2N(u)$ 控制。取充分大 $c_0$，则
$$
 Q_\gamma+c_0 N\ \ge\ \tfrac12\|u'\|_2^2+N+\int u^{\mathsf T} B_+ u .
$$
在此范数完成紧支撑光滑函数。完备化可视为局部 $H^1$ 函数，因为导数、加权函数和 $B_+^{1/2}u$ 的三个极限在紧区间上一致识别。嵌入 $L^2(\omega\,d\tau)$ 紧，由局部紧性和上述增长界给出一致小尾部。直接法在 $N=1$ 取到最小值。对应自伴算子具有紧预解式，负特征值仅有限个。取 $\gamma'$ 乘越来越长的截断，曲率项为零，导数代价趋零，故 $\lambda_0\le0$。

**阈值。** [前稿 §2](rotation-prism.md)的柱形长柱截断给 $Q_\gamma\ge0$。角向取 $\ell=\log r$，把扰动写成 $e^{-\ell/2}u$，径向积分化为 $\int\omega(|u_\ell|^2+|u|^2/4)$。取长平台可任意降低导数项的相对代价。因此两种二阶稳定分别等价于 $Q_\gamma\ge0$ 和 $Q_\gamma+N/4\ge0$，即 §1 的判据。若同一分离式中径向权换为 $e^{a\ell}$，对应常数为 $a^2/4$，未假定高维时空必有此分离式。

**有限区间检验。** 在 $[-R,R]$ 上解 $-u''+Bu=\lambda\omega u$，两端取零。最低特征值随 $R$ 增大单调降到 $\lambda_0$，由零延拓与紧支撑稠密性即得。有限区间严格低于阈值可确认失稳，高于阈值还不能确认全线稳定。

## 5. 不作线性化也能消去中心势

任取紧支撑改变量 $W\mapsto W+h,\ \chi\mapsto\chi+f,\ \psi\mapsto\psi+g$，写 $h_0=e\cdot h$。在包含支撑的有限区间 $I$ 保持所有端点不变，定义
$$
 r=e^{4L},\quad M_I=\int_I r,\quad H=\int r(e^{4h_0}-1),
 \quad A=\sum_i\int(\psi_i'f_i-\chi_i'g_i-g_i f_i') .
$$
分部积分后，新中心一形式的积分为 $2m M_I+4A$。Cauchy 不等式给出精确代价，取新中心速度密度正比于 $r e^{4h_0}$ 即可达到。故中心部分的最小能量差为
$$
\begin{aligned}
 \frac{(m M_I+2A)^2}{M_I+H}-m^2 M_I
 &=4m A-m^2H+\frac{(2A-mH)^2}{M_I+H}.
\end{aligned}\tag{3}
$$
区间扩大时最后一项单调不增。记 $M=\int_{\mathbb R}r$，$m\ne0$ 时 $m^2 M=\int z^2\le1$，$m=0$ 时允许 $M=\infty$，对应分式按零处理。

令 $\Delta E_{\rm base}$ 表示对平直及电磁能量逐点作新旧之差后积分，支撑紧。由 (3) 得到**整条测地线每个紧段最短的充要条件**
$$
 \boxed{\quad
 \Delta E_{\rm base}+4m A-m^2H+\frac{(2A-mH)^2}{M+H}\ge0
 \quad\text{对所有 }h,f,g.\quad} \tag{4}
$$
严格负值可在有限区间恢复成更低能量的路径。反之有限区间上有更短路径时，匀速重参数化，固定端点的 $H^1$ 变化可光滑紧支撑逼近，能量差保持严格为负，扩大区间到全线只会更小。此处没有相减两个无穷总能量。

由长柱替换，(4) 也等价于柱形极限对全部离轴紧支撑替换极小。它对角向极小性充分。对于任意行的非线性问题，(4) 仍是函数不等式，尚未化成有限矩阵条件。

## 6. 用坐标展开复核中心项

记 $h=\delta W,\ f_i=\delta\chi_i,\ g_i=\delta\psi_i$，
$\eta=\delta Y-4\sum\psi_i f_i$，
$B=\sum(\psi_i'f_i-\chi_i'g_i)$，
$F=\sum g_i f_i'$。在坐标直线变分下，$\Theta$ 沿参数方向的值依次增加 $\epsilon(\eta'+4B)-4\epsilon^2F$。将它代入 $e^{-4L}\Theta^2/4$，得到二次项
$$
 \boxed{\frac{(\eta'+4B-8mr h_0)^2}{4r}
               -8m^2r h_0^2-4m F .} \tag{5}
$$
补齐所有分量后，积分与 (1) 中的协变二次项相等，因为背景为测地线、端点固定。具体地，须再加平直项 $|h'|^2$ 与逐势求和的
$$
 e^{-2d\cdot W}\big[(u')^2-4(d\cdot h)X'u'+2(d\cdot h)^2(X')^2\big],
$$
这里 $(d,X,u)$ 取 $(a_i,\chi_i,f_i)$ 或 $(b_i,\psi_i,g_i)$。角向另加
$$
 \frac{\operatorname{sech}^2\tau}{4}
   \left(|h|^2+\sum e^{-2d\cdot W}u^2+\frac{\eta^2}{4r}\right).
$$
柱形时先消去 $\eta$，(5) 第一项的全线积分下确界为
$$
 \frac{\left(2\int B-4m\int r h_0\right)^2}{M}.
$$
证明与 §5 的区间扩张相同，也可与 (3) 的二次项逐项核对。$m=0$ 时恰为[上一稿 §4](rotation-interaction.md)的单项修正。$m\ne0$ 时，$-4m F$ 的积分等于 $2m\sum\int(f_i g_i'-g_i f_i')$，可正可负。只更换旧公式中的能量比例会漏掉它。

因此上一稿用正定电磁能量作消元的推导不直接沿用。本稿改在平行标架中保留全部变分方向，用加权最低特征值检验同一个符号问题。新旧谱值的数值归一化不同，零中心动量时的稳定性判断一致。

## 7. 纯中心测地线都二阶稳定

这里的纯中心族指电磁势恒定、中心动量非零，允许平直标量漂移。将常势平移到零，用中心位置、等距伸缩和方向选择作规范化，整族为
$$
 \boxed{\begin{aligned}
 L&=-\tfrac12\log\cosh(2l\tau),\qquad T=b\tau,\\
 Y&=\tanh(2l\tau),\qquad \chi_i=\psi_i=0,\\
 &l>0,\qquad l^2+|b|^2=1 .
 \end{aligned}} \tag{6}
$$
这里 $m=l$。确实 $L'=-l\tanh(2l\tau)$，$z=l\operatorname{sech}(2l\tau)$，直接满足 (2)。反向用 $T''=0$ 及 $L''=-2(l^2-(L')^2)$ 积分。若 $m<0$ 可反向参数。零中心且电磁势恒定时只是平直直线，已由平直投影保证最短。

**二阶结论。** 任意耦合矩阵下 (6) 都有 $\lambda_0=0$。由[曲率展开 §3](rotation-section.md)，当切向量的电磁分量为零时，所有不定号的行间项都消失。具体取平直分量 $H=W'$，中心标架分量 $t=-z$，变分方向为 $(K,u_i,v_i,s)$，则
$$
\begin{aligned}
 \langle R(\gamma',J)\gamma',J\rangle
   ={}&\sum_i\big[(a_i\cdot H)u_i+t v_i\big]^2\\
   &+\sum_i\big[(b_i\cdot H)v_i-t u_i\big]^2
      +4(e\cdot H\,s-e\cdot K\,t)^2 .
\end{aligned}
$$
所以 $Q_\gamma\ge0$，再用 §4 中沿切向的截断。即使整个靶中存在正截面曲率，这个结论仍成立。

**更强的问题。** 每个紧段都最短要求允许大幅改变电磁势的竞争。以下证明，给定整个耦合矩阵，(6) 中任意漂移、任意紧段都最短，当且仅当所有行长不超过 $\sqrt3$。必要性是对整族的，不能理解为超界后每条纯中心曲线都不最短。

## 8. 任意多个回路可以集中到一行

固定 (6) 的一段及任意竞争路径。两端所有电磁势为零。保持该竞争路径的 $W$，对每行取有向面积与代价
$$
 A_i=\int\psi_i\chi_i',\qquad
 E_i=\int\left(e^{-2a_i\cdot W}(\chi_i')^2+
                     e^{-2b_i\cdot W}(\psi_i')^2\right).
$$
写 $A=\sum A_i$，$E=\sum E_i$。当 $A=0$ 可将所有电磁势置零。若 $A\ne0$，至少存在一行 $j$ 使
$$
 A_j\ne0,\qquad |A|E_j\le |A_j|E .
$$
否则对非零面积行求和，和 $|\sum A_i|\le\sum|A_i|$ 矛盾。取 $s=\sqrt{|A/A_j|}$，只保留第 $j$ 行，将其两势分别乘 $s$ 与 $\operatorname{sgn}(A/A_j)s$。新面积为 $A$，新电磁代价不超过 $E$。所有情形再令
$$
 \widehat Y'=Y'+4\left(\sum\widehat\psi_i\widehat\chi_i'-\sum\psi_i\chi_i'\right).
$$
两端 $Y$ 保持不变，中心一形式逐点保持。没有要求不同位置能独立选择一行，同一条路径全程只用同一个标签。

**充分性。** 若所有 $|\alpha_i|\le\sqrt3$，每个如此选出的单行靶都是完备单连通、截面曲率非正的空间。可直接用上一稿所引[曲率公式](rotation-section.md)：单行中平方外的剩余项是 $(3-|\alpha_i|^2)(x_i n_i-y_i m_i)^2$。Cartan–Hadamard 定理给出单行内每段最短。$A=0$ 时也可直接用无电磁势的双曲平面与标量欧氏空间的乘积。由面积集中，多行竞争者同样不能降低能量，含临界等号。

更一般地，若两端有一组标签的势值相同，把该组常值平移到零后，上述论证可只对这组施行。其它标签不变，故在一次紧段比较中，端点没有净变化的标签至多需要保留一个。这是对任意中心动量的非线性降维。

## 9. 超过阈值时的显式更短路径

若有一行长度 $A>\sqrt3$，令标量漂移沿该行，写其单位方向为 $n$，$b=dn$。先对一般 $l,d>0$ 假定
$$
 l^2+d^2=1,\qquad Ad\ge l,\qquad Al>1+d . \tag{7}
$$
在 (6) 上取参数端点 $-R,R$，原长度为 $2R$。以 $(L,T\cdot n)$ 记平面坐标，端点分别为 $(-lR+O(1),\mp dR)$。选充分小的 $0<x<1$ 使
$$
 A^2x<2(Al-d-1),\qquad
 c=\sqrt{(l-Ax)^2+(d+x)^2}+x<1 .
$$
第二个不等式由第一个平方展开得出。依次在下列四点改变一种势，点间沿平直线段走，势保持常数。

| 地点 | 动作 |
| --- | --- |
| 左端点 | $\chi$ 从零增至一 |
| $(-AxR,xR)$ | $\psi$ 从零变到 $-\Delta Y/4$ |
| $(-AxR,-xR)$ | $\chi$ 从一回到零 |
| 右端点 | $\psi$ 回到零 |

在势变化时令 $dY=4\psi\,d\chi$，于是中心代价为零，第三步给出所需全部位移 $\Delta Y$。电、磁势变化的长度系数分别为 $e^{-L+A(T\cdot n)}$、$e^{-L-A(T\cdot n)}$。第一步和末步由 $Ad\ge l$ 保证系数有界，中间两步系数都为一。因 $|\Delta Y|\le2$，这四段的总长度为 $O(1)$。三段平直路长之和为 $2cR+O(1)$。故充分大而有限的 $R$ 已严格缩短路径。

**选参。** 取 $l=A/\sqrt{1+A^2},\ d=1/\sqrt{1+A^2}$。此时 $Ad=l$，且 $Al>1+d$ 等价于 $A^2-1>\sqrt{1+A^2}$，对 $A^2>3$ 恰好成立。结合 §8 即得精确分界。§7 保证这条曲线仍通过所有二阶检验。

## 10. 带电磁运动的端点与更短竞争者

设 $m\ne0$。由 §2 的两个平移常数，作一次靶等距平移，选择规范
$$
 e^{-a_i\cdot W}x_i=2m\psi_i,\qquad
 e^{-b_i\cdot W}y_i=-2m\chi_i .
$$
平移 $\psi$ 时同时平移 $Y$ 以保持 $\Theta$。直接求导得到
$$
\begin{aligned}
 2m(\chi_i\psi_i)'&=x_i^2-y_i^2,\\
 T'-2m\sum_i\alpha_i\chi_i\psi_i&=\text{常向量},\\
 L'+mY-2m\sum_i\chi_i\psi_i&=\text{常数}.
\end{aligned}\tag{8}
$$
所有势在两端都有有限极限。为证明这一点，在一端取向外参数 $s\to\infty$，$W=-s(\ell,g)+O(1)$，$\ell>0$。对一行记 $a=\ell-\alpha_i\cdot g,\ b=\ell+\alpha_i\cdot g$。若两者都正，直接积分速度。若 $a\le0$，则 $b=2\ell-a>0$，且 $\psi_i=e^{-a_i\cdot W}x_i/(2m)\to0$。最初有 $\chi_i=O(e^{ks})$，$k=-a$。由两条一阶方程
$$
 \psi_i=O(e^{-(2b-k)s}),\qquad
 |\partial_s\chi_i|=O(e^{(k-4\ell)s}).
$$
这里第一式从无穷远积分，$2b>k$。若 $k\ge4\ell$，将增长指数换为 $k-2\ell$ 仍成立，包括临界线性增长。有限次后导数可积。$b\le0$ 时交换两势。最后用 (8) 控制 $Y$。

**联合限制。** 设两端均满足 $|\alpha_i\cdot g|\ge\ell$ 对每一行成立。每行至少一势在该端趋零，故 $g_S=-g_N$，$\ell_N=\ell_S=l$。在单标签问题，若两端都能写成[前稿](rotation-profiles.md)的有效向量 $p$，$1<|p|\le A=|\alpha|$，这个条件自动成立，因为 $2A|p|>|p|^2-1$。下一节只对已验证上述端条件的曲线应用回路。

## 11. 让回路同时保留所有端点数据

记 $g_N=dn$，$d>0$，$|n|=1$。在 §10 联合限制下，令
$$
 A=\max_i|\alpha_i\cdot n|,\qquad
 \boxed{Al>1+d.}\tag{9}
$$
取达到最大值的标签。逐行按需要交换电、磁角色，使其投影为正。这是记号和坐标变换：交换 $\chi_i,\psi_i$ 时给新磁势加负号、令 $\alpha_i\mapsto-\alpha_i$，同时 $Y\mapsto Y-4\psi_i\chi_i$，保持中心一形式。

在两端参数 $-R,R$，平直坐标与 §9 相差 $O(1)$。由 §10，所有势的端值一致有界。先在左端调整其余行电势到右端目标值，右端再补其余行磁势，按 $dY=4\sum\psi_i\,d\chi_i$ 记录已贡献位移。所需代价有界，因为各行投影乘 $d$ 均不小于 $l$。

在选中行记起止两势为 $(x,y),(X,Y_1)$，剩余扭转位移为 $D$。按 §9 的四个地点依次取
$$
 \chi\to U=X-1,\quad \psi\to V=D/4-y(U-x),\quad
 \chi\to X,\quad \psi\to Y_1 .
$$
这些数均有界，$4[y(U-x)+V(X-U)]=D$。因此仍有严格更短的竞争者，**不要求背景电磁势恒定**。这里 §9 的两个中间点位于 $n$ 方向，其余正交坐标可取零。

**和旧条件相容的排除例。** 单行且两端均有前述 $p$ 时，(9) 等价于 $|p|>(A+1)/(A-1)$。当 $A>1+\sqrt2$，取 (6) 的 $l=(A^2-1)/(1+A^2)$，$d=2A/(1+A^2)$，$n=\alpha/A$。则 $p_N=\alpha,p_S=-\alpha$，通过凸包、线密度、两极乘积及联合源检验，也通过全部二阶检验，仍不能是极小映射的柱形极限。柱形实际只读取 $N$ 端，不能从前稿自动断言其辅助 $S$ 端也在凸包内。角向极小性不能仅凭非最短性排除。

## 12. 本轮结论和形式化范围

| 能回答的问题 | 需要的量和适用条件 |
| --- | --- |
| 判定两种极限的二阶稳定 | 任意中心动量和能量比例，使用同一个 $\lambda_0$ |
| 判定每段最短 | 任意中心动量用 (4)，仍需检验所有函数扰动 |
| 判定整族纯中心线都最短 | 只看最大行长，阈值为 $\sqrt3$ |
| 排除部分混合柱形极限 | (8) 的端点约束及 (9) 的严格回路条件 |

**核验。** 新增六个模块，共 37 项自写定理。

- [RotationAxisMomentum](../LeanSmallProblems/BlackHoles/RotationAxisMomentum.lean) 七项。中心量导数、交换项、能量和慢分量抵消、端值与纯中心速度代数。
- [RotationAxisCenter](../LeanSmallProblems/BlackHoles/RotationAxisCenter.lean) 七项。中心能量差、扩区间单调性、二阶配方和有向面积项。
- [RotationAxisJacobi](../LeanSmallProblems/BlackHoles/RotationAxisJacobi.lean) 七项。给定下确界的两种阈值等价、切向截断的数值推论、径向和尾部估计代数。
- [RotationAxisArea](../LeanSmallProblems/BlackHoles/RotationAxisArea.lean) 五项。任意有限行的有向面积集中及缩放因子的存在。
- [RotationAxisShortcut](../LeanSmallProblems/BlackHoles/RotationAxisShortcut.lean) 五项。严格缩短、参数选择及与有效向量条件相容的实例。
- [RotationAxisScattering](../LeanSmallProblems/BlackHoles/RotationAxisScattering.lean) 六项。端点守恒、衰减指数改善、单行范围和四段位移恢复。

全仓构建、Lean MCP 诊断和逐项核验通过，新增定理仅使用标准三公理。客户端在输出结果后有事件循环清理警告。全仓另有无关旧模块的占位证明警告。

**分析边界。** 从靶度规到方程、渐近与紧性、加权谱实现、曲率几何、非线性路径与时空极限的对应仍是纸笔论证，待独立复核和人工核对。未作优先权判断。尚缺中间尺度的极限分类、一般角向非线性检验及真实轴迹的联合控制。尚未得到一般耦合矩阵的全部正则时空或通用闭式解。
