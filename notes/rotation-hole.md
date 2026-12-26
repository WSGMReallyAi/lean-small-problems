# 非极端黑洞的质量可以恰好缺一个内点

**后续推广。** [任意有限或可数无穷个缺失质量](rotation-stair.md) 给出同一势的多点构造、单标量的一般结构及光滑极端解无法全部补回的反例。

## 1. 问题与结论

沿用[临界值稿](rotation-prior.md)和[静态边界稿](rotation-range.md)的归一化。固定 $D\ge4$、耦合、非零通量和无穷远标量值零。只改变解，允许视界面积和非极端参数随质量变化。考虑静态、球对称、物质场继承对称、渐近平坦且视界光滑的非极端外区。取一个渐近平坦端，标准球面轨道和一个正面积连通视界，不作额外离散商。记全部质量为 $\mathscr M$，零参数作用量下确界为 $w=w(0)$，令
$$
 B_{\rm miss}=(w,\infty)\setminus\mathscr M.
$$

**反例定理。** 取单实标量，固定正有效势
$$
 \phi(T)=\frac1{16}+\frac{15}{16}\left(1-\left(\frac{5T}{12}\right)^9\right)^2 .
$$
则
$$
 \boxed{\quad w<2,\qquad \mathscr M=(w,2)\cup(2,\infty),\qquad B_{\rm miss}=\{2\}.\quad}
$$
这是解析多项式，所有下水平集紧。一个纯电 Maxwell 场就能实现它。四维单位电荷时，项目的 $M$ 是通常几何单位 ADM 质量的两倍，缺失点对应 $M_{\rm ADM}=1$。同一读数有光滑极端常标量解。若允许极端解，这个内点就补上了。

**适用范围。** §§3–6 给出一类含驻点的单谷势的完整二分判据。§7 用两个只涉及势的估计确定缺失点确实发生。§8 把一个反例推广到无穷多个次数、任意有限场数和四维电磁混合。§9 说明文献和 Lean 各自覆盖的部分。本文是供复核的分析证明稿。

这回答了普遍区间命题。单标量或紧下水平集情形的零维上界容许真实缺失点，不能一律加强为空集。没有得到任意多谷势缺失点数目的上界，也没有判定一般多标量的每个候选值。

## 2. 外区方程和质量单位

取拉氏量 $R_g-|\partial U|^2/2-\sum W_{ij}(U) F_i^{\mu\nu}F_{j,\mu\nu}$。无宇宙学常数和标量自势。记 $\gamma=2(D-3)/(D-2)$，$T=\sqrt\gamma U$。固定通量后
$$
 \phi(T)=\gamma(Q^{\mathsf T} W^{-1}Q+P^{\mathsf T}WP),\quad W=W(T/\sqrt\gamma).
$$
这里只在四维使用二形式的球对称磁荷。纯电 $Q=1$ 时可取 $W(U)=\gamma/\phi(\sqrt\gamma U)$，在每个有限点光滑正定。

按[任意维径向重建 §§9–10](rotation-dimension.md)及[静态边界稿 §2](rotation-range.md)，从无穷远 $y=0$ 走向视界 $y=\infty$。用 $Z=(X,T),\,B=e^{X/2},\,V=e^{-X}\phi,\,t=X',\,e=(1,0)$。对 $h>0$ 有
$$
 Z''=2\nabla V,\quad Z(0)=0,\quad Z'(\infty)=he,
 \qquad t^2+|T'|^2=h^2+4V .
$$
令 $x=X-hy$，要求 $x,T$ 有有限极限，记作 $x_H,c$。质量 $M=t(0)$，标量初速度 $S=T'(0)$，面积半径的 $D-3$ 次幂为 $H=h e^{x_H/2}$。于是
$$
 t'=-2V,\quad T''=2\nabla\phi/B^2,\quad
 B''=(h^2-|T'|^2)B/4,\quad M^2+|S|^2=h^2+4\phi(0).
$$
特别地 $t>h,\ X\ge hy,\ B(0)=1,\ B'(0)=M/2$。由
$$
 (e^{-hy/2}(B'+hB/2))'=-e^{-hy/2}B|T'|^2/4
$$
得到 $h\le H\le(M+h)/2$。面积变量 $R=B/A$，其中 $A=2\sinh(hy/2)/h$，因 $(B'A-BA')'=-AB|T'|^2/4$ 且初值 $-1$，全外区无面积坐标折返。

以下先取 $\phi(0)=1$。若 $\phi'(0)=0$，常标量解为
$$
 T=0,\quad B=\cosh(hy/2)+(M/h)\sinh(hy/2),\quad M=\sqrt{4+h^2}.
$$
它覆盖 $(2,\infty)$。$h=0$ 的相应极限是 $B=1+y$。

## 3. 如何得到下端附近的真解

这里重述[固定耦合稿 §4](rotation-fixed.md)与[静态边界稿 §§3–4](rotation-range.md)的论证，使反例不依赖缺失集维数定理。固定起点零，在局部绝对连续路径上定义
$$
 I_h=\int_0^\infty\left(|Z'-he|^2/4+V(Z)\right)dy,\qquad w=\inf I_0 .
$$
任意有限光滑正则曲段按 $|Z'|=2\sqrt V$ 重参数化，代价为 $\int\sqrt V\,|dZ|$。末点保持标量不动，取 $B'=\sqrt{\phi(T)}$，尾代价恰为 $2\sqrt V$。故 $w\le2$，而起点小球上的正下界和离球距离给 $w>0$。

沿真解 $V\to0$，有限段应用上式再取极限。用 §2 的守恒律，
$$
 (2tV)^2 - V|Z'|^2(t^2-h^2)=Vh^2|T'|^2\ge0 .
$$
故光学长度密度至多 $-(\sqrt{t^2-h^2})'$，得到 $M\ge\sqrt{w^2+h^2}>w$。

**逼近下端。** 每个 $h>0$ 极小化 $I_h$。零参数试验路径加 $hye$ 给 $\inf I_h\le w$。取 $Z'-he$ 的弱 $L^2$ 极限，积分固定起点后逐点收敛，弱下半连续性和 Fatou 给极小解。紧支变分给光滑方程。记尾作用量为 $F(y)$，从 $y$ 起冻结 $(x,T)$ 得 $F(y)\le V(y)/h$，从而 $F'\le-hF$。对连续单位区间上的导数用 Cauchy 不等式并求和，得 $x,T$ 有有限极限。方程右端为 $O(e^{-hy})$，故 $Z'-he=O(e^{-hy})$，守恒常数为 $h^2$。

令 $\rho=e^{-hy/2}$，有 $\Delta_{\rm rad}(x,T)=8h^{-2}\nabla V(x,T)$。径向导数为 $O(\rho)$，原点没有点源，圆盘内椭圆正则性给光滑径向延拓，满足非极端重建条件。最后积分守恒律与 $t'$ 得
$$
 I_h=M_h-h-h\log(H/h),\qquad
 0<M_h-w\le h\left(1+\log\frac{\sqrt{4+h^2}+h}{2h}\right)\longrightarrow0 .
$$

## 4. 用视界值控制所有分支

从本节起先假设单标量、正光滑势满足下列形状条件，其中 $L>0$。
$$
 \phi(0)=1,\quad \phi'(0)=\phi'(L)=0,\qquad
 \phi'<0\ \text{于 }(-\infty,0)\cup(0,L),\quad
 \phi'>0\ \text{于 }(L,\infty).
 \tag{A}
$$
这里零是单调段中的水平驻点。与[前稿 §10](rotation-floor.md)的严格斜率条件不同，不能直接假设每个视界值都会过零。

**全分支控制。** 写 $p=(T-L)_+$。由方程，$(p^2T')'=2p(T')^2+p^2T''\ge0$，而 $p^2T'$ 在两端为零。于是 $(p^3)'=0$，故 $T\le L$。现在 $T''\le0$，所以 $0\le T'\le S$。非常数解必有 $S>0$。若达到 $L$，则导数为零，局部唯一性迫使常值。若视界极限 $c=L$，下文的圆盘唯一性也迫使常值。故非常数解满足
$$
 0<T(y)<c<L,\qquad T'(y)>0\quad(y>0).
$$

**视界值与零分离。** $B$ 递增，从 $y$ 积到视界得
$$
 T'(y)^2=4\int_y^\infty\frac{-\phi'(T)T'}{B^2}\,ds
 \le\frac{4(\phi(T(y))-\phi(c))}{B(y)^2}.
$$
约束给 $B'^2\ge\phi(c)+h^2 B^2/4$，故 $B\ge1+y\sqrt{\phi(c)}$。令 $K_c=\sup_{0<T\le c}(-\phi'(T)/T)$。由 (A)，$\phi''(0)=0$，故 $K_c\to0$。分部积分和 Hardy 不等式给
$$
 \int T'^2=\int\frac{-2T\phi'(T)}{B^2}
 \le\frac{2K_c}{\phi(c)}\int\frac{T^2}{y^2}
 \le\frac{8K_c}{\phi(c)}\int T'^2.
$$
积分全在正半轴。最后一步由对 $T^2/y$ 求导积分和 Cauchy 不等式，边界项消失。因此每条非常数解都满足 $8K_c\ge\phi(c)$，即 $c$ 有统一正下界。另由 $B^2\ge e^{hy}$ 把 $-T''$ 乘 $y$ 积分，得到 $c\le2\sup_{[0,L]}|\phi'|/h^2$，故 $h$ 有统一上界。

## 5. 每条分支的左端质量都是二

令 $r=e^{-hy/2}/H,\ Y=x-x_H$。从视界向外，求圆盘径向方程
$$
 (Y,T)''+r^{-1}(Y,T)'=8e^{-Y}(-\phi,\phi'),\quad
 (Y,T)(0)=(0,c),\quad (Y,T)'(0)=0 .
$$
先乘 $r$ 积分，再除 $r$ 积分，短区间的积分算子 Lipschitz 常数为 $O(r^2)$，给唯一性和对 $c$ 的连续依赖。离开零点用通常 ODE 理论。取 $c\in(0,L)$，只保留在解仍正则时存在首次 $T(b)=0$ 的视界值，记其集合为 $O$。过零前 $(rT')'<0$，过零横截，故 $O$ 开且 $b(c)$ 连续。由 §2 和反变换 $x=Y(r)-Y(b)$，
$$
 H=1/b,\quad h=e^{Y(b)/2}/b,\quad M=h(1-bY'(b)/2).
$$
这些数据给出全部非常数解。反向构造的守恒常数由圆心正则性确定。

**左端不能留在正参数。** 任取 $c_*\in O$，沿其连通分量令 $c\downarrow c_0=\inf(\text{该分量})$。§4 给 $0<c_0<c_*<L$ 和 $h$ 有界。若子列 $h\ge\delta>0$，则 §2 给 $H$ 上下有界且远离零。故 $b$ 也如此，$Y(b)=2\log(h/H)$ 有界。单调性把整个区间上的 $Y,T$ 限在同一紧集，径向积分式给导数有界。抽取 $b$ 收敛子列，由连续依赖及末端的一致局部延拓，极限在有限正半径过零。由横截性 $c_0$ 属于同一开分量，矛盾。故 $h\to0$。

**极限只能是常标量。** 回到 $y$，沿任意子列再取 $(M,S)$ 收敛。因 $0\le T\le c_*$，$0\le X\le My$，速度有界，得到每个紧段上收敛的全半轴零参数解。若极限 $M<2$，则 $S>0$，$T$ 单调趋于 $d\in(0,c_*]$，故 $\phi'(d)<0$。此时 $B''\le0$，$B\le1+y$，最终 $T''\le-\eta/(1+y)^2$，其中 $\eta>0$。积分得 $T'\ge\eta/(1+y)$，违反有界性。故 $M\to2,\ S\to0$，紧段极限为 $T=0,\ B=1+y$。这与 $c\ge c_0>0$ 相容，因为视界在无限远。

## 6. 从完整质量问题到一次临界射击

**二分定理。** 满足 (A) 时，
$$
 (w,2)\cup(2,\infty)\subseteq\mathscr M\subseteq(w,\infty).
$$
事实上，给定 $w<m<2$，由 §3 取一个质量小于 $m$ 的解。它非常数，沿 §5 的同一分量向左走，质量连续趋于 $2$，由介值定理得到目标。无需分支整体连通或质量单调。$m>2$ 用常标量解。若 $w=2$，已是完整区间。若 $w<2$，只需判定 $2$ 本身。

**临界取值的充要条件。** 对 $M=2$，非常数解必须 $S=h$。设 $\xi=hy,\ F=hB$，点表示对 $\xi$ 求导。以 $h>0$ 为唯一参数，求
$$
 \ddot F=(1-\dot T^2)F/4,\quad \ddot T=2\phi'(T)/F^2,\qquad
 (F,\dot F,T,\dot T)(0)=(h,1,0,1).
$$
将首次到 $T=L$ 记作越过，首次到 $\dot T=0$ 记作转向。则
$$
 \boxed{2\in\mathscr M\quad\Longleftrightarrow\quad
 \text{存在 }h>0\text{ 使射击没有在有限时间先越过。}}
$$
右侧允许先转向。理由如下。

两种首次事件不可能同时发生，否则唯一性强迫 $T=L$ 恒定。各自横截，参数集开。事件前 $0<\dot T\le1,\ F\ge h+\xi,\ \ddot F\le F/4$，有限时间无爆破。对大 $h$，总速度损失至多 $2\sup_{[0,L]}|\phi'|/h<1/2$，必越过。若有转向，正半轴连通性给一个两事件都无的参数。

若两事件都无，$T$ 单调有界且 $\dot T\to0$。直接求导得 $4\dot F^2=F^2(1-\dot T^2)+4\phi(T)$。故 $X=2\log(F/h)$ 恢复 §2 的方程，$t\to h$。由 $t'=-2V$ 得 $X\ge hy$，于是 $T''$ 和 $X''$ 为 $O(e^{-hy})$。同 §3 得正则视界。反向由 §4 立即成立。此判据无需预先找到目标解，但没有保证对任意光滑输入能有限步判定无限存活。

## 7. 让缺失点出现的两个充分条件

在 (A) 下设
$$
 0<L<\pi,\qquad a=\sqrt{\phi(L)}<\cos(L/2),\qquad
 \mathcal D=4\int_0^L\frac{-\phi'(T)}{T^2}\,dT\le1 .
$$

**低于二。** 在光学长度中换元 $\rho=e^{-X/2},\ \theta=T/2$，得到
$$
 \sqrt V\,|dZ|=2\sqrt\phi\sqrt{d\rho^2+\rho^2d\theta^2}.
$$
在这个平面取从极坐标 $(1,0)$ 到 $(\epsilon,L/2)$ 的直线段。线段留在扇区内且避开原点，故 $\phi\le1$。然后沿 $T=L$ 径向走向原点。由 §3，
$$
 w\le2\left(\sqrt{1+\epsilon^2-2\epsilon\cos(L/2)}+a\epsilon\right)<2
$$
对充分小的 $\epsilon>0$ 成立。确切地，取 $a\epsilon<1$ 且 $(1-a^2)\epsilon<2(\cos(L/2)-a)$。

**取不到二。** 假定非常数解有 $M\ge2$。由初始约束和 §4，$0<T'\le S\le h$，故 $B''\ge0,\ B\ge1+y$。因此 $T\le Sy<SB$。用 §4 的积分式在 $y=0$ 处得到
$$
 S^2=4\int_0^\infty\frac{-\phi'(T)T'}{B^2}\,dy
 <4S^2\int_0^c\frac{-\phi'(T)}{T^2}\,dT
 \le S^2\mathcal D .
$$
严格号来自每个有限正 $y$ 上的严格比较，所以 $\mathcal D=1$ 也足够排除。常标量分支要求 $M>2$。合并 §6 即得单点缺失。

**显式选参。** 令 $L=12/5,\ d=15/16$，取
$$
 \phi_p=1-d+d(1-(T/L)^p)^2,\qquad p\ge9\ \text{为奇整数}.
$$
它满足 (A)，且 $a=1/4<7/25=1-(6/5)^2/2\le\cos(6/5)$。代入 $u=T/L$ 直接积分，
$$
 \mathcal D=\frac{8dp}{L^2}\left(\frac1{p-2}-\frac1{2p-2}\right)
 =\frac{4dp^2}{L^2(p-2)(p-1)}\le\frac{3375}{3584}<1.
$$
最后一步因 $p/(p-2),p/(p-1)$ 都递减。$p=9$ 可取 $\epsilon=1/20$。

## 8. 同一耦合下的多变量联合像

任取有限个标量，把第一坐标仍写成 $T$，其余写成 $z$。设 $\Phi(T,z)=\phi_p(T)+z^{\mathsf T}Cz$，$C$ 为常对称半正定矩阵。任取正整数个 Maxwell 场及常对称正定矩阵 $A$，一次固定
$$
 W(U)=A/\Phi(\sqrt\gamma U),\qquad
 \kappa=\gamma Q^{\mathsf T}A^{-1}Q>0,\quad
 \nu=\gamma P^{\mathsf T}AP,\qquad r=\nu/\kappa.
$$
$\Phi(\sqrt\gamma U)$ 表示把缩放后的标量列按上述方式拆开。$D>4$ 取 $P=0$。对所有 $Q\ne0$ 和 $0\le r\le1/1024$，有效势恰为
$$
 (\kappa+\nu) f_r(\Phi),\qquad f_r(t)=\frac{t+r/t}{1+r}.
$$
在 $t\ge1/16$ 上 $0<f_r'(t)\le1$。故 $z\cdot\nabla_z f_r(\Phi)\ge0$，积分 $(z\cdot z')'$ 并用 $z(0)=0$、视界 $z$ 有界且 $z'\to0$ 得 $z'\equiv0$。对试验路径正交投影也不增加作用量，故真解与下确界都精确归约到一个标量。

$f_r\circ\phi_p$ 满足 (A)，$\mathcal D$ 不增，且
$$
 f_r(1/16)\le\frac{1/16+16/1024}{1+1/1024}=\frac{16}{205}<(7/25)^2.
$$
因此适用 §7。记 $w_r$ 为这个归一化一维势的下确界，$k=\sqrt{\kappa+\nu}$。把归一化解的自变量替换为 $ky$，则 $M,h,S,H,w$ 同乘 $k$，对作用量亦可直接换元。于是精确联合条件为
$$
 \boxed{\ M\text{ 可取}\quad\Longleftrightarrow\quad M>k w_r\quad\text{且}\quad M\ne2k.\ }
$$
纯电时 $w_r=w_0$ 与电荷方向、大小无关。混合时 $r$ 影响下端。固定 $A,C,p$ 后不需根据目标改权。上面的比值范围是充分范围，未证明最优。一般非对角函数矩阵也没有被归约到这类权。若要求有效势下水平集紧，可取 $C$ 正定。

## 9. 文献、证明边界与复查

**可直接使用的方程。** [Heidenreich 式 (5.31)–(5.32c)](https://arxiv.org/abs/2006.09378) 给一般维数径向系统。[Astefanesei、Herdeiro、Pombo、Radu 式 (3.1)–(3.4)、(3.16)](https://arxiv.org/abs/1905.08304) 给四维电磁双荷方程及质量恒等式。按[文献核对 §2](rotation-prior.md)换算，$M=2M_{\rm p}, |S|=2|Q_s|, h=A_HT_H$，其 $W(0)=1$ 的单位下可直接使用 §2 的初始约束。

**相近现象。** [Blázquez-Salcedo 等图 1](https://arxiv.org/abs/2002.00963) 报告标量化分支共存。[Blázquez-Salcedo、Kahlen、Kunz 第 III 节](https://arxiv.org/abs/2011.01326) 研究另一耦合下趋于极端 Reissner–Nordström 外区的数值临界分裂。本文 §5 只证明固定 $y$ 紧段上的极限和视界标量分离。没有据此推出内部极限几何。上述数值图不能排除所有其他支，§7 的积分估计才用于这一步。本轮按质量缺失点、标量化和临界解查找先例，未据此认定首创。

**形式化。** [RotationFloorHole](../LeanSmallProblems/BlackHoles/RotationFloorHole.lean) 的 14 个定理包括 $p=9$ 的势及其导数、屏障、单调性、比较和缺失点排除。设 $u=T/L,\ v=u'$，对 $M\ge2$ 证明
$$
 v^2+v(0)^2 A(u)\ \text{单调不减},\quad
 A(u)=\frac{375}{32}(u^7/7-u^{16}/16),\quad
 A(u)\le3375/3584.
$$
视界 $v\to0$ 强迫 $v(0)=0$。这部分从约化 ODE 和边界数据开始，未假设 $u\le1$。文件还验证弦长上界的数值不等式。

[RotationFloorBranch](../LeanSmallProblems/BlackHoles/RotationFloorBranch.lean) 的 6 个定理覆盖光学恒等式、给定连续分支与端点等输入的区间推论、缩放缺失点及混合势的两个估计。黑洞入口构建和 Lean MCP 检查通过。场方程约化、变分存在、光学试验路径、圆盘延拓与分支端点、一般次数及多场消元仍是分析证明。尤其应独立复核 §§3–6。没有用数值扫描来判断缺失点。
