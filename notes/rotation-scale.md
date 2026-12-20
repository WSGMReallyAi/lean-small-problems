# 普通轴的对数增长间隙与任意维的源项估计

[后续的几何判据](rotation-orbit.md)把坏点在正比例尺度的能量集中加强为逐尺度下界，并证明固定非切向方向的圆周收缩。

## 1. 三个结论的适用范围

沿用[标量判据稿](rotation-lens.md)的四维定常轴对称极小映射。电荷和角动量可以任取有限实数，非极端轴段长 $h>0$ 固定。标量与 Maxwell 场的数量任意有限，耦合矩阵任意实。无磁单极、标量势、轴子或 Chern–Simons 项。本文另研究同一指数耦合理论在时空维数 $D\ge4$ 时的通量。

**四维普通轴。** 取普通外轴点 $O$，$r$ 为到它的辅助欧氏距离。$K$ 是电磁能量密度加两倍扭转能量密度。令
$$
 I_\epsilon=\int_{B_{R_0}}\frac{K}{\max(r,\epsilon)}\,dV,\qquad
 L=\log(R_0/\epsilon).
$$
前稿以 $I_\epsilon$ 有界判别正则性。现在用极小性得到更强的二择一。正则时该量有界，若不正则则
$$
 \boxed{c_A L-C_*\le I_\epsilon\le 2L+C_*,\qquad c_A>0.}
$$
常数 $c_A$ 允许依赖模型，$C_*$ 还依赖解及邻域。这排除了比对数更慢的发散。§§2–5 只用[边界稿](rotation-edge.md)及更早的基础结果。§8 再将下界转给带符号的标量源，保留电、磁与多行之间的抵消。

**任意辅助维数。** 对 $n\ge3$ 的球内零边值 Poisson 方程，Newton 权梯度能量与源的对偶范数平方相差至多因子
$$
 C_n=1+(n-2)^2/(n-1).
$$
§§6–7 推导统一截断下的最优常数和变系数版本。四维的应用取 $n=3$。§11 列出 Lean 与纸笔的分界。

**任意时空维数。** §§9–10 直接在已存在的正则时空中，给出混合 Maxwell 积分矩阵的秩一上界及零电荷场的必要条件。这里不预设高维黑洞有四维的变分约化。

本文是待复核的研究稿。核心代数有 Lean 核验，未证明所有点都正则或一般高维解存在。

## 2. 一次尺度检验

在普通轴附近记 $U=v/2,\ T=\sigma/2,\ H=\rho^2 e^{2U}$，$\rho$ 为到轴的距离。用轴常数平移后，$\chi_i,\psi_i,Y$ 的轴迹均为零。记
$$
\begin{aligned}
 p_i&=\rho^{-1} e^{-U+\alpha_i\cdot T}d\chi_i,\quad
 q_i=\rho^{-1}e^{-U-\alpha_i\cdot T}d\psi_i,\\
 Z&=(dY-4\sum_i\psi_i\,d\chi_i)/(2H),\quad
 P=\sum_i(|p_i|^2+|q_i|^2),\quad K=P+2|Z|^2,\\
 E(B)&=\int_B(|dU|^2+|dT|^2+P+|Z|^2)\,dV .
\end{aligned}
$$
取 $dV$ 为三维体积除以 $2\pi$，单位球面面积为 2。由[边界稿 §§2–3](rotation-edge.md)，此能量对局部替换极小，整个球上有弱方程
$$
 -\Delta U=K,\qquad \Delta T=G=\sum_i\alpha_i(|p_i|^2-|q_i|^2).
$$
置 $B=\max_i|\alpha_i|$，于是 $|G|\le BK$。取固定球 $B_{r_*}$，$\mu=K\,dV$ 限于此球。将 $(U,T)$ 表为球内源在全空间的 Newton 势加调和项。设调和项在同心半径减半的球内的梯度上界为 $H_*$。对 $0<R<r_*/4$ 定义
$$
 b(R)=R H_*+\frac{\mu(B_{2R})}{R}
            +R\int_{2R<r<r_*}\frac{d\mu}{r^2}.
$$
**一次检验。** 存在 $\delta_A>0$，只要某个 $R$ 有 $b(R)<\delta_A$，$O$ 即正则。这个条件中没有 $U,T$ 的局部梯度能量。下面用球内替换证明这一点。

把 $B_R$ 伸至单位球，$\chi,\psi,Y$ 分别除以 $R,R,R^2$，$U,T$ 不变。能量和源质量除以 $R$。于是 $B_2$ 内新源质量至多 $b=b(R)$，其外贡献与调和项合起来在单位球有梯度界 $C_A b$。下两节在此尺度上工作。为避免混淆，仍以 $\mu$ 表示缩放后的近部正测度。

## 3. 在同一球面控制边值和内部延拓

把 $\mu$ 投影到半径轴，得 $\nu$。取 $s\in(1/2,1)$ 满足
$$
 \nu([s-u,s+u])\le C b u\quad(u>0),\qquad
 \int_{\partial B_s}K\,dS\le C b . \tag{1}
$$
第一项由一维极大函数弱型估计，第二项由余面积公式及 Markov 不等式，各自的例外长度可压至 $1/8$ 以下。选取时再要求[边界稿 §3](rotation-edge.md)的球面零迹和有限角能量。$b=0$ 时直接用常数平直场与零势。下文将 $s$ 重新缩为一，只改绝对常数。

**平直场的替换。** 将 $(U,T)$ 在球内换为相同边值的调和延拓 $(\widehat U,\widehat T)$。写 $y$ 为源点，$a=|y|$。对 $a>1$ 保留核 $|x-y|^{-1}$，对 $a<1$ 换为
$$
 (1-2x\cdot y+a^2|x|^2)^{-1/2}.
$$
这个核在球面与原核相同，内部调和。$a=0$ 时为常数，其余相当于球外反演极点。两种核在球内的梯度 $L^2$ 范数均至多 $C(1+|a-1|^{-1/2})$。这由对球外极点积分距离的负四次幂得到，$a\le1/2$ 时直接求导。按 (1) 对 $|a-1|$ 二进分层，Minkowski 不等式给出
$$
 \|d(\widehat U,\widehat T)\|_{L^2(B_1)}\le C_A b . \tag{2}
$$
核本身的 $L^2$ 范数在近部一致有界。边值识别可先在球面外的薄层截去源再取极限。具体地，边界核的 $L^2$ 范数至多 $C(1+|\log|a-1||^{1/2})$，截去部分趋零。原势在几乎每个球面的迹等于核积分，由 Fubini 和 Sobolev 切片给出，选 $s$ 时一并要求。故 (2) 所用延拓确实保留原迹。

## 4. 球面两极的权与消灭势的代价

用球面经线参数 $t=\log\tan(\theta/2)$，$\sin\theta=\operatorname{sech}t$。写 $f=U\mp\alpha_i\cdot T$ 或 $U$。对球面点和延拓有
$$
 |f(t)-f(t')|\le C_A b(1+|t-t'|),\qquad
 |\widehat f(r,t)-f(t)|\le C_A b\quad(1-r\le\sin\theta/8). \tag{3}
$$
**核估计。** 第一项先看 $|t-t'|\le1$，令 $p=\sin\theta$。两点横向半径可比，距离为 $O(p)$。将源绕轴平均。对 $|a-1|\le 8p$，原核的环平均至多
$$
 \frac C p \big(1+\log^+(p/|a-1|)\big).
$$
源环半径不可比时用横向距离，可比时用角积分和最短距离至少 $|a-1|$。由 (1) 积分至多 $Cb$。延拓点的核也有同一界，因球外源距离至少 $a-1$，内源反演核的分母平方为 $(1-ar)^2+2ar(1-\cos\gamma)$，$\gamma$ 为两方向夹角。其角项在短径向区间与球面可比。对 $|a-1|>8p$，沿球面短弧或短径向线段估核差至多 $Cp/|a-1|^2$，分层再得 $Cb$。远部梯度有界。沿经线分段即得 (3)。

**球面归一化势。** 令 $x_i=\chi_i e^{-U+\alpha_i\cdot T}/\rho$，$y_i=\psi_i e^{-U-\alpha_i\cdot T}/\rho$，$z=(Y-2\sum_i\psi_i\chi_i)/(2H)$。当 $b$ 充分小，沿同侧尾部 $|t'|\ge|t|$ 有
$$
 \frac{\sin\theta'\,e^{f(t')}}{\sin\theta\,e^{f(t)}}\le C e^{-|t-t'|/2}.
$$
从零迹端积分，Cauchy 不等式与 (1) 给 $\sum_i(x_i^2+y_i^2)\le C b$。这里角能量正好控制用 $dt$ 积分的加权势导数平方。由 $dY=2HZ+4\sum_i\psi_i d\chi_i$ 和同一估计，$|Y|/(2H)\le C(\sqrt b+b)$。故 $z^2\le C b$，只要求 $b\le1$。

## 5. 低能量替换与对数增长间隙

球内取 §3 的调和延拓。沿每条射线保留球面电磁势乘
$$
 \eta=\max\{0,1-8(1-r)/\sin\theta\},
$$
中心势 $Y$ 乘 $\eta^2$。在支撑中 $|\nabla\eta|\le C/\sin\theta$，由 (3) 新旧权可比。扭转微分恰为
$$
 \eta^2(dY-4\textstyle\sum_i\psi_i d\chi_i)
 +2\eta(Y-2\textstyle\sum_i\psi_i\chi_i)d\eta ,
$$
右边未乘截断的量均为球面值沿射线的延拓。角导数代价至多 $Cb$，截断导数代价至多
$$
 C b\int_0^\pi \sin\theta\,\frac{\sin\theta}{\sin^2\theta}\,d\theta\le C' b.
$$
一个 $\sin\theta$ 来自球面测度，另一个来自薄层厚度。轴迹仍为零，外边值不变，轴外可按 Sobolev 迹拼接。由 (2)、极小性和缩放，$E(B_{sR})/(sR)\le C_A(b+b^2)$。用[边界稿 §8](rotation-edge.md)的小能量阈值即证一次检验。

**下界。** 坏点在所有小尺度满足 $b(R)\ge\delta_A$。取 $R_j=2^{-j}R_0$，$0\le j<N$，$\epsilon=R_N$。固定源点，$\sum_{2R_j\ge r}1/R_j\le4/\max(r,\epsilon)$，$\sum_{2R_j<r} R_j/r^2\le 2/\max(r,\epsilon)$。因此
$$
 N\delta_A\le C_*+6 I_\epsilon . \tag{4}
$$
**上界。** 取 $\tau=\log(R_0/R)$，$m=\mu(B_R)/R$ 用原测度，$d=E(B_R)/R$。球面径向能量记作 $N_r$。[边界稿 §10](rotation-edge.md)与 $-\Delta U=K$ 给 $\dot d=2m-2N_r,\ m^2\le2N_r$。第二式用球面面积 $2R^2$。令 $u=\int_0^L m\,d\tau=I_\epsilon-\mu(B_{R_0})/R_0$，则 $u^2\le L(d(0)+2u)$，故 $u\le2L+d(0)/2$。结合单调性即得 §1。球面均值满足 $\dot{\bar U}=m/2$，所以坏点的 $\bar U$ 也至少按对数增长。

## 6. 任意维数的最优对偶估计

在 $\mathbb R^n$ 单位球取 $n\ge3,\ a=n-2$，令 $w=\max(r,\epsilon)^{-a}$，$0<\epsilon<1$。设 $u\in H^1_0$ 取值于任意有限维欧氏空间，$g=\Delta u$ 为弱源。定义
$$
 E_w=\int w|\nabla u|^2,\quad
 D_w(g)=\sup_{0\ne\phi\in H^1_0}
      \frac{|\langle g,\phi\rangle|^2}{\int w^{-1}|\nabla\phi|^2}.
$$
权的截断使这些式子对每个 $\epsilon$ 都有意义。则
$$
 \boxed{ D_w(g)\le E_w\le C_n D_w(g),\qquad C_n=1+a^2/(a+1). }\tag{5}
$$
第一项用分部积分和 Cauchy 不等式。反向将 $u=u_0+v$ 拆为逐球面的平均和零均值部分。取测试函数 $\phi=\phi_0+w v$，其中 $\phi_0(1)=0,\ \phi_0'=wu_0'$。径向项可由加权积分构造，或先对光滑函数构造后用 $H^1_0$ 逼近。径向与非径向两块正交，故
$$
 -\langle g,\phi\rangle=E_w+c,\qquad
 \int w^{-1}|\nabla\phi|^2=E_w+2c+\ell,
$$
$$
 c=\tfrac12\int \nabla w\cdot\nabla|v|^2\ge0,\qquad
 \ell=\int |v|^2|\nabla w|^2/w\le\frac{a^2}{n-1}E_w .
$$
第一式的符号来自 $-\Delta w$ 是内球面正测度，外边值为零。第二式用 $|\nabla w|\le aw/r$ 和球面第一正特征值 $n-1$。因 $c\ge0$，
$$
 E_w(E_w+2c+\ell)\le C_n(E_w+c)^2 .
$$
代入对偶定义即得。还可等价地写成
$$
 D_w(g)=\min_{\operatorname{div}J=g}\int w|J|^2 .
$$
这是加权 Hilbert 空间投影，极小流为 $w^{-1}\nabla f$，其中 $\operatorname{div}(w^{-1}\nabla f)=g$ 且 $f$ 具有零边值。流本身没有法向边值条件。

## 7. 维数因子的尖锐性与变系数

取 $s=-\log r$，球面第一谐波 $Y$ 的平方积分为一，特征值 $\lambda=n-1$。令 $u=U(s)Y$，其中 $U$ 在长度 $L$ 的区间恒为一，两端用固定宽度的光滑过渡接零。支撑在 $s>1$，取 $\epsilon$ 小于内支撑半径。于是
$$
 E_w=\int (|U'|^2+\lambda U^2)\,ds=\lambda L+O(1).
$$
对测试函数只需第一谐波的同一分量，写成 $\phi=e^{as}V(s)Y$。因 $w^{-1}\ge r^a$，其代价至少为
$$
 \int \big((V'+aV)^2+\lambda V^2\big)\,ds
 =\int \big((V')^2+(\lambda+a^2)V^2\big)\,ds .
$$
可先用避开原点的光滑紧支撑测试函数，固定截断后由点的零容量得稠密性。源配对为 $\int(U''-aU'-\lambda U)V\,ds$。因此
$$
 D_w(g)\le\frac{\lambda^2}{\lambda+a^2}L+O(1).
$$
令 $L\to\infty$，任何对截断统一的上界因子至少为 $(\lambda+a^2)/\lambda=C_n$。下界的因子一由径向函数达到。这里证明的是所有球内弱源上的最佳值，物理子类可能更小。

**变系数。** 若 $\operatorname{div}(M\nabla u)=g$，$\|M-I\|_\infty\le\eta<1/\sqrt{C_n}$，把差项作为散度移到右端，得
$$
 \sqrt{E_w}\le\frac{\sqrt{C_n}}{1-\eta\sqrt{C_n}}\sqrt{D_w(g)} .
$$
常数正定主部可先作线性换元，球和权相应变成椭球及其径向权。连续正定系数可局部冻结。对继承定常性的标量场，在时空存在类时 Killing 场的局部坐标内，主部为 $\partial_i(\sqrt{-g}\,g^{ij}\partial_j)$，可取 $n=D-1$。需使用零边值差，或先减去同边值的齐次解。视界退化及没有类时对称方向的区域不能自动套用此结论。

## 8. 轴上有符号源的下界与局部变分

回到四维。固定小球，按 §6 取 $n=3$ 及 $w=1/\max(r,\epsilon)$，体积仍除以 $2\pi$。从 $T$ 减去同边值调和函数，差的源是 $G$。调和函数在同心半径减半的球内梯度有界，在外环有有限能量。因此由 (5)
$$
 \left(\int w|\nabla T|^2\,dV\right)^{1/2}
 \le C_*+\sqrt{\tfrac32 D_w(G)}.
$$
[标量判据稿 (8)](rotation-lens.md)给 $I_\epsilon\le C_*+kB^2\int w|\nabla T|^2dV$，$k$ 只依赖 $B$。当 $B=0$ 已正则。否则每个坏点必须满足
$$
 \boxed{\liminf_{\epsilon\downarrow0}\frac{D_w(G)}{I_\epsilon}
             \ge\frac{2}{3kB^2}.} \tag{6}
$$
旧稿先在二进截断上成立，任意截断可在相邻二进尺度间夹逼。为保留同一常数，也可在旧稿 §6 最后一个球壳只积部分壳，近部几何和只差至多两倍，统一放大 $k$。以下均取这个统一值。由 (4)，$D_w(G)$ 至少按对数增长。反向正则时 $D_w(G)$ 有界。故仅沿一列尺度有 $D_w(G)=o(L)$ 就足以正则。旧稿 §8 的正部积分同样至少按对数增长，允许无穷。

**怎样利用实际的势。** 取 §4 的 $x_i,y_i$。在轴外，有
$$
 J=\sum_i\alpha_i\otimes(x_i p_i-y_iq_i-2x_i y_i Z),\qquad
 \operatorname{div}J=G .
$$
这是 $\chi_i\mapsto e^f\chi_i,\ \psi_i\mapsto e^{-f}\psi_i$ 的局部一阶变分。直接验算时 $\operatorname{div}(x_i p_i-y_iq_i)$ 多出 $2Z\cdot(x_i q_i+y_i p_i)$，由最后一项消去。若 $J\in L^2$，对数截断可跨轴。令 $d=\sum_i(x_i^2+y_i^2)$，则 $|J|^2\le B^2(d+d^2/2)K$，由两次 Cauchy 不等式即得。若小球中 $d\le d_*$ 且
$$
 \tfrac32 k B^4(d_*+d_*^2/2)<1,
$$
则此流违反坏点下界 (6)，轴点正则。这里不要求标量场预先有界。一般极小解上还不能保证该流足够小。

## 9. 时空中的混合 Maxwell 积分矩阵

本节不使用球内估计。时空维数 $D\ge4$，$a=D-3,\ \Omega=|S^{D-2}|$。取[统一稿 §2](rotation-unified.md)的理论。假设外区正则、渐近平坦，有一个连通的 Killing 视界，生成元 $\chi=\partial_t+\sum_l\Omega_l\partial_{\phi_l}$。假设场与全局势继承这些对称性，规范取 $A_{i,t}\sim Q_i/r^a$、$A_i(\chi)\to0$，视界上 $A_i(\chi)=\Phi_i$ 为常数。允许使用正则的入射坐标。假定无额外边界通量，各积分和极限存在。

置 $F_i=dA_i,\ W_i=e^{-\alpha_i\cdot\sigma}$。取一个单位 Killing 时间的外区体积积分，记作 $\int_{\mathcal V}$，包含体积元。定义
$$
 \boxed{\mathcal B_{ij}=-\frac1{2a\Omega}\int_{\mathcal V} W_i F_i^{\mu\nu} F_{j,\mu\nu}
             = Q_i\Phi_j .}\tag{7}
$$
事实上，$\nabla_\mu(W_i F_i^{\mu\nu} A_{j,\nu})=W_i F_i^{\mu\nu} F_{j,\mu\nu}/2$。两时间切片抵消，远端项为零。视界上 $i_\chi F_i=-d(A_i(\chi))$ 在视界切空间为零，故对应电通量向量沿生成元，收缩 $A_j$ 就乘 $\Phi_j$。内边界取外区的向外定向，电通量为 $-a\Omega Q_i$，得到 (7)。

**联合限制。** 全矩阵等于外积 $Q\Phi^{\mathsf T}$，所有二阶子式消失。若一组 $W_i$ 相同，组内矩阵对称。该组电荷向量非零时，视界电势向量与它平行。组内任意电荷为零的线性组合都具有零的加权 Maxwell 二次积分。不同权时，反对称部分直接测量 $Q_i\Phi_j-Q_j\Phi_i$。

若 $\sigma=\sigma_\infty+\Sigma/r^a+o(r^{-a})$，取 $\sigma_\infty=0$ 及对应一阶衰减，积分标量方程得
$$
 \Sigma=-2\sum_i\alpha_i Q_i\Phi_i .
$$
这里视界的标量通量由定常性消失。这将[四维标量荷公式](rotation-pole.md)放在任意维的混合矩阵中。全域积分为零仍允许源在局部不为零。

## 10. 零电荷场对旋转的要求

在 §9 条件下，另取对称的类空切片，单位未来法向为 $n$，分解 $\chi=Nn+\beta$，$N>0$，$\beta$ 切于切片。下文须各项可积，或先在截断外区求值再取有限极限。对单行或相同权组的常系数组合记 $F,A,Q,\Phi,W$。定义
$$
 E_i=F_{i\mu} n^\mu,\qquad B_{ij}=F_{ij},\qquad
 |B|^2=\tfrac12 B_{ij}B^{ij},\qquad d\lambda=\frac{NW}{a\Omega}\,dV_{\rm slice}.
$$
此处 $i,j$ 是空间指标。置 $e=\int|E|^2d\lambda,\ b=\int|B|^2d\lambda$。由 (7) 和 $F^2=2(|B|^2-|E|^2)$，
$$
 e-b=Q\Phi .
$$
再将空间 Maxwell 约束 $\partial_i(\sqrt{-g}\,WF^{it})=0$ 乘 $A(\chi)$ 积分，内边界贡献 $-a\Omega Q\Phi$，外边界为零。用 $F^{it}=-E^i/N$ 和 $\partial_i A(\chi)=NE_i+B_{ij}\beta^j$，得到
$$
 e+s=Q\Phi,\qquad
 s=\int E^i B_{ij}\frac{\beta^j}{N}\,d\lambda=-b .
$$
Cauchy 不等式给 $b^2\le e\int(|\beta|/N)^2|B|^2d\lambda$。用到了 $|B_{ij}v^j|\le |B||v|$，将 $v$ 放到第一坐标方向即见。若 $Q=0$ 且 $F$ 非零，就必须有
$$
 \boxed{e=b>0,\qquad
 \frac{\int(|\beta|/N)^2|B|^2d\lambda}{\int|B|^2d\lambda}\ge1 .}
$$
最后一个分子无穷时下界平凡成立。若 $\chi$ 在几乎整个外区类时，则此类场只能为零。若 $\chi$ 在无穷远变为空间方向，条件可能满足，不能据此推出场一定出现。这是对已有正则解的必要限制，不能预先应用于尚未跨轴的四维极小映射。

## 11. 如何检验剩余的奇点假设

**正比例的尺度。** 坏点不能只在稀疏的半径上出现很大的源质量。用 §5 的记号，取 $0<c<c_A$。当 $L$ 充分大，$\int_0^L m\ge cL$，同时
$$
 \int_0^L m^2\le d(0)+2\int_0^L m\le 4L+2d(0).
$$
设 $H_L=\{\tau\in[0,L]: m(\tau)\ge c/2\}$。由 Cauchy 不等式，
$$
 |H_L|\ge\frac{c^2L^2}{4(4L+2d(0))},\qquad
 \liminf_{L\to\infty}|H_L|/L\ge c^2/16 .
$$
因此将来只要能证明 $m$ 在对数尺度上依测度趋零，就足以排除该点。例如沿一列 $L_j\to\infty$，对每个固定阈值，超过阈值的时间占比趋零即可。这一步可直接检验非负源，不涉及符号抵消。另一路径则是 §8 的带符号对偶估计，它允许各项很大而彼此抵消。全零电荷时的[全域平衡](rotation-drop.md)尚未给出这两种局部控制中的任何一种。

**形式化范围。** 本次四个模块合计 23 项定理，均为自写陈述。

- [RotationScaleShell](../LeanSmallProblems/BlackHoles/RotationScaleShell.lean) 六项，反演核边值和距离、势的共同截断、扭转误差及替换后的代数。
- [RotationScaleRate](../LeanSmallProblems/BlackHoles/RotationScaleRate.lean) 五项，给定球面估计的上界、有限求和及增长率转移。
- [RotationScaleDual](../LeanSmallProblems/BlackHoles/RotationScaleDual.lean) 六项，对偶比值、三维常数、给定平台估计的最优常数下界、扰动与源项比较。
- [RotationScaleFlux](../LeanSmallProblems/BlackHoles/RotationScaleFlux.lean) 六项，已知通量恒等式后的子式、共线性、极化、能量和速度必要条件。

球面选择、核估计、替换容许性、驻定恒等式、加权函数空间与球谐分析、时空通量积分及前稿正则性均含纸笔步骤。未作独立复核、人工核对或优先权确认。尚缺高维普通轴附近的几何约化和正则性提升，不能由 §6 的任意维估计直接推出。
