# 有限旋转的联合比较函数与耦合阈值

后续的[多场矩阵障碍与分组估计](rotation-face.md)推导了一般函数在多场情形的必要条件，并扩大了可与单个较强耦合行同时处理的矩阵集合。

## 1. 把比较函数也当作未知量

沿用[直接法](rotation-direct.md)的四维定常轴对称系统，
$$
 16\pi\mathcal L=\mathcal R-\tfrac12|d\sigma|^2-\sum_i e^{-\alpha_i\cdot\sigma}F_i^2 .
$$
允许任意有限个电磁场和标量场，无磁单极、轴子或标量势。给定实耦合矩阵 $A$，其行是 $\alpha_i$。指定任意独立实电荷 $Q_i$、任意有限实角动量 $J$ 和非极端视界轴段长 $h>0$，质量随解确定。以下只研究[前稿](rotation-twist.md)中普通外轴的正则性环节。

**结果一（单行）。** 写 $g=1+|\alpha|^2$。只用归一化电势 $x$ 与磁势 $y$，任何非常数、光滑且至多对数增长的比较函数要对所有一阶数据次调和，都必须有 $g\le4$。加入归一化中心势 $z$ 后，令
$$
 U=z-xy,\qquad V=-z-xy,\qquad a=\min(g,4),
$$
$$
 \boxed{\Phi=\log(1+a x^2+g U^2)+\log(1+a y^2+g V^2).}
$$
只要 $g\le8$ 就有 $\Delta_3\Phi\ge0$，并由此得到普通外轴正则性。即使放开两个对数的六个正系数（§5），该族通过所有一阶数据测试的范围仍恰为 $g\le8$。这两个上界都只针对相应比较函数。

**结果二（混合矩阵）。** 写 $G=AA^{\mathsf T}$。选出一行编号为 0，其余指标组成有限集 $I$。以下条件足以得到同一正则性结论，
$$
 \begin{aligned}
 3\le G_{00}<7,\qquad &|G_{0i}|\le1 && (i\in I),\\
 40\sum_{j\in I,\ j\ne i}(|G_{ij}|-1)_+&<3-G_{ii} &&(i\in I).
 \end{aligned}\tag{M}
$$
例如 $G=\operatorname{diag}(6,1,\ldots,1)$ 允许任意多行。原来的[条件 (T)](rotation-twist.md)仍可独立使用。单行允许 $G_{00}=7$，(M) 的多行证明要用严格余量。

全文为待复核的研究稿。单行六参数判据的代数模型已用 Lean 证明充要性。原方程、跨轴分析及四维应用还依赖纸笔证明。本文没有从阈值推出物理解不存在。

## 2. 从场方程到逐方向检验

在普通外轴段周围取小圆柱，按[对数比较稿 §2](rotation-twist.md)减去该段的势常数。令 $\rho$ 为横向半径，$u=\log X=2\log\rho+v$，$w=(u,\sigma)/2$。先只取一行，记
$$
 \begin{aligned}
 a_+&=(1,-\alpha),& a_-&=(1,\alpha),& A_+&=a_+\cdot dw,& A_-&=a_-\cdot dw,\\
 x&=e^{-a_+\cdot w}\chi,& y&=e^{-a_-\cdot w}\psi,&
 p&=e^{-a_+\cdot w}d\chi,& q&=e^{-a_-\cdot w}d\psi,\\
 z&=\tfrac12 e^{-u}(Y-2\psi\chi),&&&
 Z&=\tfrac12 e^{-u}(dY-4\psi\,d\chi).
 \end{aligned}
$$
$z$ 是势，$Z$ 是一形式，不能将 $Z$ 当成 $dz$。在每个正交方向把这些一形式的分量当作实数，写 $A_+=A_1,\ A_-=B_1$，令
$$
 X'=xA_1,\quad T=U(A_1+B_1),\quad K=p^2+q^2+2Z^2 .
$$
以下 $\Delta$ 记用场方程消去二阶导数后分摊到该方向的项。三方向求和才是平直辅助空间的 $\Delta_3$。由[前稿 §§2、5、7](rotation-twist.md)，
$$
 \begin{aligned}
 dx&=p-X', & dU&=Z-2xq-T,\\
 x\Delta x&=(X')^2+x^2[gp^2+(2-g)q^2+2Z^2]+2xZq,\\
 U\Delta U&=T^2+2U^2K+U(4X'q+4Zxp-2pq).
 \end{aligned}
$$
磁侧对偶变换交换 $(x,p,A_1)$ 与 $(y,q,B_1)$，同时使 $(z,Z)$ 变号，于是 $U$ 变为 $V$。取
$$
 W_{a,r}=1+a x^2+ar U^2,\qquad
 \Delta\log W_{a,r}=\frac{W_{a,r}\Delta W_{a,r}-(dW_{a,r})^2}{W_{a,r}^2}.
$$
其中 $\Delta W_{a,r}=2a[(dx)^2+x\Delta x]+2ar[(dU)^2+U\Delta U]$。

**量词。** 充分性允许一阶数据任取。必要性在 $g>4$ 时用到 $A_1,B_1$ 可独立指定，这由 $\alpha\ne0$ 保证。测试无需这些数据能延伸为带给定边界的全局解。

## 3. 弱耦合与强耦合的统一选参

总取 $a=\min(g,4)$、$r=g/a$。先看 $g\le4$。写 $W=W_{g,1}$ 及
$$
 l=xp+UZ,\quad m=p-2X'-2Uq,\quad n=-Z+2xq+2T .
$$
由 §2 展开得
$$
 \begin{aligned}
 dW/g &=l+xm-Un,\\
 \Delta W/g &=(p^2+Z^2)W+g l^2+m^2+n^2\\
 &\quad +(4-g)[(Up+xZ)^2+2x^2q^2+2U^2 Z^2].
 \end{aligned}
$$
Cauchy 不等式给 $g(l+xm-Un)^2\le W(g l^2+m^2+n^2)$。因此 $\Delta\log W\ge g(p^2+Z^2)$。加上对偶项即得 $\Delta\Phi\ge gK$。

再看 $4\le g\le8$。此时 $a=4$、$1\le r=g/4\le2$。写 $W=W_{4,r}$，重新取
$$
 L=2xp+2rUZ,\qquad M=p-2X'-2rUq,\qquad N=-Z+2xq+2T .
$$
[配方恒等式](../LeanSmallProblems/BlackHoles/RotationJointLog.lean)为
$$
 \begin{aligned}
 dW&=2(L+2xM-2rUN),\\
 \Delta W/4&=(p^2-q^2)W+\mathcal Q+L^2+M^2+rN^2,\\
 \mathcal Q&=2(g-4)x^2p^2+(q-2(r-1)xZ)^2\\
 &\quad+2(4+2r-g)x^2q^2+4r(2-r)U^2q^2\\
 &\quad+[r+4r(2-r)(x^2+U^2)]Z^2 .
 \end{aligned}
$$
再次用 Cauchy 不等式消去最后三个平方，得
$$
 \Delta\log W\ge4(p^2-q^2)+4\mathcal Q/W .
$$
单个对数的下界含有负项。与对偶项相加恰好抵消，得到
$$
 \boxed{\Delta\Phi\ge4\mathcal Q/W+4\mathcal Q^*/W^*\ge0.}\tag{1}
$$
星号表示 §2 的对偶变换。等式 $4+2r-g=2(2-r)$ 说明本选参同时保住了两个含 $q^2$ 的系数。

## 4. 严格余量、临界等号与跨轴

**严格余量。** 对 $4\le g<8$，令 $\delta=2-r>0$。在整个变量空间有
$$
 4\mathcal Q\ge\delta W(q^2+Z^2),\qquad \Delta\Phi\ge\delta K .\tag{2}
$$
确实，$q^2\le2(q-2(r-1)xZ)^2+8x^2Z^2$。代入 $\delta W(q^2+Z^2)$ 后，常数项中的 $\delta q^2$ 至多再消耗 $8\delta x^2 Z^2$，而 $4\mathcal Q$ 对 $x^2Z^2$ 有 $16r\delta$ 的系数，足以覆盖 $12\delta$。其余系数逐项比较即可。多行扰动将用到这个不依赖于势大小的估计。

**临界等号。** 当 $g=8$，(1) 仍成立。先将非负函数 $\Phi$ 跨轴延拓为弱次调和函数。它在较小圆柱有上界，所以 $x,y,U,V$ 及 $z=U+xy$ 均局部有界。这时
$$
 \mathcal Q\ge(q-2xZ)^2+2Z^2,\qquad
 \mathcal Q^*\ge(p+2yZ)^2+2Z^2
$$
连同分母上界给出 $\Delta\Phi\ge c K$，$c>0$ 可以依赖该圆柱。

**跨轴依据。** 令 $\tau=\log(\rho_0/\rho)$，$\eta$ 为轴向坐标。由[外区稿 §6](rotation-section.md)的径向切片估计，存在局部可积的切片能量 $E(\eta)$，满足
$$
 \log(1+x^2+y^2+z^2)\le C(1+E(\eta)),\quad
 |v|\le C+2\sqrt{\tau E(\eta)} .
$$
因 $U,V$ 至多二次，$\Phi$ 也受第一式右端的常数倍控制。取在 $\tau\le L$ 为一、$\tau\ge2L$ 为零的光滑截断。对 $\Phi$ 或 $\Phi+cv/2$ 做分布检验，二阶截断误差至多
$$
 C L^{-2}\int_L^{2L}(1+\sqrt\tau)\,d\tau\longrightarrow0 .
$$
一阶交叉项有指数衰减。因 $-\Delta_3(v/2)=\sum_{\rm dir}K$，两次使用次平均不等式先得 $\Phi$、再得 $v$ 的局部上界。按[前稿 §9](rotation-twist.md)的球面均值论证，源的 Newton 势在每个轴心有限。[边界稿 §§8–11](rotation-edge.md)由此得到所需的轴正则性。这里不预设轴上 $v$ 有界。

## 5. 六个正参数的精确范围

考虑全部 $\lambda,\mu,a,b,r,s>0$，令
$$
 P=\lambda\log(1+a x^2+ar U^2)+
 \mu\log(1+b y^2+bs V^2).
$$
固定 $g>0$，在 §2 的代数测试中，
$$
 \boxed{\quad\exists\,(\lambda,\mu,a,b,r,s)>0\quad
 \forall\,\text{一阶数据},\ \Delta P\ge0
 \quad\Longleftrightarrow\quad g\le8.\quad}
$$
充分性由 §3 给出。下面证明必要性，只需 $Z=0$。取 $x=y=t>0$，令 $t\to\infty$。表中末两列分别给电侧、磁侧对数在该方向上的 Laplace 表达式极限，尚未乘权重。

| 测试 | $z$ | $(p,q)$ | $(A_1,B_1)$ | 电侧 | 磁侧 |
| --- | --- | --- | --- | --- | --- |
| I | $1+t^2$ | $(0,1)$ | $(0,-t)$ | $2(2+2r-g)$ | $4$ |
| II | $0$ | $(1,0)$ | $(-st,0)$ | $4$ | $4(1-s)$ |

可将 §2 的分子 $W\Delta W-(dW)^2$ 与分母 $W^2$ 同除以 $t^4$（I 电侧）或 $t^8$（其余）。所得四个分母以 $d=t^{-2}$ 表示，在 $d=0$ 的值依次为
$$
 a^2,\quad 16 b^2s^2,\quad a^2r^2,\quad b^2s^2 .
$$
分子在零点的值依次为 $2a^2(2+2r-g),64b^2s^2,4a^2r^2,4b^2s^2(1-s)$。完整有理式和取极限见[四个测试引理](../LeanSmallProblems/BlackHoles/RotationJointSharp.lean)。

由两组测试以及对偶测试，
$$
 \begin{aligned}
 g&\le 2+2r+2\mu/\lambda,&s&\le 1+\lambda/\mu,\\
 g&\le 2+2s+2\lambda/\mu,&r&\le 1+\mu/\lambda .
 \end{aligned}
$$
于是 $g\le4+4\min(\mu/\lambda,\lambda/\mu)\le8$。若 $g=8$，必有 $\lambda=\mu$ 且 $r=s=2$。这没有分类所有可用的 $a,b$。对超出范围的 $g$，至少一项测试极限严格负，故存在有限的一阶数据使检验失败。此处没有对六参数族之外的中心势函数作限制。

## 6. 省去中心势会损失多少信息

**命题。** 假设 $F\in C^2(\mathbb R^2)$，$F(x,y)\le C[1+\log(1+x^2+y^2)]$，且对 §2 全部一阶数据有 $\Delta F\ge0$。若 $g>4$，则 $F$ 为常数。这里允许电磁变量以任意方式混合。反向看，当 $1\le g\le4$ 时，[前稿 §3](rotation-twist.md)的电磁对数和确实可用。

**凸性。** 固定任一开象限，记 $x=\pm e^\xi,\ y=\pm e^\eta$，令 $f(\xi,\eta)=F(x,y)$。取 $p=q=Z=0$，得到 $\Delta\xi=\Delta\eta=0$，而 $(d\xi,d\eta)=(-A_1,-B_1)$ 任意。故 $f$ 联合凸。分别沿坐标趋向负无穷，由轴上连续性有有限极限，因此两偏导均非负。沿坐标趋向正无穷，用增长上界与切线不等式知两偏导都不超过 $2C$。

**横向估计。** 取 $p=A_1=Z=0$，$q=b y,\ B_1=b-1$，其中 $b=2/(1+g e^{2\eta})$。于是 $d\xi=0,\ d\eta=1$，且
$$
 \Delta\eta=(b-1)^2+g b^2e^{2\eta}-1=0,\qquad
 \Delta\xi=(2-g)b^2 e^{2\eta}.
$$
故
$$
 f_{\eta\eta}\ge H'(\eta) f_\xi,\qquad
 H(t)=\frac{2(g-2)e^{2t}}{1+g e^{2t}},\qquad
 H'(t)=\frac{4(g-2)e^{2t}}{(1+g e^{2t})^2}.
$$
对偶估计交换两坐标。关键是 $H(+\infty)-H(-\infty)=2(g-2)/g>1$。

**矛盾。** 设两个偏导合起来的上确界为 $M>0$，交换后可设 $\sup f_\xi=M$。选有限区间 $[a,b]$ 使 $D=H(b)-H(a)>1$，再取 $M/D<c<c'<M$，选一点 $(\xi_0,\eta_0)$ 使 $f_\xi>c'$。由该点的支撑平面和凸函数割线不等式，在 $t\in[a,b]$ 上一致有
$$
 f_\xi(S,t)\ge\frac{f(S,t)-f(\xi_0,t)}{S-\xi_0}
 \ge c'-\frac{C_{[a,b]}}{S-\xi_0}>c
$$
对充分大的 $S$ 成立。故 $M\ge f_\eta(S,b)-f_\eta(S,a)\ge cD>M$。所以 $M=0$。各象限的常数由连续性相同。

## 7. 任意多行时先控制其余电磁场

采用 (M)。较强的耦合行记作第 0 行，其变量省略下标。中心势 $z$、一形式 $Z$ 的定义将 §2 中的 $\psi\chi,\psi\,d\chi$ 分别替换成全体行之和。其余行称为弱行，取
$$
 F_I=\sum_{i\in I}[\log(1+g_i x_i^2)+\log(1+g_i y_i^2)],\quad
 g_i=1+G_{ii},\qquad f=\Delta F_I .
$$
仍按一个方向计算。由[对数比较稿 §§3–4](rotation-twist.md)逐行公式，弱行之间按 (M) 扣除负交叉项，弱行指向第 0 行的系数 $1\pm G_{0i}$ 全部非负。因此 $f\ge0$。先跨轴得到弱行的 $x_i,y_i$ 局部有界。由前稿式 (1) 的严格系数，在较小圆柱中有
$$
 \begin{aligned}
 C f\ge\sum_{i\in I}\big[&(q_i+2x_iZ)^2+(p_i-2y_iZ)^2+x_i^2q_i^2+y_i^2p_i^2\\
 &+((1-g_i x_i^2)p_i-2X'_i)^2+((1-g_i y_i^2)q_i-2Y'_i)^2\big].
 \end{aligned}\tag{3}
$$
这里 $X'_i=x_i A_{1i}, Y'_i=y_i B_{1i}$。置 $S^2=\sum_I(x_i^2+y_i^2)$，$E=\sum_I(p_i^2+q_i^2)$。以 $2x_i^2Z=x_i(q_i+2x_iZ)-x_i q_i$ 及对偶式得 $\sum_I(x_i^4+y_i^4)Z^2\le Cf$。有限项 Cauchy 不等式与 (3) 给出
$$
 S^4Z^2\le Cf,\quad E\le C(f+S^2Z^2),\quad S^2 E\le Cf,\quad
 E\le\varepsilon Z^2+C_\varepsilon f .
$$
最后一步用 $S^2Z^2\le C\sqrt f\,|Z|$。抽出弱行贡献
$$
 D_0=\sum_I(y_i p_i-x_i q_i),\qquad
 R_0=\sum_I[X'_i q_i-Y'_i p_i+Z(x_i p_i+y_i q_i)] .
$$
则 $D_0^2\le S^2 E\le Cf$。由 (3) 也有 $\sum_I[(X'_i)^2+(Y'_i)^2]\le C(f+E)$。所以 $|R_0|\le C(f+E)+|Z|S\sqrt E\le\varepsilon Z^2+C_\varepsilon f$。这里及下节的常数可依赖矩阵、有限行数及局部界。

## 8. 用扭转微分的平移消去未受控的导数

用第 0 行的 $x,y$ 和全体行的 $z$ 构造 §1 的 $\Phi$。令 $Z'=Z+D_0$。这只改变逐方向估计中的代数变量。由[前稿 §7](rotation-twist.md)，实际的 $dU=Z'-2xq-T$。因此实际的 $dW$ 与把单行公式中的 $Z$ 换成 $Z'$ 后完全相同。这样相减时无须先估计 $T$。写
$$
 C_{x0}=\sum_{i\in I}[(1+G_{0i})p_i^2+(1-G_{0i})q_i^2],\quad
 B=Z^2-(Z')^2.
$$
从实际值中扣掉平移后的单行值，两个差为
$$
 \begin{aligned}
 [x\Delta x]_{\rm diff}&=x^2(C_{x0}+2B)-2x D_0 q,\\
 [U\Delta U]_{\rm diff}&=U^2(2E+4B)+U(2R_0-4D_0 xp).
 \end{aligned}
$$
对偶时 $Z,D_0,R_0$ 同时变号，交换 $p,q$ 并交换 $C_{x0}$ 中的两种系数。因 $W=1+4x^2+4rU^2$，$x^2,|x|,U^2,|U|,|Ux|$ 除以 $W$ 都有统一上界。故两对数的总误差绝对值至多
$$
 C\big[E+|R_0|+D_0^2+|D_0|(|p|+|q|+|Z|)\big]
 \le\varepsilon K+C_\varepsilon f,
$$
其中 $K=p^2+q^2+2Z^2$ 只计主行与扭转。注意这个常数不需要主行势的先验界。由 (2) 及 $2(Z')^2\ge Z^2-2D_0^2$，
$$
 \Delta\Phi\ge\delta(K/2-2D_0^2)-\varepsilon K-C_\varepsilon f .
$$
取 $\varepsilon=\delta/4$，再用 $E\le2Z^2+Hf$。所以只要 $m>0$ 充分大，
$$
 \boxed{\qquad\Delta(\Phi+m F_I)\ge(\delta/8)(K+E).\qquad}
$$
对三个方向取公共常数并求和，用 §4 的跨轴论证即得 (M)。这里 $\delta=2-g/4$ 在 $g=8$ 消失，尚不能把这个端点加入多行结论。

## 9. 回到旋转解与联合取值

**直接适用。** 在单行 $|\alpha|\le\sqrt7$ 或多行 (M) 下，以上估计针对原变分问题的任意极小映射。结合[直接法](rotation-direct.md)、[远端与视界内部](rotation-edge.md)、[视界端点](rotation-rod.md)、[四维重建](rotation-spacetime.md)与[外区稿 §§9–11](rotation-section.md)的纸笔结果，可沿同一路线同时处理给定的 $(Q,J,h)$，无需小电荷或小旋转。常数可依赖这组数据。保留前稿关于外区及所选未来端的范围，不主张完成最大延拓、内部奇点或全解分类。

**检验范围和物理范围有区别。** 若接受[外区稿 §8](rotation-section.md)的开放性论证，对固定单行及固定 $(Q,J,h)$，从 $|\alpha|=\sqrt7$ 的正则数据还能延伸到邻近长度。对紧参数集可取共同邻域。这不产生对无界数据全体统一的超临界半径，也不违背 §5 的函数族上界。

**反向恢复。** 为构造一个解，可先删除零电荷行，再分组。每组取
$$
 q_j^2=\sum_{i\in I_j}Q_i^2,\qquad
 \beta_j=\sum_{i\in I_j} (Q_i/q_j)^2\alpha_i,\quad
 V_0=\operatorname{span}\{\beta_j\}.
$$
若 $\alpha_i-\beta_j\perp V_0$ 对每个组员成立，可用有效行 $\beta_j$ 解较小问题，再令物理场强 $F_i=(Q_i/q_j) F_j^{\rm eff}$。详见[外区稿 §12](rotation-section.md)。例如，

- 所有行相同且长度至多 $\sqrt7$，则可有任意有限个完全独立的实电荷，角动量同时任意有限。全零电荷取真空解。
- 两行 $(b,t),(b,-t)$ 配等绝对值的非零电荷，$|b|\le\sqrt7$，则 $t$ 无上界。此处改变电荷比例要重新检验。
- 对 (M) 的各个有效行可以分别应用同样的恢复。对角矩阵例子已允许各电荷自由指定，无需分组。

**尚待解决。** 对多个长度都超过 $\sqrt3$ 且不能分组的行，§7 的初始估计不再自动成立。值得寻找直接依赖全体势的比较函数，或从极小性推出比任意一阶数据更窄的检验条件。通用有限旋转闭式解及任意维推广均未完成。

## 10. 核验范围与复现

单行的核心 Lean 定理为 [RotationJointRange.range_iff](../LeanSmallProblems/BlackHoles/RotationJointRange.lean)。对任意实数 $g>0$，命题 admits g 逐一量化两个权重、四个内部系数及 §2 的全部实一阶数据。定理证明它等价于 $g\le8$。物理应用取 $g=1+|\alpha|^2$。这里是一组代数表达式的定理，未将四维场方程本身编码进 Lean。

| 模块 | 已形式化部分 |
| --- | --- |
| [JointLog](../LeanSmallProblems/BlackHoles/RotationJointLog.lean) | 强耦合恒等式、Cauchy 估计、对偶抵消与临界非负性 |
| [JointMix](../LeanSmallProblems/BlackHoles/RotationJointMix.lean) | 严格余量、中心微分平移的误差恒等式、给定误差界后的吸收 |
| [JointSharp](../LeanSmallProblems/BlackHoles/RotationJointSharp.lean) | 四个有理式、极限、六参数族必要条件及等号限制 |
| [JointRange](../LeanSmallProblems/BlackHoles/RotationJointRange.lean) | 弱耦合恒等式、两段构造与六参数族充要条件 |
| [JointObstruction](../LeanSmallProblems/BlackHoles/RotationJointObstruction.lean) | 横向测试、增益导数、区间估计和给定条带界后的矛盾 |

共 25 项定理。在仓库根目录按固定工具链运行

~~~text
lake build
lake env lean checks/joint-axioms.lean
~~~

第二条命令使用随附压缩包中的公理检查文件。五个模块用 Lean MCP 的 lean_diagnostic_messages 检查诊断，并分别用 lean_verify 抽核 paired、coercive、sharp、range_iff 和 strip。逐条公理报告、诊断及构建日志一并附在压缩包中。

**纸笔部分。** 包括 §2 将物理方程化为代数测试、§4 跨轴与边界判据、§6 凸性和一致割线估计、§§7–8 弱行误差控制及与原方程的对应、§9 所有时空应用。前稿依赖及本文仍需独立复核，尚未作原创性或优先权认定。
