# 有限旋转的对数比较与普通外轴正则性

后续的[联合比较函数](rotation-joint.md)将单行覆盖范围扩至长度 $\sqrt7$，并给出含一条较强耦合行的多行条件及两类函数的限制。

## 1. 不要求整个靶空间曲率非正

沿用[变分稿](rotation-direct.md)中的四维定常轴对称模型。拉氏量为 $16\pi\mathcal L=\mathcal R-\frac12|d\sigma|^2-\sum_i e^{-\alpha_i\cdot\sigma}F_i^2$，无磁单极、轴子或标量势。电磁场和标量场各有任意有限个。指定实耦合矩阵 $A$（行向量 $\alpha_i$）、任意独立实电荷 $Q_i$、有限实角动量 $J$ 及非极端轴段长 $h>0$，不指定质量。研究前稿容许类中的任一全局极小映射。

**定理（纸笔草稿，依赖前稿，待复核）。** 令
$$
 G=AA^{\mathsf T},\qquad e_i=\sum_{j\ne i} (|G_{ij}|-1)_+ .
$$
若每行满足
$$
 \boxed{\qquad G_{ii}\le3,\qquad\big(e_i=0\quad\text{或}\quad
 40e_i<3-G_{ii}\big)\quad} \tag{T}
$$
其中行长限制始终要求，则普通外轴处处正则。没有额外的 $Q,J,h$ 小量假设。特别地，所有行长至多 $\sqrt3$ 且不同两行内积的绝对值至多一时，允许等号和任意场数。常数 40 是充分估计，未作最优性主张。

**严格扩大。** 取任意 $n\ge2$ 及 $G=3I_n$。[前稿 §5](rotation-section.md)的两行负余项测试可使完整曲率表达式为负，即有正截面曲率。此时旧条件 (A) 要求 $1\le0$，新条件 (T) 成立。另一个例子是两行长度平方均为二，内积 $101/100$，新条件因 $40/100<1$ 通过，旧的内积条件失败。

**结果范围。** 本文给出替代靶距离的局部比较。结合[端点稿](rotation-rod.md)及[外区稿 §§8–12](rotation-section.md)，可在这些参数下应用相同的四维重建、数据开放性与所选未来端的逃逸判定。没有证明任意实矩阵下的全域正则性或通用闭式解。§10 给出本方法的明确失效机制。

## 2. 一个普通轴点的归一化变量

在不碰视界段的外轴小圆柱中，从 $\chi_i,Y$ 减去该段轴常数，$\psi_i$ 的轴迹已为零。令 $\rho$ 为 Weyl 横向距离，$u=\log X=2\log\rho+v$。记
$$
 w=(u/2,\sigma/2),\quad e=(1,0),\quad a_i=(1,-\alpha_i),\quad b_i=(1,\alpha_i),
 \qquad g_i=1+G_{ii}.
$$
下列梯度、散度与 Laplace 算子都在辅助平直三空间中计算。用小写表示归一化势与电磁微分，用 $Z$ 表示扭转微分，
$$
 \begin{aligned}
 x_i&=e^{-a_i\cdot w}\chi_i,& p_i&=e^{-a_i\cdot w}d\chi_i,& A_i&=a_i\cdot dw,\\
 y_i&=e^{-b_i\cdot w}\psi_i,& q_i&=e^{-b_i\cdot w}d\psi_i,& B_i&=b_i\cdot dw,\\
 z&=\tfrac12 e^{-u}(Y-2\sum_i\psi_i\chi_i),&
 Z&=\tfrac12 e^{-u}(dY-4\sum_i\psi_i d\chi_i),& l&=du/2 .
 \end{aligned}
$$
这里 $z$ 不表示轴向坐标。写
$$
 K=\sum_i(|p_i|^2+|q_i|^2)+2|Z|^2,\qquad
 D=Z+\sum_i(y_i p_i-x_i q_i).
$$
由[重建稿 §5](rotation-spacetime.md)与变分方程，在轴外有
$$
 \begin{aligned}
 -\Delta w&=\sum_i(a_i|p_i|^2+b_i|q_i|^2)+2e|Z|^2,\qquad -\Delta(v/2)=K,\\
 \operatorname{div}p_i&=A_i\cdot p_i+2Z\cdot q_i,\qquad
 \operatorname{div}q_i=B_i\cdot q_i-2Z\cdot p_i,\\
 \operatorname{div}Z&=2l\cdot Z,\qquad A_i+B_i=2l .
 \end{aligned}
$$
目标是在任一这样的圆柱内找到局部有界的函数 $P$，使 $\Delta P\ge cK$，$c>0$。这样 $P+cv/2$ 可用于次平均估计。不同圆柱可以用不同的 $c$。

## 3. 第一层比较与扭转配方

置 $X_i'=x_iA_i,\ Y_i'=y_iB_i$。由 §2，
$$
 dx_i=p_i-X_i',\qquad
 \Delta x_i=x_i(|A_i|^2-a_i\cdot\Delta w)+2Z\cdot q_i .
$$
磁分量交换 $x,p,A,a$ 与 $y,q,B,b$，扭转混合项变号。令
$$
 F_i=\log(1+g_i x_i^2)+\log(1+g_i y_i^2),\qquad F=\sum_i F_i .
$$
用带符号标签 $\mu=(i,\epsilon)$，$\epsilon=\pm1$。对正负号分别取
$$
 (s_\mu,P_\mu)=(x_i,q_i)\ \text{或}\ (y_i,-p_i),\quad
 d_\mu=\frac{g_i s_\mu^2}{1+g_i s_\mu^2},\quad
 L_\mu=\frac{g_i|P_\mu+2s_\mu Z|^2}{1+g_i s_\mu^2},\quad
 N_\mu=d_\mu |P_\mu|^2 .
$$
这里 $P_\mu$ 特意配对相反的电磁分量。另记
$$
 R_{i+}=\frac{g_i|(1-g_i x_i^2)p_i-2X_i'|^2}{(1+g_i x_i^2)^2}
$$
及交换后的 $R_{i-}$。对 $\nu=(j,\delta)$ 令 $c_{\mu\nu}=1-\epsilon\delta G_{ij}$（$i\ne j$），同一行置零。链式法则和[静态平方公式](rotation-section.md)给
$$
 \boxed{\Delta F=\sum_{\mu=(i,\epsilon)}
 [R_\mu+L_\mu+(4-g_i)N_\mu]+
 2\sum_{\mu,\nu}c_{\mu\nu}d_\mu|P_\nu|^2 .}
$$
具体地，把同一行的 $g_i|P_\mu|^2$ 分给带 $s_\mu$ 的项。略去下标后，它与
$$
 2d[(2-g)|P|^2+2|Z|^2]+\frac{4gs}{1+gs^2}Z\cdot P
$$
合成 $L+(4-g)N$。平方中必须是 $2s Z$。分配只在同一行内发生，故把外层和限制到该行也给出 $\Delta F_i$，内层 $\nu$ 仍遍历全部标签。

## 4. 允许部分交叉内积超过一

若 $|G_{ij}|\le1$（$i\ne j$），§3 右边已是非负项之和。本节处理少量负系数。对每个微分方向单独估计，记 $\zeta=2Z$。由 $1\le g_i\le4$ 及平方不等式，
$$
 (1-d_\nu)|P_\nu|^2\le 2L_\nu+2d_\nu|\zeta|^2,\qquad
 d_\mu^2|\zeta|^2\le 2L_\mu+8N_\mu .
$$
第一式将 $P_\nu$ 写为 $(P_\nu+s_\nu\zeta)-s_\nu\zeta$。第二式反过来估计 $s_\mu\zeta$，再乘 $g_i d_\mu/(1+g_i s_\mu^2)$。所以
$$
 \begin{aligned}
 d_\mu |P_\nu|^2
 &\le N_\nu+2L_\nu+2d_\mu d_\nu|\zeta|^2\\
 &\le 2L_\mu+4L_\nu+8N_\mu+9N_\nu .
 \end{aligned}
$$
令 $E_{\mu\nu}=(-c_{\mu\nu})_+$，对称且行和为 $e_i$。由有序双和的对称性得到
$$
 \begin{aligned}
 \Delta F\ \ge\ &\sum_{\mu=(i,\epsilon)}
 [R_\mu+(1-12e_i)L_\mu+(4-g_i-34e_i)N_\mu]\\
 &+2\sum_{\mu,\nu}(c_{\mu\nu})_+d_\mu |P_\nu|^2 .
 \end{aligned}\tag{1}
$$
在 (T) 下，$L_\mu$ 的系数严格正，$N_\mu$ 的系数非负且只能在 $g_i=4,e_i=0$ 时为零。因此 $F$ 次调和。

**跨轴原则。** 令 $\tau=\log(\rho_0/\rho)$。由[外区稿 §6](rotation-section.md)的切片估计，沿几乎每条横向切片有 $F+\log(1+z^2)\le C(1+E)$，$E$ 是该切片的径向能量，对轴向坐标可积。$v$ 的绝对值至多 $C+2\sqrt{\tau E}$。对这些上界控制的轴外次调和函数，具体地，用在 $\tau\le L$ 为一、$\tau\ge 2L$ 为零的光滑截断测试。二阶截断项的积分误差由 $C L^{-2}\int_L^{2L}(1+\sqrt\tau)d\tau$ 控制，交叉项指数衰减。故可跨轴保持弱次调和性。故在较小圆柱中 $F$ 有界，所有 $x_i,y_i$ 也有界。

## 5. 第二层比较控制中心势

设 $H=zl$，定义
$$
 R=\sum_i [X_i'\cdot q_i-Y_i'\cdot p_i+Z\cdot(x_i p_i+y_i q_i)] .
$$
由 §2 的三条散度式及乘积法则，
$$
 dz=D-2H,\qquad \Delta z=4z|l|^2+2zK+2R .
$$
特别地，
$$
 \Delta(z^2)=|D|^2+|D-4H|^2+4z^2K+4zR . \tag{2}
$$
这还不能直接用于最大值原理，因为最后一项不定号，且 $z^2$ 的跨轴可积性尚未得到。先取常数 $b>0$。计算得
$$
 \begin{aligned}
 \Delta\log(b+z^2)
 ={}&\frac{4z^2K+4zR}{b+z^2}+\frac{b-z^2}{b(b+z^2)}|D|^2\\
 &+\frac{|(b-z^2)D-4bH|^2}{b(b+z^2)^2}.
 \end{aligned}
$$
由 §4 的局部有界性与 (1) 中的 $R_\mu$，有
$$
 |D|^2\le C K,\qquad
 \sum_i(|X_i'|^2+|Y_i'|^2)\le C(K+\Delta F),\qquad
 |R|\le C(K+\Delta F).
$$
先取 $b$ 足够大，使负的 $|D|^2$ 项至多损失 $K/2$。在 $|z|>M$ 上取 $M\ge\sqrt b$ 且 $4C/M\le1/2$。于是 $\Delta[F+\log(b+z^2)]\ge0$ 在该开集成立。故
$$
 F+\max\{0,\log(b+z^2)-\log(b+M^2)\}
$$
在整个去轴圆柱弱次调和。可在 $M$ 略小的阈值上先取得估计，以便在切换处直接使用局部最大值。由 §4 的跨轴原则，缩小圆柱后 $z$ 也有界。

## 6. 找出第一层估计漏掉的方向

逐个欧氏微分方向看二次式，以下字母暂指该方向的实分量。把归一化坐标 $(x,y,z)$ 限制在包含其像的紧盒中。用
$$
 \xi=(p_i,q_i,X_i',Y_i',Z,H)_{i=1}^n
$$
表示斜率，其中 $Z,H$ 各只出现一次。允许这些实数相互独立。记 $f$ 为 §3 的 $\Delta F$ 右边在该方向的二次式。$f$ 和 (2) 的右边在扩大的变量空间都连续，无需除以 $x_i,y_i,z$。

**零方向。** 当 $f=0$，由 (1)
$$
 q_i=-2x_i Z,\quad p_i=2y_i Z,\qquad
 2X_i'=(1-g_i x_i^2)p_i,\quad
 2Y_i'=(1-g_i y_i^2)q_i . \tag{3}
$$
因此 $D=(1+2\sum_i(x_i^2+y_i^2))Z$。若 $Z=0$，除 $H$ 外斜率全零。若 $Z\ne0$，称 $x_i^2+y_i^2>0$ 的行为活动行。由 $N_\mu$ 项，活动行均满足 $g_i=4,e_i=0$。所有活动行与其余行之间的 $c_{\mu\nu}$ 均非负，(1) 使其对应交叉项逐个为零。非活动行的 $d_\mu$ 为零，故在所有零方向上
$$
 dF_i=0,\qquad (\Delta F_i)_{\xi}=0\qquad\text{对每个 }i .
$$
这里 $dF_i$ 指代入斜率的方向微分，等于 $g_i(x_i p_i+y_i q_i)=0$。第二式按 §3 的逐行分配理解。

若某行同时有 $x_i y_i\ne0$ 且 $Z\ne0$，则它是唯一活动行。否则另一个活动符号会要求 $1-G_{ij}=1+G_{ij}=0$。在其余零方向上 $R=0$，因为由 (3) 第 $i$ 行对 $R$ 的贡献为 $2g_i x_i y_i(x_i^2-y_i^2) Z^2$。所以在这些方向上只要 $|\xi|=1$，(2) 就严格为正。

## 7. 一行同时激发两种势时的补充平方

仅对 $g_i=4$ 的行引入
$$
 U_i=z-x_i y_i,\qquad W_i=1+4x_i^2+4U_i^2 .
$$
先说明 $\Delta W_i$ 也是扩大的斜率空间内的连续二次式。略去下标，用 $T=2H-yX'-xY'$ 表示实际斜率中的 $2lU$。令
$$
 C_x=-a_i\cdot\Delta w,\qquad C_y=-b_i\cdot\Delta w ,
$$
由 §2 知 $C_x+C_y=2K$。直接展开给
$$
 \begin{aligned}
 dU&=D-yp-xq-T,\\
 U\Delta U&=T^2+2U^2K+
 U[2R-2yZq+2xZp-2pq+2pY'+2qX'] .
 \end{aligned}
$$
第二式先将含 $A_i,B_i$ 的二次项合成 $4l^2U^2$，再取扩大的表达式。又有 $x\Delta x=(X')^2+x^2 C_x+2xZq$。由此定义 $w_i=(\Delta W_i)_\xi$。

**唯一活动行情形。** 其余标签的势和电磁斜率均为零，$C_x=4p^2-2q^2+2Z^2$。代入上式，$dU=Z-2xq-T$，方括号化为 $4X'q+4Zxp-2pq$。有恒等式
$$
 \boxed{\begin{aligned}
 w_i={}&4(p^2+Z^2)W_i+4(2xp+2UZ)^2\\
       &+4(p-2X'-2Uq)^2+4(-Z+2xq+2T)^2 .
 \end{aligned}}
$$
这是 $X',T$ 独立时也成立的多项式恒等式。可直接展开 $8[(dx)^2+x\Delta x+(dU)^2+U\Delta U]$ 验证。因此当 $Z\ne0$，唯一活动行的 $w_i$ 严格为正，无须对 $z$ 的符号作假设。

## 8. 让局部修正同时适用于所有方向

在 §6 的紧盒与单位斜率球面的乘积上，令 $N=\{f=0\}$，令 $b_0$ 为 (2) 的右边。考虑紧集 $B=\{\xi\text{ 及坐标属于 }N,\ b_0\le0\}$。若为空，只用 $z^2$。否则由 §§6–7，$B$ 上 $Z\ne0$，每点恰有一个活动行 $i$，且 $g_i=4$。以该行分割成 $B_i$。在 $B$ 上只要其它 $F_j=0$ 就属于 $B_i$，故各 $B_i$ 紧。

**切换只看行对数。** 记 $\pi=(F_1,\ldots,F_n)$。对非空的 $B_i$，$\pi(B_i)$ 与 $\pi(N\cap\{w_i\le0\})$ 是不交紧集。事实上，前一像中的向量只有第 $i$ 个分量非零，任一同像零方向也只有该行的坐标非零。若 $Z\ne0$，§7 给 $w_i>0$。若 $Z=0$，有 $H\ne0$，仍由最后一个平方得 $w_i>0$。故可取非负光滑函数 $\eta_i$ 在前一像上为一，支集避开后一像。空集对应的函数取零。

取 $P_0=z^2+M\sum_i\eta_i(\pi)W_i$，$M>0$。在 $N$ 上，因为每个 $dF_j$ 及 $(\Delta F_j)_\xi$ 都为零，乘积法则精确给出
$$
 (\Delta P_0)_\xi=b_0+M\sum_i\eta_i(\pi)w_i .
$$
和式在 $N$ 上非负，在 $B$ 上严格为正。由紧性取同一个充分大的 $M$，使右边在 $N$ 上严格为正。

最后令 $P=P_0+mF$。扩大变量空间上的 $(\Delta P_0)_\xi$ 连续，由紧性存在 $m\ge0,c>0$，使 $(\Delta P)_\xi\ge c$ 在整个单位斜率集上成立。具体可先覆盖 $N$ 的一个开邻域，再用补集上 $f$ 的正下界。按二次齐次性还原，代入实际微分并对方向求和，得到 $\Delta P\ge(c/2)K$。

## 9. 回到原来的边界与时空

在小圆柱里 $P$ 局部有界。由 §8 及 $-\Delta(v/2)=K$，$P+cv/4$ 在轴外次调和。再次使用 §4 的跨轴原则和次平均不等式，得到 $v$ 局部有上界。这个论证在每一点附近重新选常数，不需要参数族有统一的场幅上界。

由[边界稿](rotation-edge.md)，$-\Delta v=2K$ 在跨轴的分布意义成立。对任一轴心 $\xi_0$，用球面均值公式积分，得
$$
 \int_{|\xi-\xi_0|<r}\frac{K(\xi)}{|\xi-\xi_0|}\,d^3\xi<\infty .
$$
确切地，局部球内源的 Newton 势与 $v$ 相差调和函数。对该非负势取球面均值，核为 $1/\max(l,|\xi-\xi_0|)$ 乘固定常数，半径 $l$ 趋零时用单调收敛。由边界稿 §§8–11 的源势判据，轴附近得到重建所需的解析消失阶。

**联合实现。** 对全部满足 (T) 的矩阵，结合[直接法](rotation-direct.md)、[视界端点](rotation-rod.md)及[四维重建](rotation-spacetime.md)的证明草稿，可同时指定 $Q,J,h$。若先按[外区稿 §12](rotation-section.md)分组，令
$$
 q_g^2=\sum_{i\in g}Q_i^2,\quad
 \beta_g=\sum_{i\in g}\frac{Q_i^2}{q_g^2}\alpha_i,\quad V=\operatorname{span}\{\beta_g\},
$$
删除不带电行后，若每个 $\alpha_i-\beta_g\perp V$ 且有效行 $\beta_g$ 满足 (T)，则按 $F_i=(Q_i/q_g)F_g$ 恢复原规范场强。此处 $F_i$ 指物理场强。只给原模型某个解，未要求所有原模型极小映射都采用此分组。

例如可取 $n$ 个相互正交、长度恰为 $\sqrt3$ 的有效行。每行再拆成 $\beta_g\pm t_g u_g$，$u_g$ 垂直于全部有效行，组内两电荷绝对值相同。各 $t_g$ 独立且无上限，$J$ 仍任意。任意修改组内电荷比例都须重查分组条件。

## 10. 长度阈值与验证边界

**第一层对数的反向检验。** 假定有一行 $g=1+|\alpha|^2>4$。在一个微分方向取
$$
 x=1,\quad y=t>0,\quad p=0,\quad q=1,\quad Z=-1/2,\quad
 X'=0,\quad Y'=(1-gt^2)/2.
$$
其余行的归一化电磁势和微分都为零。由于该行的 $a,b$ 线性独立，可以指定 $A_i=0,\ B_i=Y'/t$，这与实际一阶数据兼容。两项 $R_\mu$ 为零，§3 的二次式为
$$
 f=(4-g)\frac{g}{1+g}+\frac{gt^2}{1+gt^2}<0
 \qquad\text{只要}\quad 0<t^2<\frac{g-4}{1+g}.
$$
因此对单行，$|\alpha|\le\sqrt3$ 恰好刻画这一个 $F$ 对任意一阶数据的非负性。对多行，行长上界仍必要，(T) 的交叉限制只证明了充分性。此处只测试点态二次式，未构造带奇点的极小映射。要继续推广，可以改变第一层函数，或使用极小映射额外满足的约束。

**核验清单。** 新增五个 Lean 模块，共 26 项定理。

- [电磁与中心配方](../LeanSmallProblems/BlackHoles/RotationTwistSquare.lean) 核验 §3 的因子二、§5 的两个中心恒等式及零方向代换。
- [交叉估计](../LeanSmallProblems/BlackHoles/RotationTwistBudget.lean) 与[矩阵检验](../LeanSmallProblems/BlackHoles/RotationTwistTest.lean) 核验单项吸收、有限有序求和、系数余量和 §10 的负例。
- [临界行](../LeanSmallProblems/BlackHoles/RotationTwistCritical.lean) 核验平移与补充平方，含独立斜率版本。[修正](../LeanSmallProblems/BlackHoles/RotationTwistPatch.lean) 核验隔离、正性以及从零集到紧集的一般组合引理。

靶空间方程与系数的对应、跨轴截断、切换函数构造、完整 PDE 正则性与时空解释仍属纸笔证明。尤其需独立复核[边界稿 §§5–10](rotation-edge.md)的紧性与提升，以及本文 §§6–8 对扩大斜率空间的使用。未判断文献优先权。
