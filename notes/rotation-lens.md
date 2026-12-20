# 有限旋转与任意耦合矩阵下的普通轴标量判据

[后续研究](rotation-scale.md)排除坏点的次对数发散，给出源的对偶范数判据，并研究任意维的估计与物理通量。

## 1. 正则性可以只查标量场

在[直接法](rotation-direct.md)的四维定常轴对称系统中，任取有限个 Maxwell 场和实标量场、实耦合行 $\alpha_i$、独立实电荷 $Q_i$、有限角动量 $J$ 和非极端轴段长 $h>0$。耦合因子为 $e^{-\alpha_i\cdot\sigma}$，无磁单极、轴子或标量势。固定一份约化全局极小映射，取普通外轴点 $O$。以下只用不碰视界的邻域，$r=|\xi-O|$ 是辅助平直三空间的距离。

写 $T=\sigma/2$，$B=\max_i|\alpha_i|$。在柱坐标 $(\rho,\zeta)$ 中置
$$
 A=\max_i |\alpha_i\cdot\partial_\rho T|^2+
   \max_i |\alpha_i\cdot\partial_\zeta T|^2 .
$$
空集的最大值按零处理。$A$ 只看进入耦合因子的标量组合。用 $\max_i|\nabla(\alpha_i\cdot T)|^2$ 替代它至多差两倍。

**标量判据。** 对每个这样的极小映射和轴点，下列三条等价。

1. $O$ 有一个邻域满足[边界稿](rotation-edge.md)的轴解析性及势的消失阶。
2. 对某个小球有 $\displaystyle\int_{B_R(O)} A\,dV/r<\infty$。
3. 各 $\alpha_i\cdot\sigma$ 沿轴外趋近 $O$ 时都有有限极限。

这里 $dV=\rho\,d\rho\,d\zeta$，已除掉方位角因子。更强地，第三条可以换成每一行在某个共同小球上的振幅都小于同一个正数 $\delta(B)$。无需预先知道任何轴值。§8 给出这个加强及一个带符号的源项判据。

**意义和边界。** [原判据](rotation-edge.md)要检查电、磁和扭转能量的 Newton 势。本稿将它归约为标量梯度的一个积分。没有行长上限，亦不要求 $J$ 小。这个归约没有证明该积分永远有限。全文是待复核的证明稿，Lean 只覆盖 §9 列明的步骤。

## 2. 从场方程提出联合对数

减去本轴段的势常数，沿用[扭转稿 §2](rotation-twist.md)的约定。令 $u=\log X=2\log\rho+v$，$l=du/2$，$s_i=\alpha_i\cdot dT$。置
$$
\begin{aligned}
 (x_i,p_i)&=e^{-u/2+\alpha_i\cdot T}(\chi_i,d\chi_i),\\
 (y_i,q_i)&=e^{-u/2-\alpha_i\cdot T}(\psi_i,d\psi_i),\\
 t&=e^{-u}(Y-2\textstyle\sum_i\psi_i\chi_i),\qquad
 Z=\tfrac12 e^{-u}(dY-4\textstyle\sum_i\psi_i\,d\chi_i).
\end{aligned}
$$
$t$ 是前稿中心势的两倍。下列量对全部行一起求和，
$$
\begin{aligned}
 D&=\sum_i(x_i^2+y_i^2),& P&=\sum_i(|p_i|^2+|q_i|^2),& K&=P+2|Z|^2,\\
 R&=\sum_i(x_i p_i+y_i q_i),&
 C&=\sum_i(y_i p_i-x_i q_i),&
 V&=\sum_i(x_i^2-y_i^2)s_i,\\
 M&=\sum_i s_i\cdot(x_i q_i+y_i p_i),&
 G&=\sum_i\alpha_i(|p_i|^2-|q_i|^2).
\end{aligned}
$$
这里 $R$ 表示一形式，球半径另写。弱方程 $-\Delta(v/2)=K,\ \Delta T=G$ 在整个小球成立，$|G|\le BK$，参见[边界稿 §2](rotation-edge.md)。轴外设
$$
 w=1+D,\qquad H=w^2+t^2,\qquad F=\log H,\qquad d_0=D/w .
$$
由 $dx_i=p_i-x_i(l-s_i)$ 和 $dy_i=q_i-y_i(l+s_i)$，
$$
 dw=2(R-Dl+V),\quad dt=2(Z+C-tl),\quad
 \operatorname{div}R=P-2Z\cdot C .
$$
最后一式用 $\operatorname{div}p_i=(l-s_i)\cdot p_i+2Z\cdot q_i$ 和 $\operatorname{div}q_i=(l+s_i)\cdot q_i-2Z\cdot p_i$。再用 $\operatorname{div}Z=2l\cdot Z$ 得
$$
\begin{aligned}
 \Delta w&=2(P-2Z\cdot C-l\cdot dw+DK+\operatorname{div} V),\\
 \Delta t&=4t|l|^2+2tK-4l\cdot C+4Z\cdot R-4M .
\end{aligned}
$$

## 3. 反演配方保留横向导数余量

以下逐个正交方向取实分量，$P,K,M$ 同样只取该方向的二次项。先在 §2 的微分公式中将 $V,\operatorname{div}V,M$ 换为零，记对应的 $\Delta F$ 贡献为 $F_0$。这是代数分拆，不需改变映射。令
$$
\begin{aligned}
 a_0&=H-2w,\qquad b_0=2(tZ+wR+tC),\\
 L&=a_0l-b_0,\qquad N=a_0 Z+2(tl-wC+tR),\\
 E&=P+Z^2,\qquad U=H^2(l^2+E)-L^2 .
\end{aligned}
$$
直接展开 $\Delta\log H$ 得到
$$
 \boxed{H^2 F_0=2(KH^2+U+N^2).}\tag{1}
$$
具体地，把 $dw,dt,\Delta w,\Delta t$ 的基准式依次代入
$$
 2H((dw)^2+(dt)^2+w\Delta w+t\Delta t)-4(w\,dw+t\,dt)^2 .
$$
[有限和引理](../LeanSmallProblems/BlackHoles/RotationDropGram.lean)给 $R^2+C^2\le DP$。因此
$$
 (wR+tC)^2\le HDP,\qquad
 b_0^2\le4(t^2+HD)E=(H^2-a_0^2)E .
$$
置 $b=H^2-a_0^2$。Cauchy 不等式给 $U\ge0$。还需要一个保留 $l$ 的界。若 $b>0$，则
$$
 bU=(bl+a_0 b_0)^2+H^2(bE-b_0^2),\qquad
 b^2 l^2\le 2bU+2a_0^2 bE .
$$
所以 $4HDl^2\le bl^2\le2(U+H^2E)$。当 $b=0$ 时同样成立，因 $D=t=b_0=0$。由 $E\le K$ 和 (1)，
$$
 \boxed{F_0\ge K+2(D/H)l^2.}\tag{2}
$$
这个余量允许 $l$ 含有 $d\log\rho$。单独把 $l$ 当作平方可积函数会在轴上出错。

## 4. 把标量微分留下的散度穿过轴

恢复全部项，定义向量场 $\eta=4wV/H$。对每个方向，§2 给
$$
 \Delta F-\operatorname{div}\eta-F_0
 =\frac{8V}{H^2}\big[(t^2-w^2)(l+R)-2wt(Z+C)\big]-\frac{8tM}{H}.
 \tag{3}
$$
这里散度按相同方向拆分。直接检验时 $dw$ 比基准式多 $2V$，$\Delta w$ 多 $2\operatorname{div}V-4lV$。减去散度后 $V^2$ 项恰好消失。

记 $a=\max_i|s_i|$ 为本方向的最大值。由有限和 Cauchy 不等式，
$$
 |V|\le Da,\quad |M|\le a\sqrt{DP},\quad
 |R|,|C|\le\sqrt{DP}.
$$
用 $|2wt|,|t^2-w^2|\le H$ 和 $D,D^{3/2},|t|\sqrt D\le H$，(3) 右侧的绝对值至多
$$
 8a\sqrt{D/H}\,|l|+32a\sqrt K .
$$
对第一项用 (2) 吸收，第二项用掉 $K/2$。两次配方分别损失 $8a^2,512a^2$。对方向求和，方位角微分为零，得到
$$
 \boxed{\Delta F\ge K/2-520 A+\operatorname{div}\eta,\qquad
 |\eta|\le 4d_0\sqrt A .}\tag{4}
$$
在轴外，(4) 没有限制任何一阶数据。它允许负项，也保留了需要积分的散度，所以不触犯[点态比较函数的障碍](rotation-face.md)。

**分布延拓。** [外区稿 §6](rotation-section.md)给沿几乎每条水平切片 $0\le F\le C(1+E(\zeta))$，其中 $E$ 对 $\zeta$ 局部可积。取 $\tau=\log(\rho_0/\rho)$，在 $L\le\tau\le2L$ 光滑截断。$F$ 乘二阶截断的积分为 $O(L^{-1})$，一阶交叉项指数衰减。$\eta\in L^2$，截断梯度的 $L^2$ 范数是 $O(L^{-1/2})$。其余项局部可积。故 (4) 在整个小球中分布成立，全程未取未知的轴上点值。

## 5. 水平切片上的 Newton 核估计

现在估计散度所带的 $d_0$，要用实际解的方程和轴迹。以下 $C$ 表示可变的绝对常数，$C_*$ 允许依赖局部解及选定球，$\Lambda=1+B^2$。以 $O$ 为原点，固定小球 $B_{r_*}$。令 $\mu=K\,dV$ 在球外延零。函数
$$
 f_i^\pm=v/2\mp\alpha_i\cdot T
$$
的负 Laplace 源绝对值至多 $\Lambda K$。在球内它们各自等于该源的局部三维 Newton 势加调和函数。因弱方程已跨轴，这里没有轴支撑的附加源。调和部分在半球内有共同梯度界 $C_*$。

取尺度 $0<R<r_*/16$，将 $\mu|_{B_{8R}}$ 投影到 $\zeta$ 轴为 $\nu_R$，置
$$
 m_R(\zeta)=\sup_{s>0}\frac{\nu_R([\zeta-s,\zeta+s])}{2s},\qquad
 b_R=C_*R+C\Lambda R\int_{8R<r<r_*}\frac{d\mu}{r^2}.
$$
对 $|\zeta|\le R,\ 0<\rho'\le\rho\le R$，有
$$
 |f_i^\pm(\rho',\zeta)-f_i^\pm(\rho,\zeta)|
 \le b_R+C\Lambda m_R(\zeta)(1+\log(\rho/\rho')).\tag{5}
$$
**核的检查。** 远部用 $|\nabla r^{-1}|=r^{-2}$。近部把距离倒数绕源环平均。观察半径为 $a$，轴向差为 $b$ 时，平均核在 $0<|b|\le a$ 至多
$$
 C a^{-1}(1+\log(a/|b|)).
$$
源环半径在 $[a/2,2a]$ 外时由横向距离即得。区间内用 $1-\cos\theta\ge2\theta^2/\pi^2$，对 $(b^2+c a^2\theta^2)^{-1/2}$ 积分。故 $|b|\le a$ 的贡献由二进分层求和至多 $C m_R$。当 $a<|b|\le\rho$，用 $1/|b|$，至多再花 $C m_R(1+\log(\rho/a))$。分别取 $a=\rho,\rho'$。对 $|b|>\rho$ 直接估两核之差 $\le\rho/b^2$，代价 $C m_R$。常数吸收体积归一化，(5) 成立。

## 6. 一层球壳上的估计与逐层求和

若 $b_R\le1$ 且 $C\Lambda m_R\le1/2$，则 (5) 给
$$
 \frac{e^{f_i^\pm(\rho',\zeta)}}{e^{f_i^\pm(\rho,\zeta)}}
 \le e^{3/2}\sqrt{\rho/\rho'} .
$$
沿该切片从轴迹零积分。以电势为例，$\partial_\rho\chi_i=\rho e^{f_i^+}p_{i,\rho}$。由 Cauchy 不等式，
$$
 |x_i(\rho,\zeta)|^2
 \le \int_0^\rho |p_{i,\rho}|^2 s\,ds
 \int_0^\rho \frac{s}{\rho^2}\,e^{2(f_i^+(s,\zeta)-f_i^+(\rho,\zeta))}\,ds
 \le e^3\int_0^\rho |p_{i,\rho}|^2s\,ds .
$$
磁势同理。只需几乎每条切片，轴迹由[外区稿 §6](rotation-section.md)识别。因 $d_0^2\le D$，好切片求和无行数损失。坏切片直接用 $d_0^2\le1$。一维极大函数弱型估计给 $C\Lambda m_R>1/2$ 的长度至多 $C'\Lambda\mu(B_{8R})$，由超阈值区间选不交子族再放大五倍即得。若 $b_R>1$，整个区间长度至多 $2R b_R$。故
$$
 \int_{R/2<r<R}d_0^2\,\frac{dV}{r^3}
 \le C\Lambda\frac{\mu(B_{8R})}{R}+C b_R .\tag{6}
$$
固定 $R_0<r_*/16$，取 $R=2^{-j}R_0$，$j=0,\ldots,n-1$，$\epsilon=2^{-n}R_0$。记
$$
 I_\epsilon=\int_{r<R_0}\frac{K\,dV}{\max(r,\epsilon)},\quad
 L_\epsilon=\int_{\epsilon<r<R_0} d_0^2\,\frac{dV}{r^3}.
$$
对每个源点，近部之和 $\sum_{8R\ge r}1/R\le C/\max(r,\epsilon)$。远部 $\sum_{8R<r}R/r^2\le C/r$，且只在 $r>\epsilon$ 出现。球外固定部分和调和部分均有界。因此存在 $q=C\Lambda\ge1$ 使
$$
 \boxed{L_\epsilon\le C_*+q I_\epsilon.}\tag{7}
$$

## 7. 消去散度并得到定量判据

记 $S_\epsilon=\int_{r<R_0}A\,dV/\max(r,\epsilon)$。取非负径向光滑截断 $\theta$，在 $B_{R_0}$ 上为一，支撑在 $B_{2R_0}$。以
$$
 \phi_\epsilon=\theta(r)/\max(r,\epsilon)
$$
测试 (4)。为避免对球面上的 $F$ 作任何假设，先用非负光滑核卷积测试函数，再令卷积半径趋零。固定 $\epsilon$ 时函数一致收敛，梯度在 $L^2$ 收敛。$\Delta\phi_\epsilon$ 是内球面上的负测度加固定外环光滑项。因 $F\ge0$，左边至多为固定常数。外环中其余积分也与 $\epsilon$ 无关。故
$$
 I_\epsilon\le c+1040 S_\epsilon+8 U_\epsilon,\qquad
 U_\epsilon=\int_{\epsilon<r<R_0}\frac{d_0\sqrt A}{r^2}\,dV
 \le\sqrt{S_\epsilon L_\epsilon}.
$$
用 $8U_\epsilon\le L_\epsilon/(2q)+32qS_\epsilon$ 及 (7)，得
$$
 \boxed{I_\epsilon\le C_*+k S_\epsilon,\qquad
          k=2080+64q.}\tag{8}
$$
所有加性常数都与内截断无关。$k$ 可以取为 $C(1+B^2)$，与场数、轴点及 $Q,J,h$ 无关。这里未优化或数值标定绝对常数。

**双向核对。** 单调收敛与 (8) 表明标量积分有限即有 $\int K/r<\infty$。由[边界稿 §§8–11](rotation-edge.md)在 $F_{\rm edge}=2K$ 的结论，得到整个邻域的正则性。反之，正则时 $A$ 局部有界，积分有限。特别地，若有坏点，则对一切充分小的上述截断
$$
 S_\epsilon>I_\epsilon/(2k),\qquad I_\epsilon\longrightarrow\infty .
$$
单纯有限总能量不足以推出加权积分有限。在三维中，局部密度 $1/r^2$ 就有这个差别。此例只说明积分的区别，未声称它符合场方程。

## 8. 振幅、标量源及超临界分支

任取常向量 $c$，记 $W_c=[(c-T)\cdot G]_+$，令 $W_\epsilon$ 为它在 $B_{R_0}$ 中按 $1/\max(r,\epsilon)$ 加权的积分。$T$ 局部属于 $H^1$，$G$ 仅先验属于 $L^1$。仍有
$$
 S_\epsilon\le B^2(C_*+W_\epsilon).\tag{9}
$$
证明时只需考虑 $W_c$ 在球内可积的情形。本节另取 $0\le\theta\le1$ 支撑在 $B_{R_0}$ 内且在半径 $R_0/2$ 内为一。遗漏的外环中 $A$ 的加权积分由有限能量一致控制。取凸函数 $f_m(T)$，它在 $|T-c|\le m$ 为 $|T-c|^2/2$，在外面沿半径线性延长。其梯度为 $T-c$ 乘 $[0,1]$ 中的因子。用弱方程 $\Delta T=G$ 可得
$$
 \Delta f_m(T)\ge {\bf1}_{|T-c|<m}|\nabla T|^2-W_c .
$$
具体可用测试函数乘 $Df_m(T)$，该乘子有界且属于局部 $H^1$，作有界光滑逼近即可对 $G$ 用支配收敛。球面折点也可由光滑凸逼近处理。照 §7 测试，$0\le f_m\le|T-c|^2/2$ 使外环常数与 $m$ 无关。令 $m$ 趋无穷，用 $A\le B^2|\nabla T|^2$ 即得 (9)。

**推论。** $B>0$ 时，若 $kB^2 W_\epsilon\le I_\epsilon/2$ 在趋零的一列截断上成立，(8)–(9) 给出正则性。特别地，若各行 $\alpha_i\cdot\sigma$ 在小球轴外的振幅小于
$$
 \delta(B)=1/(kB^2),
$$
取 $c$ 为球内某个轴外点的 $T$ 值，则 $W_c\le\delta(B) K/2$，判据成立。反向由连续性即得。$B=0$ 时直接用 (8)。这完成 §1 的等价性证明。还可用 $\int W_c/r<\infty$ 作等价判据，正则时对每个 $c$ 成立，充分性只需一个。

[临界稿](rotation-drop.md)中零电荷场出现要求某行在全域振幅超过 $\log4$。这里排除坏点只需逐点缩小邻域。全域起伏大与每点局部起伏趋零可以同时成立。超临界极小映射是否处处满足本判据仍开放。

## 9. 证明依赖与下一步

**本稿的逻辑顺序。** 先由场方程推出 (4)。从标量和度规的源都受 $K$ 支配这一事实，以及电磁势的零迹，单独推出 (7)。两者合起来得到 (8)，最后才使用原有的有限 Newton 势正则性定理。特别地，(5) 用的是每层的源质量和一维极大函数。即便在 $O$ 的 Newton 势无穷时也可这样估计。

**在强耦合问题中的位置。** 对任意给定极小映射，(8) 比单独控制 $K$ 多给出一个相对量限制。若存在坏点，所有充分细的截断上都必须有显著的标量能量。由 (9)，当 $B>0$ 时，对每个固定 $c$，还必须有
$$
 \liminf_{\epsilon\downarrow0}\frac{W_\epsilon}{I_\epsilon}
 \ \ge\ \frac{1}{kB^2}
$$
其中极限沿二进截断取，允许左端无穷。这里的密度只计入 $(c-T)\cdot G>0$ 的部分。若 $G$ 恒为零，例如各行电磁能量之差加权后逐点抵消，就已足够。只知道全域积分抵消不能推出逐点抵消。下一步可利用保持轴跳跃的局部竞争映射，尝试直接上界这一比值。

**Lean 核验界面。** 以下共 15 个定理。源码在仓库根模块中导入。

- [RotationLens](../LeanSmallProblems/BlackHoles/RotationLens.lean) 的五个定理验证 (1)、(3) 的多项式恒等式、交叉项估计、退化情形及 (2) 对应的分子余量。
- [RotationLensError](../LeanSmallProblems/BlackHoles/RotationLensError.lean) 的四个定理给出任意有限指标的 $M$ 界、系数估计、分母估计和产生 520 的最后配方。
- [RotationLensTest](../LeanSmallProblems/BlackHoles/RotationLensTest.lean) 的六个定理核验切片与远部的初等界、给定积分不等式后的吸收、源项小量推论、抽象有界性等价和坏点的相对下界。

微分方程到代数式的翻译、跨轴分布论证、Newton 核与极大函数估计、求和、凸截断、前稿正则性链及四维应用仍为纸笔推导。无完整偏微分方程形式化，尚待独立复核和人工核对，没有核定文献优先权。
