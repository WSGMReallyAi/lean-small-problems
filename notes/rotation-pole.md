# 有限旋转与独立电荷下的标量响应闭式解

**后续研究。** [质量比较与二阶响应](rotation-feedback.md) 从一阶标量的能量提取质量和视界电势的二阶变化，并给出任意场数的统一分解。

## 1. 这次解出了哪一个方程？

四维、渐近平坦，无标量势、轴子和磁单极。考虑
$$
 R_g-\tfrac12|\partial\sigma|^2-\sum_i e^{-\lambda\alpha_i\cdot\sigma}F_i^2,\qquad
 e=\sum_iQ_i^2,\quad B=\sum_iQ_i^2\alpha_i .
$$
各 $Q_i$ 独立且可带符号。$\alpha$ 是任意有限实矩阵，$\lambda$ 同时缩放所有行。允许任意个实标量，取 $\sigma_\infty=0$。

**结果。** 从 $\lambda=0$ 的 Kerr–Newman 解出发，可显式写出整个外区的
$$
 \boxed{\left.\partial_\lambda\sigma(r,\theta)\right|_0
        =B\,\Psi(r-M,\cos\theta).}
$$
$\Psi$ 只用四则运算、平方根、对数及取实部，见 §2。对电荷、自旋均不截断。这比只保留电荷二次项多出一个不可省略的对数项。无须先证明完整非线性解族存在，就能独立验证本线性边值问题的存在与唯一性。

**范围。** 本文用四维通常的质量 $M$，$g_{tt}=-1+2M/r+\cdots$，是[静态延拓稿](rotation-flow.md)中四维质量参数的一半。令 $J=Ma$，取
$$
 M>0,\qquad d=\sqrt{M^2-a^2-e}>0,\qquad
 x=r-M\ge d,\quad y=\cos\theta,\quad P=M+d .
$$
这包括所有非极端背景。给定任意有限的 $Q,J$ 和 $d>0$，令 $c=d^2+e$，取 $M^2=(c+\sqrt{c^2+4J^2})/2$ 即可。指定 $M$ 时仍有视界约束。

**如何理解“任意耦合”。** 这里任意的是求导方向。若采用[解析分支稿](rotation-bridge.md) §§1–3 的前提，固定轴段长度 $2d$、$J,Q$，由 $\lambda\mapsto-\lambda,\ \sigma\mapsto-\sigma$ 以及局部唯一性，
$$
 \sigma=\lambda B\Psi+O(\lambda^3),\quad
 g=g_{\rm KN}+O(\lambda^2),\quad F_i=F_{i,\rm KN}+O(\lambda^2).
$$
$B=0$ 时已有全耦合的常标量嵌入。一般 $B\ne0$ 时还缺电磁与度规的反馈，不能直接取 $\lambda=1$ 宣称解出了全部时空。§7 解释这一步对寻找通式的约束。

## 2. 可直接使用的初等函数公式

记 $i=\sqrt{-1}$，$z=x+M+iay$，令
$$
\begin{aligned}
 K&=M^2-d^2+a^2=2a^2+e,\qquad W=P^2+a^2,\\
 H&=2(x+d)P+K+2iady,\\
 D&=(K-2iaxy)^2-4a^2(1-y^2)(x^2-d^2),\qquad w=\sqrt D,\\
 H_1&=1+(x+d)/M,\qquad D_1=2K-4iaxy .
\end{aligned}
$$
若 $D\ne0$，取两个**分别计算的主值对数**，定义
$$
 \mathcal I=\frac2w\big(\log(H+w)-\log(H-w)\big),
 \qquad
 \mathcal J=\frac{D_1}{2D}\left(\frac{4H}{H^2-D}-\mathcal I\right)
              -\frac{4H_1}{H^2-D}.
$$
答案为
$$
 \boxed{\displaystyle\Psi(x,y)=\operatorname{Re}
       \left[-\frac{1}{M z}+e\,\mathcal J\right].}
$$
换 $w$ 的符号不改变结果。$D=0$ 处直接取
$$
 \mathcal I=4/H,\qquad
 \mathcal J=-4H_1/H^2+4D_1/(3H^3).
$$

**无支切歧义。** 由 $D=(K-i v)^2-u$，其中 $v=2axy$，$u=4a^2(1-y^2)(x^2-d^2)\ge0$，有 $|D|\le K^2+v^2+u$。所以 $(\operatorname{Re}w)^2=(|D|+\operatorname{Re}D)/2\le K^2$。从而 $\operatorname{Re}(H\pm w)\ge2(x+d)P>0$，并且
$$
 H^2-D=4(x+d)Wz\ne0 .
$$
重根附近由 $\mathcal I=4/H+4D/(3H^3)+O(D^2)$ 得所列极限。计算接近重根的值时可用收敛级数 $4\sum_{n\ge0}D^n/((2n+1)H^{2n+1})$，条件为 $|D|<|H|^2$。

**辅助求导的约定。** 在 §3 构造中固定 $x,y,d,a$，暂把 $M=\sqrt{d^2+K-a^2}$ 看作 $K$ 的函数。于是 $H_1,D_1$ 正是两者对 $K$ 的导数，$\mathcal J=\partial_K\mathcal I$。这只是生成源项的办法，不表示在物理上改变电荷。

## 3. 把二维方程化为一个端点值

采用[多电荷稿 §4](rotation-coupling.md)的 Kerr–Newman 势
$$
 A_i=\frac{Q_i r}{r^2+a^2y^2}\big(dt-a(1-y^2)d\varphi\big).
$$
从 $\Box_g\sigma=-\lambda\sum_i\alpha_i e^{-\lambda\alpha_i\cdot\sigma}F_i^2$ 求导。背景标量恒为零，算子变分作用在零上，右边已有 $\lambda$ 因子。乘 $r^2+a^2y^2$，用背景 Maxwell 不变量得到单位响应方程
$$
\begin{aligned}
 L_d&=\partial_x((x^2-d^2)\partial_x)+\partial_y((1-y^2)\partial_y),\\
 L_d\Psi&=2\operatorname{Re}\frac{\bar z}{z^3}
 =\frac{2(r^4-6a^2r^2y^2+a^4y^4)}{(r^2+a^2y^2)^3}.
\end{aligned}
$$

**关键恒等式。** 对常数 $l,c$ 直接求导，
$$
 L_d\frac1{x+l+cy}=\frac{2[-l(x-cy)-d^2+c^2]}{(x+l+cy)^3}.
$$
令 $0\le t\le1$，取 $l=\sqrt{d^2+Kt-a^2t^2}$，$c=iat$，$Z=x+l+iaty$。由 $2tll'=l^2-d^2-a^2t^2$，恰有
$$
 \frac1l L_d\frac1Z=\frac{d}{dt}\left(\frac{-2t}{Z^2}\right).
$$
故若取 $\mathcal I=\int_0^1dt/(lZ)$，就有 $L_d\mathcal I=-2/z^2$。两端 $l(0)=d,\ l(1)=M$。对 $K$ 求导时 $L_d$ 不变，得到
$$
 L_d\partial_K\mathcal I=2/(M z^3),\qquad
 L_d[-1/(Mz)]=2\bar z/z^3-2e/(M z^3).
$$
二者按 §2 的系数组合，恰好抵消多余项。因 $l\ge d>0$，$\operatorname{Re} Z\ge 2d$，所有上述有限次微分在每个外区紧集及小参数邻域内都能移入积分。这里先求得完整电荷修正，再取实部。

## 4. 积分消去、边界正则性与唯一性

**消去根式。** 做单调换元 $s=t/(l+d)$。反解给出
$$
 t=\frac{s(2d+Ks)}{1+a^2s^2},\qquad
 l=\frac{d+Ks-da^2s^2}{1+a^2s^2},\qquad
 \frac{dt}l=\frac{2\,ds}{1+a^2s^2}.
$$
因此
$$
 \mathcal I=2\int_0^{1/P}\frac{ds}{A+Us+Vs^2},
 \quad A=x+d,\quad U=K+2iady,\quad V=a^2(x-d)+iaKy .
$$
判别式 $U^2-4AV=D$。当 $w\ne0$ 时，原函数为
$$
 \frac2w\big[\log(2A+(U+w)s)-\log(2A+(U-w)s)\big].
$$
两个对数的自变量实部都至少为 $2A$。原函数在零点取零，在上端代入并消去共同正因子 $1/P$，得到 §2。$w=0$ 时原函数为 $4s/(2A+Us)$。

**边界。** 积分表示在 $x=d$ 及两轴 $y=\pm1$ 的邻域实解析。它在入射的正则视界坐标中仍只依赖 $r,\cos\theta$，轴上也光滑。下文的内侧解析延续只涉及线性标量公式。无穷远 $\Psi=O(1/x)$，$\partial_x\Psi=O(1/x^2)$。对同样正则和衰减的两个解取差 $v$，用 $v$ 乘齐次方程积分。轴与视界的法向系数为零，远端边界项趋零，故
$$
 \int_d^\infty\!\!\int_{-1}^1
 \big((x^2-d^2)v_x^2+(1-y^2)v_y^2\big)\,dy\,dx=0 .
$$
所以 $v$ 恒定，衰减给出 $v=0$。这只排除了标量齐次方程的零模。

**符号。** 对 $K$ 直接求导，
$$
 \mathcal J=-\frac12\int_0^1 t\left(\frac1{l^3 Z}+\frac1{l^2 Z^2}\right)dt .
$$
由于 $l^2-a^2 t^2=d^2+2a^2t(1-t)+et>0$，有 $\operatorname{Re} Z>|\operatorname{Im} Z|$。两个倒数的实部均正。因此 $e>0$ 时 $\Psi<-r/[M(r^2+a^2y^2)]<0$，即使源项随纬度变号，解也保持同号。

## 5. 远场、视界与极限

**远场。** 在 §4 的积分里取 $x\to\infty$。利用
$$
 \frac d{dt}\frac{Kt+2d^2}{l}
 =\frac{(K^2+4d^2 a^2)t}{2l^3}
$$
得到当 $e>0$ 时
$$
 \lim_{x\to\infty}x\Psi=-\frac1M-
 e\frac{(K+2d^2)/M-2d}{K^2+4d^2a^2}
 =-\frac{2P}{W}.
$$
这与 §6 的非线性通量恒等式一致。$e=0$ 时 $B=0$，物理响应消失。

**静态。** 当 $a=0,\ e>0$，令 $k=M-d$，则 $Pk=e$。答案简化为
$$
 \Psi=\frac2e\log(1-k/r).
$$
直接对 $r$ 求导，得 $\partial_r[(r-P)(r-k)\Psi_r]=2/r^2$，再用唯一性。另一方面，固定非极端 Kerr 参数且电荷趋零时，$B=O(e)$，故 $B\Psi$ 的最低项还原[电荷二阶解](rotation-kerr-branch.md) $-Br/[M(r^2+a^2y^2)]$。

**视界。** 令 $x=d$，可取 $w_H=K-2iady$。在 $e>0$ 时
$$
 \mathcal I_H=\frac2{w_H}\log\frac{W}{2d(P+iay)},\qquad
 \mathcal J_H=-\frac{\mathcal I_H}{w_H}
 +\frac2{w_H}\left(\frac P{MW}-\frac1{2M(P+iay)}\right).
$$
这是因为 $H+w_H=2W,\ H-w_H=4d(P+iay)$。保持 $a,Q$ 固定，$d\downarrow0$ 时 $M\to M_*=\sqrt{a^2+e}$，均匀于各纬度有
$$
 \Psi(d,y)=-\frac{2e}{(2a^2+e)^2}\log(M_*/d)+O(1).
$$
若 $B\ne0$，一阶视界响应无界。由此不能推断固定非零耦合下的精确标量一定发散。取极端极限与先在零耦合处求导未必交换。

## 6. 两条可以复用的结果

**一、任意耦合下的精确远场约束。** 假设已有正则的定常轴对称纯电荷解，势继承对称性，取无穷远电势为零，令 $\chi=\partial_t+\Omega_H\partial_\varphi$，$\Phi_i=A_i(\chi)|_H$。采用 $A_{i,t}\sim Q_i/r$ 的正号约定。设 $\sigma=\Sigma/r+o(1/r)$ 且一阶导数有对应衰减。由 Maxwell 方程，$D_i^{\mu\nu}=e^{-\lambda\alpha_i\cdot\sigma}F_i^{\mu\nu}$ 满足
$$
 \nabla_\mu\left(\nabla^\mu\sigma+
      2\lambda\sum_i \alpha_iD_i^{\mu\nu}A_{i,\nu}\right)=0.
$$
在外区用两个时间切片及内外管面作通量平衡。在正则未来视界图中，法向量正比于 $\chi$，标量通量为零。视界电势恒定意味着 $i_\chi F_i$ 在视界切空间消失，所以电磁流的视界通量是电通量乘 $\Phi_i$。也可用在未来视界正则的定常规范计算。外面势项消失，向外标量通量为 $-4\pi\Sigma$。因此
$$
 \boxed{\Sigma=-2\lambda\sum_i\alpha_i Q_i\Phi_i .}
$$
代入 Kerr–Newman 的 $\Phi_i=Q_iP/W$ 就得到 §5。该恒等式适用于任意 $\lambda$，但其中的 $\Phi_i$ 仍需由真实解确定。

**二、一族可显式求逆的源项。** 固定 $d$，把 §3 的 $M,ia$ 暂记为独立复变量 $m,b$。取 $K=m^2-d^2-b^2$，$l^2=d^2+Kt+b^2t^2$，在物理点附近选取连续根。$L_d$ 不依赖 $m,b$，且 $L_d\mathcal I=-2/(x+m+by)^2$。对整数 $n\ge2,\ 0\le j\le n-2$，
$$
 L_d\left[\frac{(-1)^{n-1}}{2(n-1)!}
    \partial_m^{n-2-j}\partial_b^j\mathcal I\right]
 =\frac{y^j}{(x+m+by)^n}.
$$
任意固定阶只需有限次初等函数求导。以 $x=(x+m+by)-m-by$ 展开，还能处理分子总次数不超过 $n-2$ 的任意多项式。这是同一线性算子的一族源项，未证明非线性迭代的所有混合源都属于此类。

## 7. 对通用闭式猜想的一个限制

在赤道 $y=0$，取 $a\ne0$ 且 $B\ne0$，故 $e>0$。考察 $x$ 的复解析延续。由 §4 的积分，实轴 $x>-d$ 上公式无奇点，因为 $l\ge d$。靠近 $x=-d$ 时 $D=K^2-4a^2(x^2-d^2)$，取 $w(-d)=K>0$。$H+w$ 不为零，而 $H^2-D=4(x+d)W(x+M)$ 只有简单零点。因此在此处的一个割开邻域，
$$
 \Psi(x,0)=f(x)+\frac{2eK}{D^{3/2}}\log(x+d),
$$
$f$ 在 $-d$ 解析。这里 $\partial_K$ 固定 $d$，故对数自变量不随 $K$ 移动。等式先在实轴上由 §2 得到，再作解析延续。对数系数在 $-d$ 的导数为
$$
 -24ea^2d/K^4\ne0.
$$
反复绕行 $-d$ 给出无限个分支，故 $\Psi$ 和 $\partial_x\Psi$ **都不是 $x$ 的代数函数**。这一论证不需要真实黑洞延伸到内视界。

**从一阶推到非线性族的条件结论。** 假定在含零的连通开区间内，沿固定耦合方向有实解析的解族，且固定背景径向坐标 $x$，例如固定轴段的约化坐标。取一个 $B_j\ne0$ 的分量，让 $g(\lambda,x)=\partial_x\sigma_j(\lambda,x,0)$。在某个固定外区开区间上，$u=g/\lambda$ 可解析补到零，$u(0,x)=B_j\partial_x\Psi(x,0)$。

对每个 $n$，有限族 $x^i u(0,x)^j$，$0\le i,j\le n$，线性无关，否则就有代数关系。因此可选同样多个半径使取值矩阵可逆。理由是所有点的行向量张成全空间，否则有非零公共零向量。固定这些半径，行列式随 $\lambda$ 解析，在零点非零。若 $g(\lambda,\cdot)$ 在非零参数处满足双次数至多 $(n,n)$ 的非平凡代数关系，按 $\lambda$ 重标系数后该行列式必须为零。紧子区间中这样的参数有限，取次数及紧区间的可数并，得到至多可数个例外。

所以沿此解析分支，除至多可数个耦合值外，该分量无法写成代数函数加若干**系数不依赖半径**的代数函数对数，因为这些表达式的径向导数都是代数函数。结论与坐标及分支有关，允许变系数对数、其他超越函数或不同构造。它没有排除一般闭式解。

## 8. 验证与文献对照

**Lean 4。** 三个新模块共 22 项定理，使用 Lean MCP 做诊断与主定理抽核，全仓构建通过。逐项公理检查只用标准三公理。

- [RotationPole](../LeanSmallProblems/BlackHoles/RotationPole.lean) 的 8 项定理验证复变量求导、二维算子、沿路径的全导数、积分端点、参数求导和源项匹配。积分定理显式接收路径导数、分母非零和可积性。
- [RotationLogKernel](../LeanSmallProblems/BlackHoles/RotationLogKernel.lean) 的 10 项定理验证复对数原函数及重根、参数求导、实区间分母分离、换元代数、判别式、视界与远场化简、源项升阶及对数系数的径向导数。
- [RotationAlgebraicSlice](../LeanSmallProblems/BlackHoles/RotationAlgebraicSlice.lean) 的 4 项定理验证代数关系使取值矩阵奇异、重标、固定次数的有限例外和可数并。输入包括归一化响应的解析性及各阶存在可逆取值矩阵。

**独立计算路径。** [SymPy 脚本](../scripts/rotation_pole.py) 将 §2 的 $\mathcal I$ 作为满足 $\mathcal I_H=-4/(H^2-D)$ 和 $\mathcal I_D=(4H/(H^2-D)-\mathcal I)/(2D)$ 的符号量，直接代入二维算子，核对恒等式及各端点化简。这里下标表示偏导。六项检查均为符号运算，没有扫描参数。

**可复算的例子。** 取 $M=4,\ a=3,\ Q=(1,-1,2)$，耦合方向三行为 $(1,2),(0,-1),(1,0)$。此时 $d=1,\ P=5,\ B=(5,1)$。代入 §5 得
$$
 \left.\partial_\lambda\sigma\right|_{\lambda=0,\,r=5,\,y=0}
 =-\left(\frac3{68}+\frac{\log(17/5)}{48}\right)(5,1).
$$
[计算器](../scripts/rotation_response.py)用 mpmath 实现 §2 并核对这个手算值。输入可换为不同电荷、矩阵、半径和纬度。极接近重根时使用 §2 的极限近似，数值精度不作区间保证。

**纸笔范围。** 物理方程约化、积分微分交换、复对数分支、实际正则性、通量、非线性分支存在前提、绕行论证与取值矩阵的构造尚未在 Lean 中完整连接。未作独立 AI 复核或人工审定。

**相关工作。** [Pacilio 2018](https://arxiv.org/abs/1806.10238) 讨论单场定常黑洞的标量荷与视界电势。[Wu 与 Lü](https://arxiv.org/abs/2609.38311) 在多场静态热力学中给出相关恒等式，式 (39) 的归一化不同。[Herdeiro、Radu 与 Costa Filho](https://arxiv.org/abs/2506.15798) 研究一般耦合下的单场旋转黑洞，包括数值结果。这些文献用于对照模型和极限。本文没有完成首创性检索。
