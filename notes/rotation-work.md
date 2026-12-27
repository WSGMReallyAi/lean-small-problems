# 能否从指定电荷、角动量和耦合矩阵直接求出各场权重

[后续稿](rotation-envelope.md)从旋转约化极小能量反求电功，给出全参数的有限逼近方法、正则唯一的矩阵范围和非零旋转的可计算区间。

## 1. 反例和实际可解的版本

沿用[上一稿](rotation-imbalance.md)的四维理论
$$
 16\pi\mathcal L=\mathcal R-\tfrac12|d\sigma|^2
 -\sum_i e^{-\alpha_i\cdot\sigma} F_i^2,\qquad G=AA^{\mathsf T},
$$
其中 $A$ 的行是 $\alpha_i$。场数和标量数有限，渐近平坦，无磁单极，$\sigma_\infty=0$，规范取 $A_{i,t}\sim Q_i/r$。旋转时场继承定常与轴对称性，保留感应磁场。取单个非退化视界，轴段长为 $h=2c>0$。令 $q^2=\sum_iQ_i^2>0$，$p_i=Q_i^2/q^2$，$\Phi_i$ 为相对无穷远的视界电势。只在分母非零时谈
$$
 \lambda_i=\frac{Q_i\Phi_i}{\sum_j Q_j\Phi_j}.
$$

**仅给 $Q,J,A$ 没有单值答案。** 取两个场、$J=0$、$Q=(10,18)$，固定
$$
 \alpha_1=(\sqrt3,0),\quad
 \alpha_2=(-1/\sqrt3,\sqrt{8/3}),\quad
 G=\begin{pmatrix}3&-1\\-1&3\end{pmatrix}.
$$
由[正交静态解](rotation-imbalance.md) §7，令 $H_i=1+G_{ii}$，有
$$
 \Phi_i=Q_i/(c+\sqrt{c^2+H_iQ_i^2}).
$$

| 轴段长 $h$ | 两个根号 | $Q_1\Phi_1,\ Q_2\Phi_2$ | $\lambda_1$ |
|---|---|---|---|
| 30 | 25，39 | $5/2,\ 6$ | $5/17$ |
| 96 | 52，60 | $1,\ 3$ | $1/4$ |

两者均为光滑非极端外区。这已经排除一般单值公式。即使固定 $J\ne0$，对不满足公共轮廓条件的电荷列，充分大的 $h$ 与 $2h$ 仍给出不同答案，见 §7。

**能直接求的版本。** 给出 $h,Q,A$ 并选球对称静态分支后，§§2–5 给出仅在电荷参数上运算的收敛算法，含显式截断误差。它不先计算任何黑洞场。§6 说明如何用这套函数恢复静态外区。§§8–9 说明为何旋转时一般还须辨明分支，以及现有方程仍缺什么。

## 2. 闭合成一个电荷空间方程

只保留带电行，零电荷最后添回零权重。记
$$
 a_i=\frac{Q_i^2}{2c^2},\quad T=\sum_i a_i,\quad B_i=(-1,\alpha_i),
 \quad C_{ij}=B_i\cdot B_j=1+G_{ij},\quad S=\max_i C_{ii}.
$$
这里 $C$ 是逐项加一。令 $D_i=a_i\partial_{a_i}$，$D=\sum_iD_i$。求零点解析的函数 $W$，
$$
 \boxed{DW+\tfrac12\sum_{ij} C_{ij}(D_i W)(D_j W)=\sum_i a_i,\qquad W(0)=0.}     \tag{1}
$$
下面证明
$$
 d_i=D_iW=Q_i\Phi_i/c,\qquad
 \lambda_i=d_i/DW,\qquad M=c(1+DW),\qquad
 \Sigma=-2c\sum_i d_i\alpha_i .                                       \tag{2}
$$
$M$ 是物理 ADM 质量，$\sigma=\Sigma/r+o(1/r)$。这样计算各场权重甚至不需要先知道质量。

**与场方程的对应。** 这段推导用于证明算法正确。按[静态约化](rotation-flow.md) §§2–5，取 $s=1-h/r$，$U=(x,\sigma)$，$g_{\phi\phi}=r^2e^x\sin^2\theta$，解满足
$$
 (sU_s)'=\sum_i a_i B_i e^{B_i\cdot U},\quad U(1)=0,\quad U\text{ 在 }0\text{ 正则}.
$$
正则解唯一，随非负参数局部解析。令
$$
 W(a)=\int_0^1\left(\tfrac12s|U_s|^2+\sum_i a_i e^{B_i\cdot U}\right)ds .
$$
变分时 $U$ 的导数项由方程和两端边界消失，故 $D_iW=\int_0^1a_i e^{B_i\cdot U}ds$。由 Maxwell 积分这就是 $Q_i\Phi_i/c$。在 $s=1$ 读出 $U_s(1)=\sum_i d_i B_i$ 即得质量和标量荷。把 $M^2+|\Sigma|^2/4=c^2+q^2$ 代入得到 (1)。

**文献关系。** [Wu 与 Lü](https://arxiv.org/abs/2609.38311) 的 (84)、(99)–(101) 已给固定非极端参数下的质量、标量荷主方程及逐阶递推。换物理单位后，本稿的 $1+DW$ 与 $\sum d_i\alpha_i$ 对应这两类量。下文重点是直接提取每个有标签的 $d_i$、证明任意有限 $T$ 的求和与尾界，并区分旋转分支。不能仅凭已知的总和与标量荷在线性相关行间分配权重。

## 3. 从输入到答案的有限阶递推

把 $W=\sum_{n\ge1}W_n$ 按 $a$ 的总次数分组。由齐次恒等式 $DW_n=nW_n$，
$$
 W_1(a)=\sum_i a_i,\qquad
 \boxed{W_n=-\frac1{2n}\sum_{k=1}^{n-1}\sum_{ij}
 C_{ij}(D_i W_k)(D_j W_{n-k})\qquad(n\ge2).}                              \tag{3}
$$
每一阶右边都已知。这唯一确定零点的解析芽。取
$$
 b_{i,n}=(D_i W_n)(p),\qquad g_i(t)=d_i(tp)/t,\qquad
 g_i(t)=\sum_{n\ge1}b_{i,n}t^{n-1}
$$
（最后的原级数先只在零点附近使用）。$g(0)=p$。只需求 $g(T)$ 后除以分量和。系数计算用 $D_i a^m=m_i a^m$，不需数值微分。

**低阶检查。** $W_2=-a^{\mathsf T}Ca/4$。设 $v=\sum p_i\alpha_i$，则
$$
 g_i(T)=p_i-\tfrac{T}2p_i(Cp)_i+O(T^2),\qquad
 \lambda_i=p_i\left[1-\tfrac T2(\alpha_i\cdot v-|v|^2)\right]+O(T^2).
$$
所以即使在球对称问题中也不能普遍用 $p_i$ 替换 $\lambda_i$。

**直接级数的误差。** 对齐次多项式把系数取绝对值后在 $p$ 求值，记为 $\|\,\cdot\,\|_p$。令 $m_n=\sum_i\|D_iW_n\|_p=n\|W_n\|_p$。由 $|C_{ij}|\le S$，
$$
 m_1=1,\qquad m_n\le(S/2)\sum_{k=1}^{n-1}m_km_{n-k}.
$$
由 Catalan 递推，$m_n\le (S/2)^{n-1}{\rm Cat}_{n-1}\le (2S)^{n-1}$。当 $r_0=2ST<1$，取前 $N$ 个 $b_{i,n}$ 计算 $g(T)$，所有分量合计的绝对误差不超过
$$
 E_{\rm dir}=\frac{r_0^N}{1-r_0}.
$$
沿正轴的解析唯一性保证级数收敛区内其和等于真实静态读数。$r_0\ge1$ 时不能据此宣布不收敛，下一节给出覆盖所有总电荷的变换。

## 4. 任意有限电荷的复解析控制

记 $B=\sqrt S\ge1$，$e_0=(1,0,\ldots,0)$。证明 $g$ 在下列两个复区域的并集有单值解析延拓，且 $\sum_i|g_i|<5$，
$$
 |t|<1/(3S),\qquad t\ne0,\quad |\arg t|<\pi/(2B).                     \tag{4}
$$
这里第二项是一个独立的扇形区域。以下对复化的 $U$ 用 Hermitian 范数，指数内 $B_i\cdot U$ 仍复线性。

**原点圆盘。** $(s\partial_s)'$ 取正则中心与零外值时，逆在连续函数的上确界范数下至多为 1。实际上逆像为 $-\int_s^1 u^{-1}\int_0^u f(v)\,dv\,du$。对右端 $t\sum_i p_i B_i e^{B_i\cdot U}$ 用此逆，$\|U\|_\infty\le1/B$ 上像的范数至多 $|t|Be<1/B$，压缩系数至多 $|t|Se<1$。故有解析解，$\sum|g_i|\le e$。

**以任意实点为中心。** 固定 $t_0>0$，记对应解为 $U_0$，$R_i=t_0p_i e^{B_i\cdot U_0}$。取 $t=t_0e^\delta$，把全部电荷的共同复相位与幅度移到边界。令 $Z=U-U_0-\delta e_0$，则
$$
 (s Z')'=\sum_i R_i B_i(e^{B_i\cdot Z}-1),\qquad Z(1)=-\delta e_0 .
$$
当 $\|Z\|_\infty<\pi/(2B)$ 时，由
$$
 {\rm Re}\big(\bar w(e^w-1)\big)=
 |w|^2\int_0^1 e^{u{\rm Re}w}\cos(u{\rm Im}w)\,du\ \ge0
 \quad(|{\rm Im}w|<\pi/2)
$$
知 $(s(|Z|^2)')'\ge0$，从中心积分得 $\|Z\|_\infty\le|\delta|$。两个球内解的差也满足同样比较，因为指数差沿连接二者的线段积分，其导数实部为正。

**解析延拓。** 线性化的势矩阵为 $\sum_i R_i e^{B_i\cdot Z}B_i\otimes B_i$，Hermitian 实部非负。乘共轭变分积分给零核。上文的积分逆将有界集送入等度连续集，故线性化是恒等加紧算子且可逆。沿任意 $|\delta|<\pi/(2B)$ 的线段，隐函数定理给开性，先验界使解留在球内，方程给出一致有界导数。紧性与积分恒等式给闭性。唯一性给单值。对数平面上各实中心圆盘在重叠实段一致，拼成整条带，再与零点圆盘拼合。

**一致界。** 实解处 $V=\sum p_i e^{B_i\cdot U_0}$ 满足 $(sV')'=s\nabla^2V[U_0',U_0']+t_0|\nabla V|^2\ge0$，故 $V\le V(1)=1$。取 $t_0=|t|$、$\delta=i\arg t$，即得 $\sum|g_i(t)|\le e^{\pi/2}<5$。

## 5. 全荷求和、停止判据与计算示例

令 $L=\lceil2B\rceil$，$\tau=1/(8S)$。使用
$$
 F(z)=\tau[(1-z)^{-1/L}-1],\qquad
 \rho=1-(1+T/\tau)^{-L}\in(0,1).
$$
则 $F(0)=0,\ F(\rho)=T$。整个单位圆盘的像落入 (4)。事实上 $u=(1-z)^{-1/L}$ 取主支时 $|\arg u|<\pi/(2L)$。若 $|u|\le2$，则 $|u-1|\le\sqrt5$，所以 $|F|<1/(3S)$。若 $|u|>2$，在固定模上从实轴转到该点，$\arg(u-1)$ 对转角的导数为 $\operatorname{Re}(u/(u-1))<2$，故 $|\arg F|<\pi/L\le\pi/(2B)$。

将下式截断至 $z^{N-1}$，再代入 $z=\rho$，得到向量 $\widehat g$，
$$
 \sum_{n=1}^N b_{i,n} F(z)^{n-1}.
$$
它正好取到 $g_i(F(z))$ 的前 $N$ 个 Taylor 系数。由 (4)，在任意半径 $r<1$ 上对向量作 Cauchy 积分再取 $\ell^1$ 范数，第 $k$ 项系数范数至多 $5r^{-k}$，令 $r\uparrow1$。得到
$$
 \|\widehat g-g(T)\|_1\le E_{\rm sec}=5\rho^N/(1-\rho).
$$
如 §3 直接展开也适用，取误差界较小的方案。由 (1) 与 $d_i\ge0$，$\sum_i g_i\le1$ 且 $\sum_i g_i\ge L_0=1/(1+ST/2)$。当所用误差界 $E<L_0$，把负的近似分量截为零再归一化，三角不等式给出
$$
 \boxed{\|\widehat\lambda-\lambda\|_1\le2E/L_0.}                         \tag{5}
$$
因为 $\rho<1$，任意给定精度都存在足够的有限阶数。界不随场数额外乘一个因子。可用 $1/(1-\rho)=(1+8ST)^L$ 估算代价，强场时即使证明了收敛，所需阶数也可能很高。

**单个算例。** [计算程序](../scripts/rotation_work.py) 仅用 Python 标准库和有理数。对上轮矩阵取 $Q=(1,2)$、$h=40$，用

~~~sh
echo '{"h":40,"charges":[1,2],"gram":[[5,1],[1,5]],"order":10}' |
  python scripts/rotation_work.py
~~~

此时 $2ST=3/40$。十阶结果约为 $(0.201168804163,\ 0.798831195837)$，程序输出的精确分数与真值的总绝对误差小于 $1.25\cdot10^{-11}$。可把 gram 项替换为 A 的各行。超出 Python 十进制位数上限时，程序用带 0x 前缀的十六进制输出分子和分母。非有理输入的误差需另行控制。该程序只做静态分支，阶数不足会报告。没有把解析延拓的一般性当作高效复杂度结论。

## 6. 从参数函数恢复静态外区

**何时只要裸电荷比例就够。** 对所有活动行，
$$
 \boxed{\lambda=p\quad\Longleftrightarrow\quad
  \alpha_i\cdot v=|v|^2\quad(p_i>0),\qquad v=\sum p_i\alpha_i.}           \tag{6}
$$
这对每个固定 $h,q$ 都成立。充分性由[上一稿 §4](rotation-imbalance.md)的公共轮廓解。为证必要性，只考虑活动支撑。$W(Tp)$ 是能量泛函对所有零外值函数的下确界，泛函对 $p$ 仿射，故值函数凹。若 $\lambda=p$，由 (2) 得所有 $\partial_{a_i}W$ 相等，$p$ 在此单纯形上是最大点。

令 $v_*$ 为原点到活动行凸包的最近点，取表示它的比例 $p_*$。每行满足 $\alpha_i\cdot v_*\ge|v_*|^2$，$p_*$ 正支撑上取等。对应解为 $\sigma_*=-v_* x_*$，$x_*>0$ 于 $s<1$。用它试探任意比例时，指数因子
$$
 e^{-(1+\alpha_i\cdot v_*)x_*}\le e^{-(1+|v_*|^2)x_*}
$$
使试探能量至多为 $W(Tp_*)$。于是两个最大值相等，全部正权行均须取等，且同一试探场也极小化 $p$ 下的泛函。把它代回标量方程即得 $v=v_*$。这也说明不满足 (6) 时，没有任何有限的正 $h$ 会意外给出 $\lambda=p$。

**能否用所得函数生成场。** 给定参数函数 $d(a)$，沿 $0<s\le1$ 解一阶初值问题
$$
 \frac{d\log a_i(s)}{d\log s}=1+\sum_j C_{ij}d_j(a(s)),\qquad a_i(1)=a_i,
 \qquad \frac{dU(s)}{d\log s}=\sum_i B_i d_i(a(s)),\quad U(1)=0 .
$$
理由是原解在任意子圆盘的重标 $U(sz)-U(s)$ 恰对应参数 $a_i(s)=s a_i e^{B_i\cdot U(s)}$。在 $z=1$ 求导，用 (2) 及 §2 的端点通量即可。原解提供全程存在性，局部唯一性来自参数函数的解析性。$s\to0$ 时 $a_i(s)\to0$。给出整个 $\lambda(a)$ 也足够，因为 (1) 唯一决定 $d=\sum d_i>0$，再由 $d_i=d\lambda_i$ 恢复。一旦求得 $U$，按[静态稿 §2](rotation-flow.md)即可写出度规和电磁场。

单次读数 $\lambda(a_0)$ 只给该点的热力学量，沿程需要函数。计算单次读数时无需解这里的初值问题。

## 7. 任何固定有限角动量下都可能缺少尺度

**目标。** 给定任意 $J$，可以严格非零。固定任意非零荷列 $Q$ 和有限矩阵。若不满足 (6) 右端，则对所有充分大的 $h$，在与真空 Kerr 相接的局部分支上，$h$ 与 $2h$ 给出不同的 $\lambda$。若满足 (6)，则在此局部分支上 $\lambda=p$。

**证明。** 用 $h$ 缩放长度，输入变为 $(Q/h,J/h^2)$，比例不变。[静止中性点的联合解析逆](rotation-coupling.md)及[重建积分](rotation-spacetime.md)使归一化电势 $f_i=h\Phi_i/Q_i$ 在该点附近解析。各场独立反号只改变对应电势符号，所以可解析地除去电荷，$f_i$ 对各电荷平方解析。反转角动量相当于反转方位坐标，视界生成元与势一起变换，故 $f_i$ 对 $J/h^2$ 为偶函数。零点取值 1。令 $u=1/h^2$，则自旋首次可能影响 $u^2$ 项。由 §3 静态展开及 $T=2q^2u$，
$$
 f_i=1-q^2(Cp)_i u+O(u^2),\qquad
 \lambda_i=p_i\left[1-q^2\big((Gp)_i-p^{\mathsf T}Gp\big)u\right]+O(u^2).
$$
只要一项一次系数非零，比较 $u$ 与 $u/4$ 即证。此结论对固定的每份输入取足够大 $h$，没有沿途改变物理电荷或角动量。尤其上轮的两场 $5,1$ 矩阵在两份非零电荷幅度不等时满足此条件。

若 (6) 右端成立，$v\ne0$ 时取单场耦合 $|v|$ 的局部解析解，将标量沿 $v/|v|$ 及电磁场按 $Q_i/q$ 嵌入；$v=0$ 时用 Kerr–Newman。各场电势与电荷同比，局部唯一性给所选分支的结论。单一活动行在分母非零时权重恒为 1，所以 §1 的两场例子在活动场数上最小。若只追求一个标量，可用两行 $+1,-1$，同样有 $1+G_{12}=0$，任取两个不等非零荷幅即可。

**边界。** 这里的必要性也可表述为，在固定 $Q,J,A$ 的全部充分大尺度上，$\lambda$ 恒定当且仅当满足公共轮廓条件。没有由此声称任意有限尺度上存在唯一分支。

## 8. 保留任意有限自旋的直接近似

对活动行写 $f_i=\Phi_i/Q_i$（此节不乘 $h$），$\widehat A_i=A_i/Q_i$，$\widehat F_i=F_i/Q_i$，$k_i=e^{-\alpha_i\cdot\sigma}$。有精确的 Maxwell 互易式
$$
 f_i-f_j=\frac1{8\pi}\int(k_i-k_j)\widehat F_i:\widehat F_j\,d\mu .       \tag{7}
$$
积分按单位 Killing 时间，冒号表示完整的二指标收缩。取流
$\widehat A_{i,\nu}k_j\widehat F_j^{\mu\nu}-\widehat A_{j,\nu}k_i\widehat F_i^{\mu\nu}$。
其散度为 $(k_j-k_i)\widehat F_i:\widehat F_j/2$。无穷远通量为零，两时间片抵消。由视界电势常值及各归一化通量为一，内边界贡献 $-4\pi(f_i-f_j)$，符号同[反馈稿的通量计算](rotation-feedback.md)。这里限于该稿的正则电势和通量前提。

固定任意 $h>0,J$，取[小荷 Kerr 分支](rotation-kerr-branch.md)，$M_K^2=(c^2+\sqrt{c^4+4J^2})/2$，$a=J/M_K$，$P=M_K+c$，$R$ 为 Kerr 径向坐标。固定 $p$，令 $q\to0$。有
$$
\begin{aligned}
 \widehat F_i&=F+O(q^2),& f_i&=1/(2M_K)+O(q^2),\\
 \sigma&=q^2v\Psi+O(q^4),& \Psi&=-R/[M_K(R^2+a^2y^2)] .
\end{aligned}
$$
$F$ 是 Kerr 上的单位电场，包含旋转磁势。对 $\Box\Psi=-F^2$ 分部积分，得 $\int\Psi F^2d\mu=2\pi E_K$。因此
$$
 f_i-f_j=-q^2 E_K(\alpha_i-\alpha_j)\cdot v/4+O(q^4).
$$
积分展开由加权解析分支、势重建及无穷远 $O(R^{-2})$ 场强控制。令 $u=a^2y^2$，从单位场不变量直接积分，
$$
\begin{aligned}
 E_K&=\frac{2}{M_K}\int_{-1}^1\int_P^\infty
 \frac{R(R^4-6R^2u+u^2)}{(R^2+u)^4}\,dR\,dy\\
 &=\frac1{M_K}\int_{-1}^1\partial_y\frac{y(P^2+u/3)}{(P^2+u)^2}\,dy
 =\frac{2M_K+c}{3M_K^3(M_K+c)} .
\end{aligned}
$$
用 $\lambda_i=p_i f_i/\sum_j p_j f_j$，得到直接从输入计算的首个非平凡项
$$
 \boxed{\lambda_i=p_i\left[1-q^2\frac{2M_K+c}{6M_K^2(M_K+c)}
 (\alpha_i\cdot v-|v|^2)\right]+O(q^4).}                                \tag{8}
$$
$J=0$ 时系数回到 $1/h^2$。这里没有给出旋转余项的有效上界，不能把 (8) 用作任意大电荷的精确算法。

## 9. 固定同一尺度甚至同一度规，带标签的权重也可能不同

这是依赖[首临界模证明稿](rotation-parity.md) §§1、6、7 的**条件结论**，其外部区间证书和 PDE 输入本轮未重验。§1 的静态反例和 §§2–6 的反求不依赖此节。

取一标量、两场耦合 $+s,-s$，$Q_1=Q_2=q/\sqrt2$，$q=1/2$，$J=4/5$，$h=\sqrt{11}/5$。在质量一的 Kerr–Newman 上，前稿给出首临界强度 $s_*\in(6.265370,6.265383)$、一维核及其标量分量 $u$ 的配对
$$
 \int_{P}^{\infty}\int_{-1}^1 u\,T_*\,dy\,dR\ne0,\quad
 T_*=\frac{R^4-6a^2R^2 y^2+a^4 y^4}{(R^2+a^2 y^2)^3},
 \qquad a=4/5,\quad P=1+h/2 .
$$
这就是前稿 $\ell(u)/P$。保持 $h,J,Q$ 固定，按[强耦合稿 §§7–8](rotation-strength.md) 解析约化为核振幅 $b$ 和耦合 $s$ 的标量条件 $F_b(s,b)=0$。因平衡支恒在，$F_b(s,0)=0$。除以 $b$ 后解析去奇，原点的 $s$ 导数由消元二次型给出，与 $-2\|u\|_E^2/s_*$ 成正比且非零。隐函数定理给出 $s=s(b)$，$\sigma=bu+O(b^2)$。这里无需三次项的符号。四维解释另用[重建稿](rotation-spacetime.md) §§5–8 的输入。

沿此曲线，(7) 在 $b=0$ 处只有权重差的导数贡献。$k_1-k_2$ 的导数为 $-2s_*u$，单位场的平方为 $-2T_* /(R^2+a^2y^2)$，体积因子正好消去分母。于是
$$
 \left.\frac d{db}(f_1-f_2)\right|_0=s_*\int u\,T_*\,dy\,dR\ne0 .
$$
背景 $f_1=f_2=P/(P^2+a^2)>0$，故充分小的非零 $b$ 使 $\lambda_1\ne1/2$。先选定一个这样的 $b$，固定相应的 $s(b)$。交换两场且反号标量保持作用量和全部指定数据，产生同一度规、质量、面积、$h,J,Q,A$ 而权重交换的两解。两者由离散对称联系，不能据此宣称几何不同。若把交换也视为等价，在同一 $h,J,Q,A$ 处仍有常标量 Kerr–Newman 支，其两权重均为 $1/2$，标量单极为零。由 $\Sigma=-s q^2(f_1-f_2)$，新分支的标量单极非零。这里没有断言常标量支与新支质量相同，也没有指定某个近似小数强度为多解点。

## 10. 旋转仍缺的一条方程与核验边界

**旋转的生成函数。** 在满足第一定律及 Smarr 关系的光滑分支上，令 $m=M/c$，$j=J/c^2$，$\mathcal A_H$ 为视界面积。在固定 $c$ 下写
$$
 W_{\rm rot}=2m-2-\log[\mathcal A_H/(16\pi c^2)] .
$$
因为 $c=\kappa_H\mathcal A_H/(4\pi)$，第一定律化为 $dM=(c/2)d\log\mathcal A_H+\Omega_H dJ+\sum_i\Phi_i\,dQ_i$。固定电荷符号，求导并用 $M=c+2\Omega_HJ+\sum Q_i\Phi_i$ 得
$$
 D_iW_{\rm rot}=Q_i\Phi_i/c,\qquad
 \partial_j W_{\rm rot}=2c\Omega_H,\qquad
 (D+j\partial_j)W_{\rm rot}=m-1 .
$$
在能沿射线接到 Schwarzschild 的同一光滑支，$W_{\rm rot}(0,0)=0$，故
$$
 W_{\rm rot}(a,j)=\int_0^1 [m(sa,sj)-1]\,ds/s .
$$
这说明若有质量随参数变化的独立公式，就可反求各权重。单个质量数值不够。静态时由 (2) 知 $W_{\rm rot}=W$。旋转时没有得到闭合的 (1) 对应式，甚至真空 Kerr 在 $J\ne0$ 时已有 $M_K>c$，直接沿用静态二次约束会出错。

**核验层次。**

- [WorkCounter](../LeanSmallProblems/BlackHoles/RotationWorkCounter.lean) 在正交静态公式下核验严格单调、尺度无关的充要条件和有理数反例。
- [WorkScale](../LeanSmallProblems/BlackHoles/RotationWorkScale.lean) 从带公共偏移的电势导数推出任意有限场数的权重导数及比较 $h,2h$。
- [WorkSplit](../LeanSmallProblems/BlackHoles/RotationWorkSplit.lean) 从临界配对得到的电势差导数推出两个权重不同且为正。
- [WorkTail](../LeanSmallProblems/BlackHoles/RotationWorkTail.lean) 和 [WorkError](../LeanSmallProblems/BlackHoles/RotationWorkError.lean) 从向量级数的几何界证明总尾界、截负后的分母正性和归一化误差。

Lean MCP、黑洞入口构建和独立公理检查通过。MCP 在返回完整结果后的退出清理报告事件循环已关闭。没有把 Maxwell 互易流、分支与重建、参数方程和复扇域解析性全部形式化。Python 程序也未作形式验证。§§2–6 提供球对称静态的直接解法，§7 排除一般单值反求，§9 提醒必须区分解分支。原问题中给定分支和尺度后的任意有限旋转、任意独立荷的直接反求仍开放。
