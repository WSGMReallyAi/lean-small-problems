# 附录　固定四维 Kaluza–Klein 度规时的远端电荷刚性

[主稿 §§3–8](rotation-seed.md) 把这里的电荷刚性扩展到物质场唯一性，并给出更一般的单场种子条件。

## 1. 结论和所用的远端类

采用[约化稿 §§2–3](rotation-coupling.md)的作用量
$$
 16\pi\mathcal L=\mathcal R-\tfrac12|\partial\sigma|^2-\sum_i k_i F_i^2,
 \qquad k_i=e^{-\alpha_i\cdot\sigma}.
$$
标量靶是有限维欧氏空间，$\sigma_\infty=0$。取[统一稿 §7](rotation-unified.md)的四维非极端旋转 Kaluza–Klein 电种子（下称 KK），标量为 $\varphi$，耦合 $\beta=\sqrt3$，电荷幅度 $q>0$。允许旋转为零。候选解有任意有限个标量和 Maxwell 场，继承定常轴对称，逐场无磁单极。要求**同一完整度规**，即在共同的远端坐标中度规张量相同，时间与轴向 Killing 场的渐近归一化也相同。必要性只用远端的这一等式。

在下列衰减类内，候选纯电荷列 $Q_i$ 能在这个度规上实现，当且仅当
$$
 \boxed{\quad\sum_i Q_i^2=q^2,\qquad
 Gp=3\mathbf1,\quad G_{ij}=\alpha_i\cdot\alpha_j,\quad p_i=Q_i^2/q^2.\quad} \tag{A}
$$
矩阵等式只对活跃指标 $Q_i\ne0$ 写出。这里“纯电荷”仅排除磁单极，允许感应磁场。没有假定各 $F_i$ 成比例、标量映射秩为一、解有赤道反射对称或来自极小化。结论分类可实现的电荷，不断言给定电荷后物质场唯一。

**远端假设。** 采用[重建稿 §§1、5](rotation-spacetime.md)的圆性度规和势，
$$
 \begin{aligned}
 &y=\cos\theta,\quad S=1-y^2,\quad \Delta=r(r-h),\quad L=r^2 e^x,\\
 &g_4=-\frac{\Delta}{L}d\tau^2+SL(d\phi-Wd\tau)^2+
         \frac{C^2}{L}\left(\frac{dr^2}{\Delta}+\frac{dy^2}{S}\right),\\
 &\mathcal A_i=A_i d\tau-\psi_i d\phi,\qquad
 \chi_i=Q_i y+S c_i,\quad \psi_i=S b_i.
 \end{aligned}
$$
这里 $h>0$，$C>0$。在远端用上述势表示 Maxwell 场，$\chi_i$ 为电通量势。轴上取正则迹，假设
$$
 \sigma=O_2(r^{-1}),\qquad c_i,b_i=O_1(r^{-\gamma})\quad(\gamma>1/2).
 \tag{B}
$$
$O_j$ 表示函数及至多 $j$ 阶的 $r\partial_r,\partial_y$ 导数均按所示阶在闭角区上一致有界。对 $\sigma$ 亦可用球面光滑导数代替角导数。只需内端截断后的场在辅助三空间具有下文 Poisson 计算所需的正则性。对前稿已完成远端提升的类，[边界稿 §12](rotation-edge.md)与[重建稿 §4.2](rotation-spacetime.md)给出相应估计，可用 $\gamma=3/4$。在 §§2–6 把 (B) 和上述势表示作为输入。§7 给出光滑整远端上替代 (B) 的论证。

## 2. KK 的居中坐标和角向阶数

沿用[统一稿 §7](rotation-unified.md)中 [Kunz 等的电种子](https://arxiv.org/abs/hep-th/0606005)，将原径向坐标写成 $R$，旋转长度写成 $a$，质量参数为 $m>2|a|$，快度为 $u$。设
$$
 R_\pm=\tfrac12(m\pm\sqrt{m^2-4a^2}),\quad
 h=R_+-R_-,\quad r=R-R_-,
$$
$$
 b=m\sinh^2u,
 \quad H=1+\frac{b R}{R^2+a^2y^2}.
$$
有 $R^2-mR+a^2=\Delta$。原度规的 Killing 块行列式为 $-\Delta S$，轨道部分为 $\sqrt H(R^2+a^2y^2)(dR^2/\Delta+d\theta^2)$。因此 $\rho=\sqrt{\Delta S}$，$z=(R-m/2)y=(r-h/2)y$，这正是以视界杆中点居中的坐标。令 $Z=mR/(R^2+a^2 y^2)$，直接取轴向分量得
$$
 L=\sqrt H\left(R^2+a^2+\frac{Z}{H}a^2 S\right),
 \quad x=\frac{m_1}r+O_2(r^{-2}),\qquad m_1=2R_-+b/2.
$$
由 $\varphi=-(\beta/2)\log H$ 和 $q=(m/2)|\sinh u\cosh u|$，
$$
 \varphi=\frac{s_0}r+\frac{s_1}{r^2}+O_2(r^{-3}),\qquad
 s_0=-\beta b/2\ne0,\quad s_1=\tfrac\beta2(bR_-+b^2/2).
 \tag{C}
$$
尤其 $\varphi_y=O(r^{-3})$ 且 $\varphi_r-\overline{\varphi_r}=O(r^{-4})$，其中 $\overline f=\tfrac12\int_{-1}^1 f(r,y)\,dy$。这是种子在上述坐标中的性质。候选标量可以带有 $r^{-2}$ 阶偶极。

原规范势 $\mathcal A=Z\sinh u(\cosh u\,d\tau-aS\,d\phi)/(2H)$ 给出 $\psi/S=O_1(r^{-1})$。由下节的 $A_r$ 公式，$\chi_y$ 为带符号的种子电荷加 $O(r^{-1})$，其 $r\partial_r$ 及角向导数余项同阶。两轴迹的差由电荷固定，减去电荷乘 $y$ 后在两端消失。积分并除以 $S$ 得 $c=O_1(r^{-1})$。这些估计也可由原公式在 $1/r=0$ 的光滑展开得到。因此种子本身满足 (B)。

## 3. 同度规给出的两个等式

按[约化稿 §3.1](rotation-coupling.md)，写
$$
 \begin{aligned}
 E_i&=\chi_{i,y},\qquad B_i=\psi_{i,y},\\
 \mathcal E_i&=L^{-1}k_i^{-1}(S\Delta c_{i,r}^2+E_i^2),\qquad
 \mathcal M_i=L^{-1}k_i(S\Delta b_{i,r}^2+B_i^2),\\
 \mathcal L_2 f&=\partial_r(\Delta f_r)+\partial_y(S f_y).
 \end{aligned}
$$
带下标 $0$ 的 $\mathcal E_0,\mathcal M_0$ 表示 KK 单场量。以下直接核对四维符号。取单位类时向量 $n=\sqrt{L/\Delta}(\partial_\tau+W\partial_\phi)$，空间轴向单位向量 $l=(SL)^{-1/2}\partial_\phi$。电势微分满足
$$
 A_{i,r}-W\psi_{i,r}=-\frac{\chi_{i,y}}{L k_i},\qquad
 A_{i,y}-W\psi_{i,y}=\frac{\Delta c_{i,r}}{L k_i}.
$$
故 $k_i|\iota_n F_i|^2=(L/C^2)\mathcal E_i$，$k_i|\iota_l F_i|^2=(L/C^2)\mathcal M_i$。两种收缩均只沿轨道平面，且 $F_i$ 没有纯轨道或纯 Killing 块分量。于是
$$
 k_i F_i^2=2(L/C^2)(\mathcal M_i-\mathcal E_i),\qquad
 \mathcal L_2\sigma=2\sum_i\alpha_i(\mathcal E_i-\mathcal M_i).
 \tag{D}
$$
最后一步用了 $\sqrt{|\det g_4|}=C^2/L$（在 $r,y$ 坐标）和 $\Box\sigma=-\sum_i\alpha_i k_i F_i^2$。

将 Einstein 方程写成 Ricci 张量等于物质源的形式，右端为 $\tfrac12 d\sigma\otimes d\sigma+2\sum_i k_i(F_{i,\mu c}F_{i,\nu}{}^c- g_{\mu\nu} F_i^2/4)$。其 $nn$ 分量为 $(L/C^2)\sum_i(\mathcal E_i+\mathcal M_i)$，其迹为 $(L/2C^2)(\Delta|\sigma_r|^2+S|\sigma_y|^2)$。同度规直接给出
$$
 \begin{aligned}
 \sum_i(\mathcal E_i+\mathcal M_i)&=\mathcal E_0+\mathcal M_0,\\
 \Delta|\sigma_r|^2+S|\sigma_y|^2&=\Delta\varphi_r^2+S\varphi_y^2 .
 \end{aligned}\tag{E}
$$
这一步保留了任意有限的 $W$。无须把两解的扭转势 $Y$ 设为相同，也无须对角动量作展开。

## 4. 远端单极和两个电荷矩

由 (B)、(D)，$\mathcal L_2\sigma=O(r^{-2})$。在辅助平直三空间以 $r,\theta,\phi$ 作球坐标，有
$$
 r^2\Delta_{\mathbb R^3}\sigma
   =\mathcal L_2\sigma+h\partial_r(r\sigma_r)=O(r^{-2}).
$$
在有限半径内平滑截断至零，得到一个衰减函数，平直 Laplace 源为 $O(r^{-4})$。它等于相应 Newton 解，因为差为趋零的整空间调和函数。对观察点 $|X|=r$，在 $|\xi|<r/2$ 将核 $|X-\xi|^{-1}$ 减去 $1/r$，误差至多 $C|\xi|/r^2$，积分为 $O(r^{-2}\log r)$。外区缩放 $\xi=r\zeta$ 后，两核的积分均为 $O(r^{-2})$。一阶导数的内区核误差为 $O(|\xi|/r^3)$，外区用 $|X-\xi|^{-2}$ 的局部可积性。因此存在常向量 $\Sigma$ 使
$$
 \sigma=\Sigma/r+O(r^{-2}\log r),\qquad
 \sigma_r=-\Sigma/r^2+O(r^{-3}\log r),\qquad
 \sqrt S\,\sigma_y=O(r^{-2}\log r).
$$
由 (C) 和 (E) 第二式，$|\Sigma|^2=s_0^2$。令 $e=\Sigma/s_0$，$t_i=e\cdot\alpha_i$。

注意 $E_i=Q_i+(Sc_i)_y$，余项的角平均严格为零，而其平方以及 $S\Delta c_{i,r}^2$ 均为 $O(r^{-2\gamma})=o(r^{-1})$。同样 $B_i^2+S\Delta b_{i,r}^2=o(r^{-1})$。又有
$$
 L^{-1} k_i^{-1}=r^{-2}\left(1+\frac{s_0 t_i-m_1}{r}
                             +O(r^{-2}\log r)\right).
$$
于是两个符号均给出
$$
 \overline{\mathcal E_i\pm\mathcal M_i}
 =\frac{Q_i^2}{r^2}+\frac{Q_i^2(s_0 t_i-m_1)}{r^3}+o(r^{-3}).
 \tag{F}
$$
种子式将 $t_i,Q_i^2$ 换为 $\beta,q^2$。比较 (E) 第一式的平均，因 $s_0\ne0$，得到
$$
 \sum_i Q_i^2=q^2,\qquad \sum_i Q_i^2 t_i=\beta q^2. \tag{G}
$$
若只假定 $\gamma=1/2$，这里的平方误差可能进入 $r^{-3}$ 系数，须另作控制。

## 5. 用迹等式消去横向偏差和投影方差

置
$$
 \tau_*=\sigma-e\varphi,\quad
 \mathbf N=\sum_i Q_i^2\alpha_i-\beta q^2 e,\qquad
 V=\sum_i Q_i^2(t_i-\beta)^2.
$$
由 (G)，$e\cdot\mathbf N=0$。对 (D) 作角平均，轴正则性保证 $[S\sigma_y]_{-1}^1=0$。减去种子方程乘 $e$，利用 (F) 得
$$
 \partial_r(\Delta\overline{\tau_{*,r}})
 =\frac{2\mathbf N}{r^2}+\frac{2\mathbf D}{r^3}+o(r^{-3}),\qquad
 \mathbf D=s_0\left(\sum_i Q_i^2 t_i\alpha_i-\beta^2 q^2 e\right)-m_1\mathbf N.
$$
故 $e\cdot\mathbf D=s_0 V$。两份标量的首项已匹配，$\Delta\overline{\tau_{*,r}}\to0$。从无穷远积分给出
$$
 \Delta\overline{\tau_{*,r}}
 =-2\mathbf N/r-\mathbf D/r^2+o(r^{-2}),\qquad
 \Delta e\cdot\overline{\tau_{*,r}}=-s_0 V/r^2+o(r^{-2}).
 \tag{H}
$$

展开 (E) 第二式，平均后乘 $r^4$。由 (C) 和 §4，含 $\varphi_r-\overline{\varphi_r}$ 及 $\varphi_y$ 的两个交叉项分别为 $O(r^4 r^2 r^{-4}r^{-3}\log r)$ 与 $O(r^4r^{-3}r^{-2}\log r)$，都趋于零。剩下的交叉项由 (H) 给出
$$
 2r^4\overline{\varphi_r}\,\Delta e\cdot\overline{\tau_{*,r}}
   =2s_0^2 V+o(1).
$$
两个负号相乘，所以方差项有正号。综合可得
$$
 0=r^4\overline{\Delta|\tau_{*,r}|^2+S|\tau_{*,y}|^2}+2s_0^2 V+o(1).
$$
第一项由 Cauchy 不等式至少为
$$
 \frac{r^4}{\Delta}|\Delta\overline{\tau_{*,r}}|^2
 \longrightarrow4|\mathbf N|^2 .
$$
因此 $0\ge4|\mathbf N|^2+2s_0^2 V$，必有 $\mathbf N=0$ 且 $V=0$。每个活跃行满足 $\alpha_i\cdot e=\beta$，同时 $\sum_i p_i\alpha_i=\beta e$。这就推出 (A)。

## 6. 反向实现与适用边界

若 (A) 成立，令 $v=\sum_i p_i\alpha_i$。则 $|v|^2=3$，$e=v/\beta$ 是单位向量，各活跃行在 $e$ 上的投影均为 $\beta$。选择种子电场的符号使其电荷为 $q>0$，取 $\sigma=e\varphi$、$F_i=(Q_i/q)F$。所有活跃行的权与种子相同，电磁应力系数之和为一，标量源向量为 $\beta e$ 乘共同源，故整套方程成立。保持种子的完整外区和局部视界延拓。这一方向沿用[统一稿 §§6–9](rotation-unified.md)。

若度规改为纯电 Kerr–Newman，常标量种子使 (E) 的迹给出 $d\sigma=0$，远端归一化固定 $\sigma=0$。同样比较能量和标量源的首项得到 $\sum Q_i^2=q^2$ 和 $\sum Q_i^2\alpha_i=0$，反向见[约化稿](rotation-coupling.md)的平衡代入。真空种子只允许零电荷。

本附录的必要性是远端纸笔推导。它约束保留上述度规的一切满足所列假设的拆场或对偶构造。改变度规、允许磁单极、放宽物质场继承对称的条件或只匹配有限个整体读数时，这里未得到同样的限制。

## 7. 光滑整远端上如何从同度规推出所需衰减

还可用度规固定这一条件替代 (B)。这里要求外端含全体大球和两极，物质场作为四维张量在整个远端光滑，继承两个对称，逐场无磁单极，$\sigma\to0$ 一致。仍用 §1 的势表示和两轴迹。以下只推导 §§4–5 真正用到的界，无须先给出 $c_i,b_i$ 在极点除以 $S$ 后的全部导数。

在 $r,\theta,\phi$ 对应的空间笛卡尔坐标中，显式种子满足 $g_4=\eta+O(r^{-1})$，每次求导多衰减一阶，$\eta$ 为 Minkowski 度规。由 (E) 和种子估计，
$$
 |\nabla\sigma|=O(r^{-2}),\qquad |F_i|=O(r^{-2}),
$$
此处为坐标分量的欧氏范数。第一式用迹，第二式用 $\operatorname{Ric}(n,n)$ 控制各个场的电、磁平方和。各 $k_i$ 及其倒数有界，$n$ 在远端相对于坐标系的变换一致有界。因而 $\sigma=O(r^{-1})$ 且 $\partial k_i=O(r^{-2})$。

令 $K=\partial_\tau$，$*_4$ 为四维 Hodge 星。由 Maxwell 方程与定常性，
$$
 dU_i=\iota_K F_i,\qquad dV_i=\iota_K(k_i *_4F_i)
$$
在单连通远端上定义了定常势。两梯度均为 $O(r^{-2})$。径向积分给出极限，同球振荡为 $O(r^{-1})$，故可把势的共同角向极限各自调为零。取散度时，$\nabla K=O(r^{-2})$。$\nabla^\mu F_{i,\mu\nu}=-(\partial^\mu\log k_i)F_{i,\mu\nu}$，而 $\nabla^\mu(*_4 F_i)_{\mu\nu}=0$。从而每个 $f=U_i,V_i,\sigma_j$ 均满足
$$
 f=O(r^{-1}),\qquad \partial f=O(r^{-2}),\qquad \Box_{g_4} f=O(r^{-4}).
$$
对标量用了 (D) 的四维方程。对定常函数，远处的 $\Box_{g_4}$ 是一致椭圆的空间算子，主系数为 $I+O(r^{-1})$，一阶系数为 $O(r^{-2})$。

为说明首项不需要额外的高阶渐近假设，固定 $p>3$，在缩放环带 $1/2<|X|<4$ 对 $R f(RX)$ 用内点 $W^{2,p}$ 估计。缩放后的主系数有一致光滑界，右端为 $O(R^{-1})$，故在 $R<r<2R$ 上
$$
 \left(\operatorname{Avg}_{R<r<2R} |\partial^2 f|^p\right)^{1/p}=O(R^{-3}),\qquad
 \left(\operatorname{Avg}_{R<r<2R} |\Delta_{\mathbb R^3} f|^p\right)^{1/p}=O(R^{-4}).
$$
$\operatorname{Avg}_{R<r<2R}$ 表示该环带上的体积平均。第二式由主系数与 $I$ 的差及一阶项得到。此界足以逐环使用 §4 的 Newton 估计。内区按二倍尺度求和，每个环带的源一阶绝对矩为 $O(1)$。外区半径与观察点半径相当时用 Hölder 不等式，$2p/(p-1)<3$ 保证一阶导数核可积，其余更远环带作几何求和。故
$$
 f=d_f/r+O(r^{-2}\log r),\qquad
 \partial(f-d_f/r)=O(r^{-3}\log r).
$$

在远处 $K$ 类时，收缩 $\iota_K F_i$ 与 $\iota_K(k_i *_4 F_i)$ 可逐点还原 $F_i$。还原矩阵相对平直值的误差为 $O(r^{-1})$。$V_i$ 的单极系数由磁通量确定，故为零。$U_i=-A_i$，其单极系数为 $-Q_i$，符号也可先保留未知再用下式的轴值差固定。于是 $A_i$ 的角向导数为 $O(r^{-2}\log r)$，$A_{i,r}$ 为常数乘 $r^{-2}$ 加 $O(r^{-3}\log r)$。空间两形式分量为 $O(r^{-3}\log r)$。收缩 $\partial_\phi$ 的欧氏长度 $r\sqrt S$ 得
$$
 |\psi_{i,r}|=O(\sqrt S\,r^{-2}\log r),\qquad
 |\psi_{i,y}|=O(r^{-1}\log r).
$$
用 §3 的电势微分式，$W=O(r^{-3})$，$Lk_i/r^2=1+O(r^{-1})$，可得
$$
 \chi_{i,y}=Q_i+O(r^{-1}\log r),\qquad
 \sqrt{S\Delta}\,|c_{i,r}|+\sqrt{S\Delta}\,|b_{i,r}|
   =O(r^{-1}\log r).
$$
这里用 $\overline{\chi_{i,y}}=Q_i$ 固定首项，并利用 $\sqrt S\,|A_{i,y}|=|A_{i,\theta}|$。这些正是 (F) 所需的平方余项界。$\sigma$ 的单极和一阶导数也已得到，故在上述光滑整远端假设下可直接接 (F) 至 (H)，不需独立输入 (B)。
