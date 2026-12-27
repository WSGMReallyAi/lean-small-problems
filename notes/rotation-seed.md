# 旋转黑洞的普通轴集中与固定度规下的物质场刚性

[后续稿](rotation-imbalance.md)允许度规一起变化，给出静态质量像、严格旋转的质量障碍和任意轨道坐标下的代数度规检验。

## 1. 先对照原问题

[原问题](rotation-coupling.md)要为任意有限数目独立电荷、指定的任意实耦合矩阵与有限旋转找到通用闭式。固定四维渐近平坦、定常、轴对称、非极端、无磁单极的模型
$$
 16\pi\mathcal L=\mathcal R-\tfrac12|d\sigma|^2-\sum_i e^{-\alpha_i\cdot\sigma}F_i^2,
 \qquad \sigma_\infty=0 .
$$
无轴子、标量势或额外物质。场继承两种对称。$G_{ij}=\alpha_i\cdot\alpha_j$。本轮分别检验两条路径。

**变分解能否对所有矩阵重建？** [上轮](rotation-vector.md)在矩阵条件 (V) 下接通普通轴。[本轮的轴向估计](rotation-slice.md)对任意矩阵排除了放大后有轴向能量留在轴线上的情形。仍不能排除全部源集中。没有扩大已证处处正则的参数范围。

**能否固定已知的旋转度规，任意改变标量和 Maxwell 场？** 本文给出在所列远端类中的否定判据。对具有非零标量单极的单场种子，固定完整度规与每个电荷会强制整个标量场和全部电磁场强都按同一个种子分配。零电荷行也不能附加额外场。Kerr–Newman 的常标量情形有对应结论。判据既给必要条件，又给显式实现。它限制固定度规的办法，对其他度规没有作否定推断。

**为什么值得检验。** [旧多场代入 §6](rotation-unified.md)只在假定所有场成比例的构造中得到矩阵限制。若改变场的空间分布就能解除限制，已有闭式几何仍可能覆盖一般矩阵。本轮从 Einstein 方程的迹、两个独立的电磁应力分量及远端椭圆方程反推比例性，不预设这种代入。

以下为待复核的分析证明。仅 §10 列出的数学步骤已在 Lean 中核验。特别地，轴向放大与固定度规是两条独立论证，后一结论不依赖所有极小映射的正则性。

## 2. 普通轴上实际排除了哪种反例

取[直接法](rotation-direct.md)中任一极小映射，$K$ 为电磁能量加两倍扭转能量，$B_{zz}$ 为完整靶映射在轴向的速度平方。采用 $dV_3=d^3x/(2\pi)$。由[几何稿 §4](rotation-orbit.md)，只要每个普通轴心 $O$ 都有
$$
             \liminf_{R\downarrow0}\frac{1}{R}\int_{B_R(O)}K\,dV_3=0
$$
就能排除普通轴坏点。两极另依赖[端点论证](rotation-rod.md)。

**新的必要条件。** [弧长竞争稿 §§2–6](rotation-slice.md)给出，对任意紧普通轴段和充分小的统一 $R_0$，
$$
 \lim_{\delta\downarrow0}\ \sup_{O,\ 0<R\le R_0}
 \frac1R\int_{B_R(O)\cap\{\rho<\delta R\}} B_{zz}\,dV_3=0 .
$$
考虑 $K\,dV_3$ 在任意移动轴心、趋零尺度下的放大极限，测度按半径的一次方归一化。它在轴上的线密度 $\kappa$ 几乎处处满足
$$
 \kappa=0\qquad\text{或}\qquad
 \frac{2}{1+\max_i|\alpha_i|^2}\le\kappa\le2 .
$$
不再要求沿原放大序列预先有轴向能量比的端值极限。

**关键机制。** 把完整球面迹按弧长重参。让弧长和经线坐标 $t=\log\tan(\theta/2)$ 的差在球内作标量延拓，极小性给出
$$
 \int_{\mathbb R}(|\partial_t\Phi|_{\mathcal G}-1)^2dt
 \le2\int_{\partial B_R}|\partial_R\Phi|_{\mathcal G}^2\,dS .
$$
在极限轴的典型点再次放大，离轴极限的平直部分形如 $v\log\rho+c$，其余势为常数。上式迫使 $|v|=1$。由度规应力的分布恒等式，轴向缺陷恰为 $(1-|v|^2)/2$。这一推导不需要把原来的轴迹传给放大极限。

**未闭合处。** $B_{zz}$ 不控制全部横向导数。即使 $|v|=1$，仍可有 $\kappa=1-v_L>0$。另外，若球能量比有界，仍须排除轴外壳层一直承载正源质量的情况。把上述薄管积分直接换成全球的 $K$ 会跳过这两处缺口。

## 3. 固定几何的精确结论

**对象。** 取一个单 Maxwell 场、单标量的纯电荷种子 $(g,\varphi,F)$，耦合 $\beta>0$，电荷 $q>0$。固定整个度规，允许任意有限个候选场。远端用[附录 §§1–3](rotation-seed-proof.md)的共同坐标及规范，$S=1-y^2$，$\Delta=r(r-h)$。假设外端含所有大球和两极，度规在渐近平坦笛卡尔坐标中满足 $g-\eta=O_\infty(r^{-1})$，标量单极 $s_0\ne0$。这里 $O_\infty$ 表示任意固定阶的尺度导数和光滑球面导数有相同阶的界，常数可随阶改变。要求外端上场光滑、取附录中的圆性势表示，并且各标量一致趋零。种子应力及 Ricci 张量满足 §4 的远端衰减。比较在同一时间及方位 Killing 场归一化下进行。

**定理。** 设 $I=\{i:Q_i\ne0\}$，$p_i=Q_i^2/q^2$。同一度规上有这些电荷的解，当且仅当
$$
 \boxed{\quad\sum_i Q_i^2=q^2,\qquad
        \sum_j G_{ij}p_j=\beta^2\quad (i\in I).\quad}              \tag{1}
$$
此时取 $e=\beta^{-1}\sum_i p_i\alpha_i$，则 $|e|=1$，并且在整个连通光滑开外区内
$$
             \sigma=e\varphi,\qquad F_i=(Q_i/q)F .                 \tag{2}
$$
开外区假设同属[重建稿](rotation-spacetime.md)的圆性约化类，$X>0$ 且轨道基为正定。规范势只在规范变换意义下确定。若只在远端有同一度规，结论只需在远端理解。若种子为带电 Kerr–Newman，替换 $\beta=0$，相应条件为 $\sum_iQ_i^2=q^2$ 和 $\sum_i Q_i^2\alpha_i=0$，此时 $\sigma=0$，场强仍由 (2) 给出。

**充分性。** 由 (1) 加权求和得 $|\sum p_i\alpha_i|^2=\beta^2$。活跃行满足 $\alpha_i\cdot e=\beta$。代入 (2) 后应力的系数之和为一，标量源方向和大小均正确，Maxwell 方程逐行成立。常标量情形同理。这里复用了原有的单轮廓构造。必要性和物质场唯一性见 §§4–8。

## 4. 远端的共同椭圆系统

令 $s=\operatorname{arcosh}(2r/h-1)$，$t=e^{-s}$，则 $\partial_s=\sqrt\Delta\,\partial_r$，$t\asymp r^{-1}$。此后的 $t$ 是远端小参数。记 $D$ 为柱面 $\mathbb R_s\times S^2$ 的一阶导数，标量的大阶记号对应这个柱面。所有估计只对一个给定的光滑解取常数。

远端时间 Killing 场 $K_0$ 类时，取趋零的时间势 $U_i,V_i$，
$$
 dU_i=\iota_{K_0}F_i,\qquad dV_i=\iota_{K_0}(k_i *_4F_i),
 \qquad k_i=e^{-\alpha_i\cdot\sigma}.
$$
光滑全远端上两式闭而且可积。收缩对 $(dU_i,dV_i)$ 能逐点线性恢复 $F_i$，系数光滑依赖于 $g,K_0,k_i$，在远端一致有界。[附录 §7](rotation-seed-proof.md)给出了从同度规、光滑远端和 $\sigma\to0$ 推出单极的方法，那里只用种子应力的 $O(r^{-4})$ 界。一般种子在此要求这个界，以及 $\operatorname{Ric}(g)=O_\infty(r^{-4})$，KK 和 Kerr–Newman 直接满足。

写 $f=(\sigma,U_i,V_i)$。对每个定常轴对称分量，
$$
 \frac{C^2}{L}\Box_g f=
 (\partial_s^2+\coth s\,\partial_s+\Delta_{S^2}) f .
$$
由两式取散度及四维物质方程，$\Box_g f$ 仅含 $\nabla K_0$ 乘以场强、标量梯度乘以场强及场强的二次项。$\nabla K_0=O_\infty(t^2)$，$C^2/L=O_\infty(t^{-2})$，从柱面导数恢复空间梯度另带一因子 $O(t)$。故乘上 $C^2/L$ 后，右侧是 $O_\infty(t)$ 的系数乘以 $Df$ 加有界系数的二次项，系数对 $f$ 光滑。此推导在光滑球面坐标中进行，避免轴上的坐标分母。

初始 $f,Df=O(t)$。固定宽柱带内逐次用内点 $W^{2,p}$ 及 Schauder 估计得 $f=O_\infty(t)$。附录 §7 的单极余项 $O(r^{-2}\log r)$ 通过同样估计保留到各阶，因去掉首项后柱面源为 $O_\infty(t^2)$。电势单极由各 $Q_i$ 决定，磁势无单极。换成轴势得
$$
 \sigma=\Sigma/r+O_\infty(t^{7/4}),\quad
 \chi_i=Q_i y+S\,O_\infty(t^{3/4}),\qquad
 \psi_i=S\,O_\infty(t^{3/4}).                                     \tag{3}
$$
这里用轴向 Killing 场收缩 $F_i,k_i *_4F_i$，柱面上的二形式多一个 $t^{-1}$ 因子。光滑轴对称函数的球面界给出相应 $y$ 导数界，极点用偶 Taylor 展开，除以 $S$ 时利用两端零迹，每一固定阶只多用有限阶导数。

## 5. 由同一度规反推电荷条件

沿用[附录 §§3–5](rotation-seed-proof.md)。这里给出不要求种子标量偶极为零的版本。令
$$
 \mathcal D(f)=(f_y,\ f_s/\sqrt S),\quad
 E_i=k_i^{-1}|\mathcal D(\chi_i)|^2,\quad M_i=k_i|\mathcal D(\psi_i)|^2 .
$$
本节至 §7 的 $E_i,M_i$ 等于附录中 $\mathcal E_i,\mathcal M_i$ 乘 $L$。下标 0 表示种子。由 Einstein 方程的时间分量、旋转混合分量和迹，
$$
\begin{aligned}
 &\sum_i(E_i+M_i)=E_0+M_0,\qquad
 \sum_i d\psi_i\wedge d\chi_i=d\psi_0\wedge d\chi_0,\\
 &|\sigma_s|^2+S|\sigma_y|^2=\varphi_s^2+S\varphi_y^2.
\end{aligned}\tag{4}
$$
楔积等式见[重建稿 §7](rotation-spacetime.md)的 $R^\tau{}_\phi$。由 (3) 与迹得 $|\Sigma|=|s_0|$，令 $e=\Sigma/s_0$，$\tau=\sigma-e\varphi$，$u=e\cdot\tau$。特别地
$$
 2(\varphi_s u_s+S\varphi_y u_y)=-|D\tau|^2 .                    \tag{5}
$$
因为 $\varphi_s\sim -s_0/r$，若 $\tau=O_\infty(t^k)$、$k>1$，则
$$
                         u=O_\infty(t^{2k-1}).                      \tag{6}
$$
确实，除以 $2\varphi_s$ 后，输运速度 $S\varphi_y/\varphi_s=O_\infty(t^{3/4})$，在两极为零。流从任意充分大的 $s$ 到未来无穷的每一固定阶空间导数一致有界，由变分方程和速度导数的可积性归纳即可。沿流从无穷远积分即得 (6)，再由方程恢复 $s$ 导数。

记 $t_i=e\cdot\alpha_i$。由 (3) 和 $\overline{\chi_{i,y}}=Q_i$，
$$
 \overline{E_i\pm M_i}=Q_i^2(1+s_0 t_i/r)+O(t^{3/2}).
$$
横线表示 $dy/2$ 平均。由 (4) 首式得 $\sum Q_i^2=q^2$ 及 $\sum Q_i^2t_i=\beta q^2$。

## 6. 两个非负量必须同时为零

记 $N=\sum Q_i^2\alpha_i-\beta q^2 e$，$V=\sum Q_i^2(t_i-\beta)^2$。平均标量方程为
$$
 \partial_r(\Delta\overline{\tau_r})=
 2\overline{L^{-1}\big[\sum\alpha_i(E_i-M_i)-\beta e(E_0-M_0)\big]}.
$$
$L^{-1}=r^{-2}(1+O_\infty(t))$。向量右端为 $2N/r^2+o(r^{-2})$。在 $e$ 方向，方括号常数项逐点消失，余项逐点为 $O(t^{3/4})$。故 $L^{-1}$ 的角向误差不影响该方向的 $r^{-3}$ 项，由 §5 的两个矩条件得
$$
 \Delta\overline{\tau_r}=-2N/r+o(r^{-1}),\qquad
 \Delta\overline{u_r}=-s_0 V/r^2+o(r^{-2}) .
$$
积分常数由 (3) 固定为零。现在 (6) 取 $k=7/4$，给出 $u=O_\infty(t^{5/2})$。因 $\varphi_y=O_\infty(t^{7/4})$ 且 $\varphi_s-\overline{\varphi_s}$ 同阶，式 (5) 乘 $r^4$ 平均，两个非单极交叉项均为 $O(t^{1/4})$。于是
$$
 0=r^4\overline{|D\tau|^2}+2s_0^2 V+o(1),\qquad
 \liminf r^4\overline{|D\tau|^2}\ge4|N|^2 .
$$
由此 $N=0$ 且 $V=0$，即每个活跃行有 $t_i=\beta$，给出 (1)。这一步只用了无穷远的同一度规。若常标量带电种子为 Kerr–Newman，则 (4) 直接强制 $\sigma=0$，标量方程首项强制 $\sum Q_i^2\alpha_i=0$。

**新的问题。** 到这里仅知道电荷列可由 (2) 实现。是否可能同一度规、同一电荷却有不成比例的场？以下用实际解减去 (2) 的解，不对真实解假设形式幂级数。

## 7. 在相同度规下反复提高远端衰减阶

取 $w_i=Q_i/q$。以 $\delta$ 表示与 (2) 之差，令 $Z=\delta f=(\tau,\delta U_i,\delta V_i)$。假定 $Z=O_\infty(t^k)$，初始可取 $k=7/4$。由 §4 的场强恢复、柱面缩放和两轴零迹，
$$
 a_i=\delta\chi_i=S\,O_\infty(t^{k-1}),\quad
 b_i=\delta\psi_i=S\,O_\infty(t^{k-1}),\quad
 A=\sum_i w_i a_i,\quad B=\sum_i w_i b_i .
$$
先证明 $A,B=O_\infty(t^{2k-2})$。把 (4) 前两式分别对电场和楔积展开。由于 $\sum w_i^2\alpha_i=\beta e$，所有线性权重变化只含 $u$，由 (6) 已有 $O_\infty(t^{2k-1})$。所有二次余项至多为 $O_\infty(t^{2k-2})$。因此若 $A/S,B/S=O_\infty(t^l)$，
$$
\begin{aligned}
 0&=2q e^{\beta\varphi} A_y + O_\infty(t^{l+3/4})+O_\infty(t^{2k-2}),\\
 0&=q B_s + O_\infty(t^{l+3/4})+O_\infty(t^{2k-2}).
\end{aligned}
$$
第一式的其余线性项由 $\mathcal D(\chi_0-qy)$ 与 $\mathcal D(\psi_0)$ 给出，第二式取 $ds\wedge dy$ 系数。各径向乘积中的 $1/S$ 用两因子的轴零点消去。沿 $y$ 从轴积分第一式，从无穷远沿 $s$ 积分第二式，再除去 $S$，阶数从 $l$ 升到 $\min(l+3/4,2k-2)$。始于 $l=k-1$，有限次即得所需的界。

**取回平方项。** 在 (4) 首式保留带正权的电磁差平方。交叉项中 $2q A_y$ 平均为零，余下的种子系数偏差至少多给 $t^{3/4}$。含权重扰动乘以场差的项为 $O(t^{2k-1})$，纯权重线性项由 (6) 控制。于是
$$
 \sum_i\overline{|\mathcal D(a_i)|^2+|\mathcal D(b_i)|^2}
                       =O(t^{2k-2+3/4}).                          \tag{7}
$$
尚需控制标量差。沿 $e$ 投影的标量差方程中，活跃行系数为 $\beta$，非活跃行只有二次项。利用 (4) 首式消去电项，源为
$$
 \frac{2}{L}\left(\sum_{i\notin I}(t_i-\beta)(E_i-M_i)
                  -2\beta\left[\sum_i M_i-M_0\right]\right)=O(t^{2k}).
$$
这里用到 $B$ 的提高阶。下一节将这一估计与 (7) 合并。

## 8. 从任意阶消失到完全相等

由上式及 $\partial_r(\Delta\overline{u_r})=O(t^{2k})$，从无穷远积分，得 $\overline{u_s}=O(t^{2k})$。积分常数因 $2k-1>1$ 和 (6) 消失。再对 (5) 平均，把 $\varphi_s$ 的平均与起伏分开，得到
$$
 \overline{|D\tau|^2}=O(t^{2k+3/4}).
$$
(7) 的轴势导数换回时间势导数多一因子 $t$。具体地，轴向单位向量为 $(SL)^{-1/2}\partial_\phi$，对场强与对偶的收缩控制全部分量。乘回时间收缩并取柱面导数后，
$$
 |D\delta U_i|+|D\delta V_i|
 \le Ct\left(|\mathcal D(a_i)|+|\mathcal D(b_i)|+|\tau|\right).
$$
确切地，令 $l=(SL)^{-1/2}\partial_\phi$，则 $|\iota_lF_i|=|\mathcal D(\psi_i)|/C$，$|\iota_l(k_i *_4F_i)|=|\mathcal D(\chi_i)|/C$。时间 Killing 场的正交分量有界，换成柱面导数乘 $C/\sqrt L$，总因子为 $L^{-1/2}=O(t)$。改变权重只多出 $O(t|\tau|)$。也可由[附录 §3](rotation-seed-proof.md)的势微分式及其对偶直接核对。故 $DZ$ 在每张球面上的 $L^2$ 范数为 $O(t^{k+3/8})$，沿 $s$ 积分对 $Z$ 同样成立。

由 §4 同度规下的差方程，写 $\mathcal P=\partial_s^2+\partial_s+\Delta_{S^2}$，则
$$
               |\mathcal P Z|\le C t (|DZ|+|Z|).                 \tag{8}
$$
这是光滑线性差系统，低阶系数及其各阶柱面导数为 $O(t)$。在固定宽度的柱带上用内点椭圆估计和 Sobolev 嵌入，即得 $Z=O_\infty(t^{k+3/8})$。重复便有任意幂次衰减。对 Kerr–Newman，$\tau=0$，省去标量部分即可。

**排除无限阶非零余项。** 对紧支撑光滑 $Y$ 作 $s$ 的 Fourier 变换和球谐分解。令 $\lambda=N+1/2$，$N$ 为正整数。$e^{\lambda s}\mathcal P e^{-\lambda s}$ 的乘子模平方为
$$
 (\xi^2+(\lambda+\ell)^2)(\xi^2+(\lambda-\ell-1)^2)
 \ge (1+\lambda^2+\ell(\ell+1)+\xi^2)/32 .
$$
Plancherel 公式给 $\|e^{\lambda s}DY\|_2+(1+\lambda)\|e^{\lambda s}Y\|_2\le C\|e^{\lambda s}\mathcal P Y\|_2$。令 $Y=\chi Z$，其中 $\chi$ 在 $s\le s_*$ 为零，在 $s\ge s_*+1$ 为一。先加远端截断，每个固定 $\lambda$ 下由任意幂次衰减去掉。选 $s_*$ 使 (8) 可吸收，剩余交换子至多 $C_*e^{\lambda(s_*+1)}$。在 $s\ge s_*+2$ 令 $\lambda\to\infty$ 得 $Z=0$。恢复场强后，开外区轴外的解析椭圆系统给出连通延拓，最后按连续性回到轴及光滑视界。

## 9. 直接给定轴段长、全部电荷和角动量

取 $h>0$、$J\in\mathbb R$，$q=(\sum Q_i^2)^{1/2}>0$。下式用四维物理角动量，$g_{\tau\phi}\sim -2J\sin^2\theta/r$，等于[统一稿 §8](rotation-unified.md)角动量读数的一半。

**Kaluza–Klein 电种子。** 对 $i\in I$ 检查 $\sum_j G_{ij}Q_j^2=3q^2$。若通过，令 $z$ 是下式唯一的正根，
$$
 \boxed{ z^3-h^2 z^2-(4q^2 h^2+16J^2)z-64J^2q^2=0. }            \tag{9}
$$
因为 $z^2/(z+4q^2)-16J^2/z=h^2$ 左端严格递增，零端极限至多为零，正无穷极限为正无穷。$J=0$ 时不能取清分母产生的零根。置
$$
 m=\frac{z}{\sqrt{z+4q^2}},\quad a=\frac{2J}{\sqrt z},\quad
 s_u=\frac{2q}{\sqrt z},\quad c_u=\sqrt{1+s_u^2}.
$$
则 $m^2-4a^2=h^2$，$m s_u c_u/2=q$，$ma c_u/2=J$。由 [Kunz 等](https://arxiv.org/abs/hep-th/0606005) 的已知解，记 $R=r+(m-h)/2$，$\Sigma_K=R^2+a^2\cos^2\theta$，$Z_K=mR/\Sigma_K$，$H=1+Z_Ks_u^2$，$\Omega=c_u\,d\tau-a\sin^2\theta\,d\phi$，则
$$
\begin{aligned}
 g=\sqrt H\big[&-d\tau^2+\Sigma_K(dR^2/(R^2-mR+a^2)+d\theta^2)\\
               &+(R^2+a^2)\sin^2\theta\,d\phi^2+(Z_K/H)\Omega^2\big],\\
 \sigma&=-\tfrac12\big(\sum p_i\alpha_i\big)\log H,\qquad
 \mathcal A_i=\frac{Q_i}{q}\frac{Z_Ks_u}{2H}\Omega .
\end{aligned}
$$
外根 $(m+h)/2$ 是简单根。参数只用一次三次代数求根和初等运算。

**Kerr–Newman。** 若 $\sum Q_i^2\alpha_i=0$，令 $c=q^2+h^2/4$，取 $M^2=(c+\sqrt{c^2+4J^2})/2$、$a=J/M$，再按[原题 §§4–5](rotation-coupling.md)取场。$q=0$ 走真空 Kerr。上述构造都不需要小旋转。§§3–8 说明保留相应的完整度规时，改用额外标量轮廓、独立 Maxwell 场或局部对偶并不能绕过各自条件。

## 10. 哪些情形还需要真正不同的几何

对固定的活跃集，$v=\sum p_i\alpha_i$ 在通过 (1) 时就是原点到活跃行仿射包的垂足。它垂直于所有行差，因此与比例的选取无关。可用比例恰为 $\sum p_i=1,\ p_i>0,\ \sum p_i\alpha_i=v$，另需 $|v|=\beta$。若要求一个开集的独立电荷同时适用，所有活跃行必须相同且长度为 $\beta$。对常标量种子须全部为零。这些线性条件本来用于同比构造，刚性定理把它们扩展到了整个同度规问题。

**一个与上轮相交的检验。** 取 $G_{11}=G_{22}=5,\ G_{12}=1$。按[上轮 §8](rotation-vector.md)，普通轴判据容许所有电荷和旋转。两行均带电时，KK 条件恰为 $p_1=p_2=1/2$。只有一行带电时也不通过。由于 $G$ 正定，非零电荷不能配平成 Kerr–Newman。更强地，若 $Q_1 Q_2\ne0$ 且 $|Q_1|\ne|Q_2|$，则 $(Gp)_1\ne(Gp)_2$，连选择其他正耦合的单场种子也无效，前提是种子满足 §3 的单极与远端假设。这个例子把正则性与闭式表达之间的缺口具体化。

**核验边界。** 使用 Lean MCP 的 lean_diagnostic_messages、lean_verify，并以固定工具链构建黑洞模块及逐项检查公理。MCP 返回结果后的退出清理有事件循环已关闭的异常，保留原日志。

- [SliceSpeed](../LeanSmallProblems/BlackHoles/RotationSliceSpeed.lean) 核验标量替换的能量比较、积分推出单位速率及给定应力关系后的零缺陷。
- [SeedVariance](../LeanSmallProblems/BlackHoles/RotationSeedVariance.lean) 的 gram_iff_unit_moments 核验实内积空间中矩条件与活跃行 Gram 条件等价。
- [SeedGap](../LeanSmallProblems/BlackHoles/RotationSeedGap.lean) 核验半整数谱隙。[SeedCubic](../LeanSmallProblems/BlackHoles/RotationSeedCubic.lean) 核验 (9) 的正根存在唯一性和物理选参。

几何输入、极小性、测度放大、渐近与唯一延拓是纸笔证明。按 alphaXiv 检索并核对 [Huang 与 Chen](https://arxiv.org/abs/2610.06037) 的特定两场嵌入、[Yazadjiev](https://arxiv.org/abs/1009.2442) 的四维单场黑洞唯一性及上述 KK 公式。前两项的假设与本稿固定度规、任意多场的反向命题不同。未作原创性或优先权认定。

**下轮目标。** 正则性需要控制横向源或直接取到低源尺度。闭式路线应让度规也响应多场，在不平衡电荷下检验能否由至少两个独立场轮廓同时满足扭转与标量方程。本稿不声称已扩大通用闭式解的参数域。
