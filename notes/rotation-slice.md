# 普通轴球面的弧长竞争与放大后的线质量

## 1. 结论与前提

取[直接法](rotation-direct.md)的四维定常轴对称全局极小映射。允许任意有限实耦合矩阵、独立实电荷、有限角动量及任意非极端轴段长 $h>0$。沿用无磁单极、轴子和标量势的模型。只考虑不碰视界的普通外轴。下文采用[边界稿 §§2–3](rotation-edge.md)的局部变分和切片换向、[轨道稿](rotation-orbit.md)的应力恒等式和离轴估计。结论是对这类极小映射放大极限的必要限制，仍待独立复核。

辅助空间用 Weyl 坐标 $(\rho,z)$，体积 $dV_3=d^3\xi/(2\pi)$，轴对称积分化为 $\rho\,d\rho\,dz$。记轴为 $\ell$，$d\ell$ 为通常长度。完整靶映射写成
$$
 \Phi=(L,T,\chi,\psi,Y_{\rm tw}),\qquad L=\log\sqrt X,\qquad
 T=\sigma/2,\qquad U=L-\log\rho .
$$
靶度规见[中心稿 §2](rotation-central.md)，以 $|\cdot|_G$ 表示。记完整拉回张量为 $\mathcal G$，只把其中的 $dL^2$ 换成 $dU^2$ 得 $B$，故 $B_{zz}=|\partial_z\Phi|_G^2$。记电、磁及扭转能量密度分别为 $E_i,M_i,J_0$，置
$$
 K=\sum_i(E_i+M_i)+2J_0,\qquad
 G_T=\sum_i\alpha_i(E_i-M_i),
$$
$$
 C_A=\operatorname{conv}\{0,\pm\alpha_i\},\quad B_*=\max_i|\alpha_i|
$$
（空行集取 $B_*=0$）。于是 $G_T\in K C_A$。记 $\mu$ 为[轨道稿 §2](rotation-orbit.md)的度规函数。

在一条固定紧普通轴段上任选球心 $O_j$，取 $r_j\downarrow0$。对任一局部有限测度 $\omega$ 写
$$
 \mathcal D_{O,r}\omega(E)=r^{-1}\omega(O+r E).
$$
考虑下列三种测度的任一联合局部弱极限，第三个为向量测度。
$$
 \mathcal D_{O_j,r_j}(K\,dV_3,\ B_{zz}\,dV_3,\ G_T\,dV_3)
 \ \rightharpoonup\ (\nu,\lambda,\omega).
$$
**轴向能量不留线质量。** 有 $\lambda|_\ell=0$。至于源测度，写 $\nu|_\ell=\kappa\,d\ell$，$\omega|_\ell=g\,d\ell$，则几乎处处
$$
 \boxed{(1-\kappa)^2+|g|^2=1,\qquad g\in\kappa C_A .}                 \tag{1}
$$
特别地，或 $\kappa=0$，或存在 $p=g/\kappa\in C_A$ 使
$$
             \kappa=\frac{2}{1+|p|^2}\ge\frac{2}{1+B_*^2}.
$$
不要求原尺度的轴向能量比趋于零或二。§§2–3 给出新的球面竞争，§§4–6 在极限轴的典型点再次放大。最后说明这一限制离完整普通轴正则性还差什么。

## 2. 冻结完整球面迹

取普通轴心 $O$，球半径 $R$ 足够小。以下用 $r$ 表示球内到 $O$ 的距离。以 $\theta$ 为极角，$t=\log\tan(\theta/2)$，从而 $\sin\theta=\operatorname{sech}t$。记
$$
 d(R)=R^{-1}\int_{B_R}\operatorname{tr} B\,dV_3,\quad
 A_\theta(R)=\int_{\partial B_R}(\operatorname{tr}B-B_{rr})\,dS,\quad
 F(R)=\int_{\partial B_R}\mathcal G_{rr}\,dS .
$$
这里 $dS$ 同样除以 $2\pi$。按[轨道稿 §5 式 (8)](rotation-orbit.md)，
$$
                     A_\theta=d+F-2 .                              \tag{2}
$$
以下固定一个使 (2) 成立、两项球面积分有限且球面迹满足轴端条件的好半径。这些条件对几乎每个半径成立。依[边界稿 §3](rotation-edge.md)，从两极沿球面读取的三种势均有规定的同一组轴值。可预先减去本轴段的常数。

令 $f(t)=\Phi(R,t)$，$v(t)=|f'(t)|_G$。把完整场冻结为 $\Phi_0(r,t)=f(t)$。此时约化第一坐标为
$$
             U_0(r,t)=U(R,t)+\log(R/r).
$$
其余约化坐标沿射线不变，角能量在每个球面都等于 $A_\theta(R)$，径向只有 $-1/r$，球面积分为二。因此冻结映射总约化能量为 $R(A_\theta+2)$。球面上 $U,T$ 的 $t$ 导数平方可积，故两者至多增长为 $O(1+\sqrt{|t|})$。连同 $\log(R/r)$ 的局部平方可积性，这保证了球内平直变量的 Sobolev 条件。轴外紧集上的其余坐标具有原要求的局部正则性。除球心这一零长度例外外，趋向轴时 $t$ 趋于相应的无穷端，故三种势的轴迹保持原值。外球面迹一致，可按原容许类拼接。约化第一坐标与原变分坐标相差固定的光滑调和项，局部能量差保持不变。

球面上的约化角速度是从 $f'$ 减去 $b(t)e_L$ 后的模，其中 $e_L$ 为单位 $L$ 方向，$b(t)=(\log\sin\theta)'=-\tanh t$。因角测度和角微分的因子相消，
$$
 \int_{\mathbb R}|f'-b e_L|_G^2\,dt=A_\theta(R).
$$
由反三角不等式及 $1-|b|\in L^2(\mathbb R)$，得
$$
 D=\int_{\mathbb R}(v-1)^2dt<\infty .
$$
有向弧长 $\tau(t)=\int_0^t v(l)\,dl$ 满足 $|\tau(t)-t|\le\sqrt{D|t|}$，故覆盖整条实线。沿曲线按弧长重参，写成
$$
        f(t)=\gamma(t+\delta(t)),\qquad \delta=\tau-t .
$$
曲线 $\gamma:\mathbb R\to\mathrm{target}$ 为 $1$-Lipschitz。原曲线零速区间上为常值，故定义无歧义。这里不要求曲线为测地线或无自交。

## 3. 弧长的标量竞争

将 $\delta$ 沿射线延拓。它在球内属于 $H^1$，梯度能量为 $RD$。平方可积由上节增长界和角测度 $\operatorname{sech}^2t\,dt$ 得到，跨轴弱导数可用零容量对数截断，先截断函数值再取极限。

取任意轴对称 $\varphi\in C_c^\infty(B_R\setminus\ell)$，球内试探场为
$$
              \Phi_\varphi=\gamma(t+\delta+\varphi).
$$
它在轴及球面附近保留冻结映射，改动处的参数落在紧区间，靶曲线在常规坐标中局部 Lipschitz，故为容许竞争者。比较它与冻结映射的约化能量。改动区内可先用完整能量，因为两者之差中的交叉项为
$$
 -2\int\nabla\log\rho\cdot\nabla(L_\varphi-L_0)\,dV_3=0 .
$$
这里只在离轴紧支撑上使用调和性。由 $\gamma$ 的长度界，新完整能量密度至多为 $|\nabla(t+\delta+\varphi)|^2$，旧密度恰为 $|\nabla(t+\delta)|^2$。后一个等号直接来自 $\tau'=v$。又 $\Delta_3t=0$ 于轴外，因 $\sin\theta\,\partial_\theta t=1$。消去 $\nabla t$ 与 $\nabla\varphi$ 的配对得到
$$
 R d(R)\le R(A_\theta+2)
       +\int_{B_R}\big(|\nabla(\delta+\varphi)|^2-|\nabla\delta|^2\big)dV_3 .
                                                                    \tag{3}
$$
完整能量可能在轴上发散。以上只计算了改动区内的差，未相减两个发散积分。

令 $\bar\delta$ 为球面平均，取标量延拓
$$
         h(r,t)=\bar\delta+(r/R)(\delta(t)-\bar\delta).
$$
由单位二球的 Poincaré 不等式，
$$
 \int_{B_R}|\nabla h|^2dV_3
   =\frac R3\left(D+\int_{\mathbb R}|\delta-\bar\delta|^2
                   \operatorname{sech}^2t\,dt\right)
   \le RD/2 .
$$
因 $h-\delta$ 的球面迹为零，可在 $H^1_0(B_R)$ 中用上述 $\varphi$ 逼近。先取球内光滑紧支撑逼近并作绕轴平均，再对每个固定光滑函数乘横向对数截断。截断从 $\rho=\epsilon^2$ 的零过渡到 $\rho=\epsilon$ 的一，梯度平方积分为 $O_R(1/|\log\epsilon|)$，可光滑化。这样只需在 (3) 的标量能量中取极限，无须证明最终复合映射的迹。结合 (2)，得
$$
 \boxed{\int_{\mathbb R}(|\partial_t\Phi(R,t)|_G-1)^2dt\le 2F(R).}     \tag{4}
$$
该估计控制整条经线，尤其包括趋向两极的尾部。

## 4. 极限轴上的第二次放大

由[轨道稿 §§3–4](rotation-orbit.md)，在稍大的紧普通轴段，有对所有充分小半径统一成立的界
$$
 R^{-1}\int_{B_R}K\,dV_3\le7,\qquad
 H(R)=R^{-1}\int_{B_R} B_{zz}\,dV_3\le5/2 .
$$
因此 §1 的三类测度在各紧集上总变差一致有界。对轴心开球将相同的线性增长界传给极限，轴上限制均对长度绝对连续。写 $\lambda|_\ell=b\,d\ell$，另两项如 §1。凸条件 $g\in\kappa C_A$ 由各线性泛函的不等式取弱极限后限制到轴得到，取可数稠密的方向已够。

在几乎每个轴点 $P$，对 $l\downarrow0$ 有
$$
 \mathcal D_{P,l}(\nu,\lambda,\omega)\ \rightharpoonup\
                  (\kappa(P),b(P),g(P))\,d\ell .                    \tag{5}
$$
轴上部分使用一维 Lebesgue 微分。对离轴部分的总变差 $\eta$，测度微分定理给 $\eta(B_l(P))/l\to0$，因为 $\eta$ 与轴长测度互相奇异。也可把各测度先限制在有界大球内，再用可数穷竭。对任意固定倍数的球同样成立，遂得局部弱收敛。

固定这样的 $P$ 和一列 $l_k\downarrow0$。先固定 $k$，让第一次放大序号足够大，使再放大后的三测度逼近 (5) 左端。用各紧球上连续紧支撑测试函数的可数稠密族作对角选择。线性增长界保证局部总变差一致有界，故所取子列在所有测试函数上都得到 (5) 右端。这组复合放大来自原映射，球心和半径分别是
$$
              P_k=O_{j_k}+r_{j_k}P,\qquad R_k=r_{j_k}l_k .
$$
它们仍在同一稍大的紧轴段内。因此可同时使用原映射的极小性结论 (4) 和均匀离轴估计。此处没有把极限映射假定为带原轴迹的极小者。

## 5. 轴向线质量必为零

把原完整映射在 $P_k$ 以 $R_k$ 放大，用[直接法 §5](rotation-direct.md)的靶等距平移与伸缩使固定赤道基点像相同，记为 $\Phi_k$。这些等距只给 $L,T$ 加常数，保持各项能量密度的靶表达式。因[轨道稿 §8](rotation-orbit.md)的 $\rho|d\Phi_k|_G\le C_A'$，离轴紧集上可沿有界长度路线控制像，再用内点椭圆估计和对角子列得到光滑收敛。这里沿用[几何曲线稿 §6](rotation-profiles.md)的紧性，所需估计在移动球心上一致。

(5) 右端全支撑在轴上，故极限映射的 $K$ 和 $B_{zz}$ 在轴外恒零。于是其电、磁及扭转势为常数，平直坐标与 $z$ 无关且调和，必有
$$
                 (L_\infty,T_\infty)=v\log\rho+c,\qquad
                 v=(v_L,v_T).
$$
这里 $v$ 表示常向量。还不能仅凭弱收敛断言 $b(P)=0$。

对放大后的半径 $1<r<2$，(4) 沿几乎每个半径成立。它在单位变换与靶等距下保持不变。由[轨道稿 §§3、5](rotation-orbit.md)的 $F=N-2m+2$ 和任一单位对数窗口内 $\int N\,ds\le17$，
$$
 \int_1^2\int_{\mathbb R}(|\partial_t\Phi_k(r,t)|_G-1)^2dt\,\frac{dr}{r}
 \le 2(17+2\log 2).
$$
离轴光滑收敛与 Fatou 引理给极限同一界。因 $\rho=r\operatorname{sech}t$，极限角速度为 $|v||\tanh t|$。若 $|v|\ne1$，被积函数在两端都有严格正的极限，矛盾。因此
$$
                              |v|=1 .                              \tag{6}
$$

最后恢复可能丢失的轴向能量。按[轨道稿 §2](rotation-orbit.md)，在整个普通轴小球内分布成立
$$
       -\Delta_3(\mu-\log\rho)=2 B_{zz}.
$$
确实 $\mu-\log\rho=q+2U$，将该稿的 $\Delta_3 q=2K-2B_{zz}$ 和 $-\Delta_3 U=K$ 相加即得。放大后的 $\mu_k$ 只需复合坐标变换，允许加常数。离轴有
$$
 \partial_\rho\mu_k=\rho(\mathcal G_{\rho\rho}-\mathcal G_{zz}),\qquad
 \partial_z\mu_k=2\rho\mathcal G_{\rho z}.
$$
故 $|\nabla\mu_k|\le C/\rho$，对 $dV_3$ 局部可积，且其梯度在轴外收敛到 $|v|^2\nabla\log\rho$。由支配收敛，分布配对中的 $\nabla(\mu_k-\log\rho)$ 趋零。结合 (5) 得 $2b(P)=0$。这对几乎每个 $P$ 成立，故 $\lambda|_\ell=0$。

## 6. 源的线密度及尚未排除的情形

同样把 $-\Delta_3 U=K,\ \Delta_3 T=G_T$ 传至极限。靶归一化与坐标缩放只给 $U,T$ 另加常数，其梯度也有可积控制 $C/\rho$。对归一化体积 $dV_3$，分布 $\Delta_3\log\rho$ 正是 $d\ell$，可对横向小圆柱积分核对。于是
$$
             \kappa(P)=1-v_L,\qquad g(P)=v_T .
$$
代入 (6) 得 (1)。若 $\kappa>0$，令 $p=g/\kappa$，则
$2\kappa=\kappa^2(1+|p|^2)$，给出 §1 的显式下界。特别是[几何曲线稿 §§4–5](rotation-profiles.md)中固定坏点沿 $d(R_j)\to\infty$ 的放大，已有 $\kappa\ge c_A/2>0$ 几乎处处，故可加强为
$$
                \nu|_\ell\ \ge\ \frac{2}{1+B_*^2}\,d\ell .
$$

**统一薄管估计。** 对固定紧普通轴段 $I$ 及充分小的固定 $R_0$，
$$
 \lim_{\delta\downarrow0}\quad
 \sup_{O\in I,\ 0<R\le R_0}
 \frac1R\int_{B_R(O)\cap\{\rho<\delta R\}}B_{zz}\,dV_3=0 .
$$
否则取反例序列。若半径有正下界，原密度的局部可积性即给矛盾。若半径趋零，取联合放大极限，对每个固定 $\eta>0$，闭单位球与 $\{\rho\le\eta\}$ 的交都保留正的统一质量下界，由紧集上极限不等式得到。再令 $\eta\downarrow0$，与 $\lambda|_\ell=0$ 矛盾。

**范围。** 这是基于前稿输入的纸笔推导。它排除任何带轴向能量线质量的候选放大，也排除不满足 (1) 的源线密度。它没有排除 $K$ 本身的正线质量，亦未排除球能量比有界但源密度持续非零的坏点。因此尚未证明任意耦合矩阵的普通轴正则性和完整非极端时空存在性。
