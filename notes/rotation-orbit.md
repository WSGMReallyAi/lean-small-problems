# 旋转轴的几何判据与单调量

[后续的两条几何曲线](rotation-profiles.md)统一恢复八个尺度量，并把单位速测地线极限推广到局部耗散趋零的窗口。

## 1. 一个方向的圆周读数

固定[直接法](rotation-direct.md)的四维定常轴对称约化极小映射。允许任意有限个 Maxwell 场和标量、任意实指数耦合矩阵、独立实电荷、有限角动量和固定非极端轴段长。仍无磁单极、轴子或标量势。以下只讨论普通外轴点 $O$，不含视界端点。设 $\rho$ 为 Weyl 横坐标，$X=g_{\phi\phi}$，角坐标周期为 $2\pi$。轴外圆周长为 $2\pi\sqrt X$。取以 $O$ 为心的辅助欧氏球，半径 $r$，极角 $\theta$。因 $\rho=r\sin\theta$，可写
$$
 U=\log(\sqrt X/\rho),\qquad s=\log(r_0/r).
$$
**结论一。** 固定任一闭角区 $0<\theta_0\le\theta\le\pi-\theta_0$。无论 $O$ 是否已知正则，都有
$$
 \sup_\theta\sqrt X(r,\theta)\longrightarrow0 .
$$
正则时 $\sqrt X/\rho$ 有有限正极限。若 $O$ 不正则，则对所有充分小的 $r$，
$$
 \inf_\theta\frac{\sqrt X(r,\theta)}{\rho}
       \ge C(O,\theta_0)(r_0/r)^{\gamma_A},\qquad \gamma_A>0 .
$$
因此只看一条固定非切向射线，甚至只看它上面某一列趋零半径，就足以判别正则性。这里 $\rho$ 是规范坐标，不能当作时空的固有距离。

**结论二。** 记 $K$ 为电磁能量加两倍扭转能量的密度。坏点需要每个充分小的球都有
$$
 c_A\le m(r):=r^{-1}\int_{B_r(O)}K\,dV\le7 .
$$
还可改成固定比例的球壳。这加强了[前稿](rotation-scale.md)的正比例尺度下界。

**统一方式。** §3 用轴向能量给出阻尼恒等式，§5 将它写成修正轨道半径的单调公式。§9 在有限耗散情形把极限方程归约为单位速测地线。本文是待复核的研究稿，§11 列明形式化范围。没有排除所有坏点。

## 2. 轴向应力提供另一个球平均

沿用[前稿 §2](rotation-scale.md)的 $T=\sigma/2,p_i,q_i,Z$ 和 $K$，令
$$
 B=dU^2+|dT|^2+\sum_i(p_i^2+q_i^2)+Z^2,\qquad e=\operatorname{tr}B .
$$
右边的平方先作对称张量积。记轴向坐标为 $z$，$dV=\rho\,d\rho\,dz$，球面面积为 $2r^2$。用横线表示球面平均，点表示对 $s$ 求导。引入
$$
 d=\frac1r\int_{B_r}e\,dV,\qquad
 H=\frac1r\int_{B_r} B_{zz}\,dV,\qquad N=\int_{\partial B_r}B_{rr}\,dS .
$$
$H$ 在本文仅表示轴向能量比。由[边界稿 §10](rotation-edge.md)及 $-\Delta_3U=K$，
$$
 \dot d=2m-2N,\qquad \dot{\bar U}=m/2,\qquad m^2\le2N .\tag{1}
$$
关键是恢复[两极稿 §5](rotation-rod.md)的几何量
$$
 q=\mu-\log\rho-2U,\quad
 q_\rho=\rho(B_{\rho\rho}-B_{zz}),\qquad q_z=2\rho B_{\rho z}.
$$
$\mu$ 的归一化见[重建稿 §§5–6](rotation-spacetime.md)。由沿轴的域变分和远端归一化，$q$ 在半平面局部属于 $W^{1,1}$，轴迹为零。这一结论先于普通外轴正则性。

轴外 $\Delta_2\mu=-\operatorname{tr}\mathcal G$，其中完整靶张量 $\mathcal G$ 由 $B$ 把 $dU$ 改成 $dU+d\log\rho$ 得到，$\Delta_2$ 为平面 Laplace 算子。展开得
$$
 \Delta_2 q=2K-e,\qquad \Delta_3 q=2K-2B_{zz}. \tag{2}
$$
跨轴检验第二式时，在 $\epsilon<\rho<2\epsilon$ 截断。含截断梯度的项由 $C\int_{\rm strip}|\nabla q|\,d\rho dz$ 控制，趋于零。第一式只需乘 $\rho$ 后使用，同一论证适用。无须假定轴上梯度有界。

## 3. 阻尼与逐尺度通用上界

由 (2) 的三维式，$\dot{\bar q}=H-m$。对平面式使用
$$
 \rho\Delta_2q=\operatorname{div}_2(\rho\nabla q-q\,\mathbf e_\rho).
$$
轴上的第二项通量为零，正是这里需要 $q$ 的零迹。对半球盘积分，圆弧上的两项分别是 $-2r\dot{\bar q},-2r\bar q$。两式都可先用光滑径向测试函数，再取球截断。于是
$$
 2m-d=-2\dot{\bar q}-2\bar q,\qquad
 \boxed{\bar q=d/2-H,\qquad \dot H+H=2m-N.}\tag{3}
$$
平均取局部绝对连续代表，微分等式按几乎处处理解。$N-m^2/2\ge0$，故
$$
 \dot H+H+\tfrac12(m-2)^2+(N-m^2/2)=2 .
$$
为了同时限制 $m$，用球内非负质量的单调性 $\dot m\le m$。取
$$
 b(x)=\begin{cases}0&0\le x\le2,\\(x-2)^3/(6x)&x>2.\end{cases}
$$
它是非减 $C^1$ 函数，$b+xb'=(x-2)_+^2/2$。从而
$$
 \boxed{\mathcal L=H+b(m),\qquad
 \dot{\mathcal L}+\mathcal L+(N-m^2/2)\le2.}\tag{4}
$$
积分得 $\mathcal L(s)\le2+(\mathcal L(0)-2)e^{-s}$。对所有充分小的球，$H\le5/2,\ m<7$，因为 $b(7)>5/2$。这两个上界的数值与场数、耦合强度无关。进入该范围的半径可依赖解。由固定外球的总能量，在紧普通轴段上可以统一选取起始尺度。

还有一个有用的推论。对上述范围内长为一的任何对数区间，由 (3)
$$
 \int_s^{s+1} N(t)\,dt\le14+5/2<17 .\tag{5}
$$
这里完全没有用到 $d$ 的统一上界。

## 4. 从正比例尺度到每个小球

[前稿 §§2–5](rotation-scale.md)的一次检验使用 $\nu=K\,dV$ 限于固定小球 $B_{r_*}$，以及 Newton 分解中调和余项的梯度界 $H_*$。若 $O$ 是坏点，则每个小尺度 $t$ 都有
$$
 \delta_A\le t H_*+\frac{\nu(B_{2t})}{t}
                  +t\int_{2t<r<r_*}r^{-2}\,d\nu .
$$
过去第三项可能从外层带入很大贡献。由 (4)，选固定 $r_1<r_*$，使 $\nu(B_R)\le7R$ 对 $R\le r_1$ 成立。取 $t=\lambda R,\ 0<\lambda<1/2$。对 $R<r<r_1$ 用分部积分，
$$
 \int_{R<r<r_1} r^{-2}\,d\nu\le7/r_1+14(1/R-1/r_1)\le14/R.
$$
对 $2t<r<R$ 直接用 $(2t)^{-2}\nu(B_R)$。固定远部连同调和项对充分小 $R$ 贡献至多 $\lambda$。故
$$
 \delta_A\le 16\lambda+\frac{5m(R)}{4\lambda}.
$$
可先缩小 $\delta_A$ 至多一，再取 $\lambda=\delta_A/32$，得到
$$
 \boxed{m(R)\ge c_A=\delta_A\lambda/3>0.}\tag{6}
$$
若 $\beta=c_A/14$，则 $(\nu(B_R)-\nu(B_{\beta R}))/R\ge c_A/2$。所以连固定比例的球壳也不能漏掉集中。反之，正则时 $K$ 局部有界，$m(R)=O(R^2)$。

**信息保留。** 在同一极小映射、同一普通轴点上，正则等价于 $\liminf m=0$，也等价于归一化球壳质量沿某一列尺度趋零（用上面的固定 $\beta$）。固定足够小的半径后，若 $m<c_A$ 也可判为正则。但这里没有给出适用于所有解的统一起始半径或可计算数值阈值。

## 5. 一个修正轨道半径与三种表示

令
$$
 a=\log r+\bar U,\qquad
 \boxed{P=a+d/4,\qquad F=\int_{\partial B_r}\mathcal G_{rr}\,dS.}
$$
$a$ 与 $\log\sqrt X$ 的球面平均只差固定常数 $c_0=\overline{\log\sin\theta}$。完整径向导数中的 $d\log\rho$ 在球面法向取值 $1/r$，故 $F=N-2m+2$。结合 (1)、(3) 得
$$
 \dot a=m/2-1,\qquad
 \boxed{\dot P=-F/2,\qquad 2\dot a^2\le F,\qquad
             \dot H+H=2-F.}\tag{7}
$$
若 $A_\theta=\int_{\partial B_r}(e-B_{rr})\,dS$，则 $\dot d=d-N-A_\theta$，所以
$$
 A_\theta=d+F-2 .\tag{8}
$$
还能只用几何量写出 $P$。由 $\bar\mu=\bar q+\log r+c_0+2\bar U$，
$$
 \dot{\bar\mu}=H-1,\qquad
 2P=\bar\mu+\log r-c_0+H
    =\bar\mu+\log r-c_0+1+\dot{\bar\mu} . \tag{9}
$$
修正项 $d/4$ 恰好消去 $m$ 的不定号贡献。右侧只剩非负的完整径向能量。原来需要分别追踪的轴向能量与径向能量现在都能由 $\bar\mu$ 的变化读出。

**能否只靠 $P$ 判定正则性。** 可以。正则时 $P-\log r$ 有有限极限。坏点由 (6) 知 $\bar U\ge c_As/2-C$，又 $d\ge0$，所以 $P-\log r$ 至少线性增长。对坏点还有
$$
 \limsup_{s\to\infty}\frac1s\int_0^s F\,dt\le2-c_A .
$$
正则时该平均趋于 2。这些等价只保留轴点分类所需的信息。给出 $P$ 并不能分别恢复每行电磁场，也没有将所有可能的奇性分为唯一一种。

## 6. 极小性把单调性加强为积分控制

以本轴段的零迹规范取
$$
 x_i=\chi_i e^{-U+\alpha_i\cdot T}/\rho,\qquad
 y_i=\psi_i e^{-U-\alpha_i\cdot T}/\rho,\qquad
 z_c=(Y-2\sum_i\psi_i\chi_i)/(2X).
$$
沿一条球面经线写 $t=\log\tan(\theta/2)$。$t$ 上的角能量正是 $A_\theta$。例如 $U,T$ 的两点差合并范数至多 $\sqrt{A_\theta|t-t'|}$。用[边界稿 §5](rotation-edge.md)的零迹积分法，得
$$
 \sup_{\partial B_r}\big(\sum_i(x_i^2+y_i^2)+4z_c^2\big)
      \le C\exp(C A_\theta).\tag{10}
$$
这里 $C$ 可依赖矩阵。具体地，在同侧尾部，$\sin\theta'/\sin\theta\le2e^{-|t-t'|}$。乘上指数权比后，平方积分由 $C\int_0^\infty\exp(-2l+C\sqrt{l A_\theta})dl$ 控制。先估电磁分量，再用 $dY=2XZ+4\sum_i\psi_i d\chi_i$ 估中心分量。多项式损失并入指数。

**球面通量。** 沿 $\chi_i,\psi_i$ 同乘 $e^{\tau f}$，$Y$ 乘 $e^{2\tau f}$。$f$ 在球内为一，在外面为零，过渡只在球面附近。极小性给出
$$
 r m=\int_{\partial B_r}\left[\sum_i(x_i p_i+y_i q_i)+2z_c Z\right]_r dS .\tag{11}
$$
确实，能量的一阶变分除以二为 $\int (fK+\langle df,\sum_i(x_i p_i+y_i q_i)+2z_c Z\rangle)dV$。由[边界稿 §11](rotation-edge.md)，几乎每个球面的两个极点都是正则点。对这样的半径取足够薄的正则过渡层，再逼近球截断。内球中只有常数伸缩，保留轴迹和有限能量，故不要求归一化势在那里可积。这一步也排除了直接在潜在坏点上对通量分部积分的风险。

## 7. 即使在待定的轴点，球面平均半径也趋零

由 (10)、(11) 及 Cauchy 不等式，因 $F$ 控制电磁与扭转的径向能量，
$$
 m^2\le C\exp(C A_\theta) F .
$$
当 $F\le1$，由 (8) 有 $A_\theta\le d$。又 $(m-2)^2\le2F$，所以 $m$ 和 $F$ 不能同时很小。若 $F>1$ 则无需这一步。增大常数后得到
$$
 \boxed{F\ge c\,e^{-k d},\qquad c,k>0.}\tag{12}
$$
这里及以下不主张常数最优。结合 $d=4(P-a)$，有
$$
 -\frac{d}{ds}\exp(4k P)
    =2k F\exp(4k P)\ge2kc\exp(4k a).
$$
因此对所有 $S\ge0$，
$$
 \int_S^\infty e^{4k a(s)}\,ds\le\frac{e^{4kP(S)}}{2kc} .\tag{13}
$$
因为 $\dot a\ge-1$，若 $a$ 在趋于无穷的一列点上有共同下界，则每个这样的点后面长度一的区间也有共同下界，取不交子列即与 (13) 矛盾。故
$$
 a\to-\infty .
$$
这消除了只有 $P$ 单调时仍可能出现的有限半径极限。$e^{a+c_0}$ 是几何平均意义下的轨道半径。要得到点态结论，还需 §8。

**球能量比有界时的定量版本。** 若某点的 $d$ 在所有小尺度满足 $d\le D$，令 $\eta=\min(1,c e^{-kD})$，则 $P(s)\le C-\eta s/2$，从而 $e^a\le C r^{\eta/2}$。对这样的点还可由 $\dot H+H=2-F$ 得 $\limsup H\le2-\eta$。有限总能量本身不提供这个假设。

## 8. 从球平均到任一固定方向

以下说明即使 $d$ 无界也有足够的离轴控制。对紧普通轴段附近的每个轴外点，令 $l$ 为到轴距离，以其垂足为球心，取子午平面内以该点为心、半径 $l/4$ 的盘。盘内 $r\asymp l$ 且 $\sin\theta$ 有统一正下界。由 (4)、(5)
$$
 \int_{\rm disk} B_{zz}\,\rho\,d\rho dz\le C l,\quad
 \int_{\rm disk} B_{rr}\,\rho\,d\rho dz\le C l.
$$
第二式由球面积分再沿半径积分，所用对数区间长度小于一。注意此处 $r$ 针对垂足定义。因为 $\partial_r=\sin\theta\,\partial_\rho+\cos\theta\,\partial_z$，这两个方向控制全部梯度。加上 $d\log\rho$ 的固定代价，完整靶映射在该盘上有统一的二维无权能量界。

**统一内估计。** 缩到单位盘。由[直接法 §5](rotation-direct.md)的圆盘比较可从有界能量启动小能量估计。取同心半径 $t$ 上无权能量 $D(t)$，在一个固定但足够长的对数区间中必有 $tD'(t)$ 小于任给阈值。该圆周的像落在同一正规坐标球内，用圆内调和比较给 $D(t)\le2tD'(t)$。因此存在统一正的起始半径下界。对半盘内每个中心重复，取得统一小能量衰减和 Hölder 界。用靶等距平移归一化后，在更小盘里由[直接法 §7](rotation-direct.md)的调和替换和内点正则性得到统一一阶界，内估计常数只用固定的齐性靶和缩放后光滑正权。换回尺度，
$$
 \rho\,|d\mathcal U|_{\mathcal G}\le C_A .
$$
这里 $\mathcal U$ 是完整靶映射。特别有 $|\partial_\theta U|\le C_A/\sin\theta$，沿经线积分后 $|U(r,\theta)-U(r,\pi/2)|\le C_A|\log\tan(\theta/2)|$，右端对球面测度可积。故在每个固定闭角区，
$$
 |U(r,\theta)-\bar U(r)|\le C_{A,\theta_0},\qquad
 \sqrt X\asymp e^a .
$$
结合 (6)、(13) 即得 §1，也得到 $\int_0^{r_0}\sup_{\theta}\, X^{2k}\,dr/r<\infty$，上确界限于该角区。此处不对同时滑向极点的任意曲线作结论。

## 9. 有限耗散时的极限是一条单位速测地线

单调量 $P$ 或者趋于负无穷，或者有有限极限。第二种情形等价于 $\int_0^\infty F\,ds<\infty$。由 §7，第二种情形下 $d\to\infty$。由 (7) 的线性方程
$$
 H(s)=2+(H(0)-2)e^{-s}-\int_0^s e^{t-s}F(t)\,dt\to2 .
$$
还知道 $\int_0^\infty(m-2)^2ds<\infty$。因为 $\dot m\le m$，若 $m>2+\epsilon$，前面固定长度的小区间有 $m>2+\epsilon/2$。若 $m<2-\epsilon$，后面固定长度的小区间有 $m<2-\epsilon/2$。故 $m\to2$。

任取 $r_j\downarrow0$，将完整靶映射在 $O$ 处作空间放大 $\xi\mapsto O+r_j\xi$，再用靶等距变换把一个固定赤道点的像移到同一基点。由 §8，在每个离轴紧集有统一梯度界，沿路径控制靶距离。靶完备且有限维，闭有界球紧。开域椭圆内估计和对角子列给光滑局部极限。在每个固定球壳上径向耗散都趋零，故极限只依赖 $\theta$。完整调和映射方程变成
$$
 \nabla_\theta(\sin\theta\,\partial_\theta\mathcal U_\infty)=0 .
$$
因 $dt/d\theta=1/\sin\theta$，这就是 $t\in\mathbb R$ 上的测地线，设速率为 $v$。

**速率的确定。** 对完整张量 $\mathcal G$，$\mu_\rho=\rho(\mathcal G_{\rho\rho}-\mathcal G_{zz}),\ \mu_z=2\rho\mathcal G_{\rho z}$。极限映射仅有角向导数，代入得 $-r\partial_r\mu\to\sin^2\theta\,|\partial_\theta\mathcal U_\infty|^2=v^2$。由 §8，$|r\partial_r\mu|\le C/\sin\theta$，可在球面平均中取极限。由 (9) 该平均趋于 $2-1=1$，故 $v=1$。只声称子列极限及其速率。靶平移可能改变轴迹的坐标表示，不能给测地线擅自加上原映射的两端边值。

## 10. 哪些变量可以合并，哪些必须保留

**轴向能量也能单独判别。** 由 $\dot{\bar q}=H-m$，
$$
 \int_0^s H(t)\,dt=\int_0^s m(t)\,dt+d(s)/2-H(s)-\bar q(0).
$$
右边最后三项的和有统一下界。正则点上 $H=O(r^2)$，坏点上 (6) 给出 $\liminf s^{-1}\int_0^s H\ge c_A$。因此 $H$ 的长时间平均足以分类。由 (9)，等价地只查 $\bar\mu-\log r$ 是否次线性增长。并未从这个平均自动得出每个尺度的 $H$ 都有正下界。

**两侧临界值。** 在坏点，$H(s+t)\le e^t H(s)$ 来自球内轴向能量的非负性。对充分大 $s$，在 $[s,s+L]$ 积分得
$$
 c_A L\le\int_s^{s+L}m\le d(s)/2+2e^L H(s).
$$
取 $L=(d(s)/2+1)/c_A$，则 $H(s)\ge e^{-L}/2$。故 $H$ 沿子列趋零要求 $d$ 沿同一子列趋无穷。

若 $H(s_j)\to2$，由 (7) 和 (4) 在 $[s_j-1,s_j]$ 上积分知该区间的 $\int F\to0$。由 $2\dot a^2\le F$ 及 $\dot d=-2F-4\dot a$，球能量比在这段时间上的振幅趋零。由 (12) 又知 $d(s_j)\to\infty$。可见 $H$ 接近零和接近二都受同一个变量 $d$ 的限制，不能直接把 $d$ 从定量分析中删去。

**有限耗散的进一步限制。** 若 $P$ 有有限极限，$\dot a\in L^2$，先固定尾部再用 Cauchy 不等式得到 $a=o(\sqrt s)$，故 $d=o(\sqrt s)$。同时 (12) 要求 $\int e^{-kd}\,ds<\infty$。因此这一支若存在，它的球能量比发散但次于 $\sqrt s$，离轴放大极限仍为单位速测地线。另一支 $P\to-\infty$ 也包括全部正则点，仍须用 §1 或 §5 区分。

## 11. 核验范围与研究接口

**用于下一步的分解。** 现在可以分别研究两件事。一是在有限耗散时，单位速测地线能否由满足原轴迹和全局极小性的序列实现。二是在无限耗散时，能否排除 $m$ 逐尺度有正下界的情况。即使第一件事完成，也没有自动解决第二件事。本文的判据对[临界分支](rotation-drop.md)中电荷为零而场非零的情形也适用，但未证明该分支在普通轴处处正则。

**与高维的关系。** 球面通量所用的势伸缩只依赖相应能量中的齐次权。阻尼方程则实际使用了四维约化的二维子午平面、单个退化旋转方向与 $q$ 的零迹。更高维中应先找相应的应力通量与几何标量，不能直接沿用系数 2 或 $d/4$。前稿的任意维对偶估计和物理通量结论仍独立有效，沿用其假设。

**形式化范围。** 四个新模块共 22 项定理。

- [RotationAxisDamping](../LeanSmallProblems/BlackHoles/RotationAxisDamping.lean) 八项。给定应力与球面积分恒等式后的消元、阻尼分拆、屏障公式、代数上界和单位区间预算。
- [RotationAxisOrbit](../LeanSmallProblems/BlackHoles/RotationAxisOrbit.lean) 六项。单调修正与角能量公式、速度界、势伸缩的扭转项、通量平方界、正下界和指数配方。
- [RotationAxisWindow](../LeanSmallProblems/BlackHoles/RotationAxisWindow.lean) 五项。中间壳代价、由一次检验导出的下界、固定球壳、轴向积分及射线估计中的代数。
- [RotationAxisTrace](../LeanSmallProblems/BlackHoles/RotationAxisTrace.lean) 三项。给定离散递减预算时的趋零、假定正反两侧估计的序列等价，以及指数比较。

这些模块没有形式化完整微分几何或偏微分方程。跨轴、球面迹、竞争映射、内点一致估计、测地线极限和前稿依赖为纸笔证明，待独立复核及人工核对。没有认定文献优先权。
