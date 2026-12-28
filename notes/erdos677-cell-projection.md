# Erdős 677 的大公因数、曲线重数和整表限制

## 1. 结论和边界

令 $k\ge2,\ m\ge n+k,\ n\ge0$，$H=\log m$。对 $z=(i,j)\in[k]^2$ 写
$$
 x_i=m+i,\quad y_j=n+j,\quad
 g_z=\gcd(x_i,y_j),\quad w_z=\log g_z/H.
$$
本页的 $w$ 用**完整**公因数。[分层计数](erdos677-multiscale.md)用的是 $U_z=g_z/\gcd(g_z,L_k)$，其中 $L_k=\operatorname{lcm}(1,\ldots,k)$。两者的逐格主项不能混用。

**大格定理（纸笔）。** 固定 $\delta,\eta>0$。存在只依赖它们的常数 $C$。当 $H>C\log(2k)$ 时，若
$$
 S=\{z:w_z\ge\delta\},\qquad \sum_{z\in S}w_z^2>1+\eta,              \tag{1}
$$
则有一条过 $(m,n)$ 的绝对不可约整系数曲线 $F$，次数 $1\le d\le C$，系数绝对值至多 $(2k)^C$。令 $r_z$ 为 $F$ 在 $(-i,-j)$ 的重数，曲线外取零。对**全部**格同时有
$$
 \boxed{\quad
 \left|w_z-\frac{r_z}{d}\right|\ll_{\delta,\eta}
                  \sqrt{\frac{\log(2k)}H}.\quad}                    \tag{2}
$$
曲线外还有 $g_z\le(2k)^{O_{\delta,\eta}(1)}$。可以把 (1) 的充分条件改用 $\log U_z/H$ 或任意 $0\le w'_z\le w_z$。结论仍然读出 $g_z$。定理不假定最小公倍数相等。

**次数降至二。** 若 $\delta>1/3$，同样条件下可取 $d\le2$。所以任意固定 $\epsilon>0$，只要有九格满足 $g_z\ge m^{1/3+\epsilon}$，就能在 $H>C_\epsilon\log(2k)$ 时应用。更精确地，在下表中 $B=(2k)^{O_{\delta,\eta}(1)}$ 可统一为一个数。

| 同一条曲线和格的位置 | 完整公因数满足的界 |
| --- | --- |
| 曲线外 | $g_z\le B$ |
| 一次曲线上 | $x_i/B\le g_z\le x_i$ |
| 二次曲线上 | $x_i/(4B^2)\le g_z^2\le 2B x_i$ |

对一张表只能选一种曲线。特别地，高处不能同时有一批触发上述判据的大格和一个落在这三段以外的格。也不能在曲线上混用直线和二次的两种大值。$C$ 可增大以保证三段分开。结论不主张上述必要条件足以实现一张表。

[CellProjection](../LeanSmallProblems/Erdos677/CellProjection.lean) 验证了约分、对数公式、给定高度比较后的误差换算、二次曲线的有限双侧界和下文的参数例。[CellBudget.genus_budget](../LeanSmallProblems/Erdos677/CellBudget.lean) 验证了从亏格不等式得到的平方和界。插值、代数几何和文献中的高度定理未整体形式化。

## 2. 同一张表如何强制出现一条曲线

从 $S$ 依次取格，首次使所取格集 $E$ 的 $s=\sum_E w_z^2>1+\eta$ 时停止。因为 $0<w_z\le\log(2m)/H\le2$，有 $s\le5+\eta$，$|E|\le (5+\eta)/\delta^2$。取足够大的正整数 $N$，只依赖 $\delta,\eta$，设
$$
 e_z=\lfloor Nw_z\rfloor,\qquad D=\left\lceil N(\sqrt s+s)/2\right\rceil .
$$
在 $[1+\eta,5+\eta]$ 上 $s-\sqrt s$ 有正下界。于是可以一致保证
$$
 \sum_E\binom{e_z+1}{2}<\binom{D+2}{2},\qquad
 \sum_E e_z w_z>D+1 .
$$
前一式左侧至多 $N^2s/2+O_{\delta,\eta}(N)$，后一式左侧至少 $Ns-O_{\delta,\eta}(1)$。在总次数至多 $D$ 的二元式上，令每个 $(-i,-j)$ 处总阶数小于 $e_z$ 的平移系数为零。这些是整数线性方程，矩阵规模有界，元素为 $(2k)^{O_{\delta,\eta}(1)}$。取满秩子式并增加一个自由列，按余子式求解，得到非零整式 $G$，系数同样有此界。零秩时可直接取一个基向量。

逐格代入有 $g_z^{e_z}\mid G(m,n)$。对于两个不同格，$\gcd(g_z,g_{z'})$ 整除某个不为零的行差或列差，至多为 $k$。合并成最小公倍数时，相对直接相乘的对数损失为 $O_{\delta,\eta}(\log(2k))$。具体地，各素数处指数总和减最大值不超过全部两两最小值之和，而幂次间的最大公因数至多为原公因数的 $\max e_z$ 次幂。因此若 $G(m,n)\ne0$，
$$
 (D+1)H-O_{\delta,\eta}(\log(2k))
 \le\log|G(m,n)|\le DH+O_{\delta,\eta}(\log(2k)),
$$
矛盾。门槛增大后 $G(m,n)=0$。

取在大点消失的本原有理不可约因子 $F$。它的系数仍是 $(2k)^{O_{\delta,\eta}(1)}$。例如作代换 $Y=X^{D+1}$，各单项式不混叠，再用一元整因子的根界和首项整除性。若 $F$ 只依赖一个变量，整数根强迫其为一次。此时若只依赖第二变量，还要注意 $n$ 可能很小。由 (1) 中任一格有 $n+k\ge m^\delta$，故这两种情形在所取门槛之上都不发生。

若 $F$ 几何可约，绝对因子经归一化后相互共轭，整数点必同时在至少两个上面，故 $F_Y(m,n)=0$。特征零及有理不可约性保证 $\operatorname{Res}_Y(F,F_Y)$ 非零，其次数有界、系数至多 $(2k)^{O_{\delta,\eta}(1)}$，却以 $m$ 为根，矛盾。不同的两个有界次数、同类小高度不可约关系也会由结式给出相同矛盾。因此任何固定几组此类关系在充分高处只给同一个分量，曲线的选择无需随格改变。

## 3. 一次投影同时读出所有格的重数

本节允许独立给定绝对不可约的 $F\in\mathbb Z[X,Y]$，次数 $d$ 固定，$F(m,n)=0$，令 $J=1+\log\max|\mathrm{coeff}(F)|$。在任意格上若 $F(-i,-j)\ne0$，则
$$
 g_z\mid F(-i,-j),\qquad \log g_z\le J+O_d(\log(2k)).
$$
以下对 $r=r_z\ge1$ 作投影。写 $F(x-i,y-j)=\sum_{\nu=r}^d F_\nu(x,y)$，其中 $F_\nu$ 是齐次部分。若 $r=d$，齐次二元式在代数闭域分裂，故 $d=1$。直线方向约分后给 $x_i/g_z\le\max|\mathrm{coeff}(F_1)|$。设 $e=d-r>0$。选 $0\le l\le d$ 的整数使 $F_d(-l,1)\ne0$，这样的 $l$ 存在，且整张表可共用。定义
$$
 W=x_i+l y_j,\qquad v=y_j/W,\qquad
 Q(Z,V)=\sum_{\nu=r}^d Z^{\nu-r} F_\nu(1-lV,V).
$$
有 $Q(W,v)=0$，$\deg_Z Q=e,\ \deg_V Q=d$，且 $Q$ 绝对不可约。事实上反变换 $x=Z(1-lV),\ y=ZV$ 在 $Z=x+ly\ne0$ 上是同构。原不可约曲线不被删掉，新式也不含因子 $Z$，因为常数项 $F_r(1-lV,V)$ 非零。系数的射影对数高度至多 $J+O_d(\log(2k))$。

用 P. Habegger [Quasi-equivalence of Heights and Runge's Theorem，arXiv:1608.04206v1，定理 1](https://arxiv.org/pdf/1608.04206v1#page=1)。核对了原文的绝对不可约、两个正偏次数和射影系数高度条件。其式 (1) 在这里给出
$$
 \left|\frac{h(W)}d-\frac{h(v)}e\right|
 \ll_d\sqrt{(J+\log(2k))\max\{h(W)/d,h(v)/e\}}.
$$
$h$ 为绝对对数高度。由 $0<y_j<x_i$，
$$
 h(W)=\log W=H+O_d(1),\qquad h(v)=h(W)-\log g_z.
$$
这一步使用 $\gcd(W,y_j)=g_z$，若直接把分母写为 $W$ 会漏掉整个主项。于是
$$
 \boxed{\left|\log g_z-\frac{r_z}d H\right|
         \ll_d\sqrt{(J+\log(2k))H}.}                                 \tag{3}
$$
对曲线外和直线情形，先前的直接界与平凡界 $O(H)$ 取小也给 (3)。固定 $d$ 的隐常数与表宽、格位置和 $F$ 的实际系数无关。对 §2 的 $F$ 得 (2)。只需 $J=o(H),\ \log k=o(H)$，便有一致的 $o(1)$ 误差。这里没有对 $d\to\infty$ 取同一个隐常数。


## 4. 为何三分之一以上能降到二次

绝对不可约平面曲线任取若干不同的点，重数满足
$$
 \sum r_z(r_z-1)\le(d-1)(d-2).
$$
这是平面曲线的亏格不等式。具体地，取射影闭包，在所选各点各吹起一次。严格变换的除子类为 $dL-\sum r_z E_z$，典范类为 $-3L+\sum E_z$。由 $L^2=1,\ E_z^2=-1$ 及其余交数为零，伴随公式给出算术亏格
$((d-1)(d-2)-\sum r_z(r_z-1))/2$。严格变换仍为整射影曲线，算术亏格非负。无需奇点全是普通多重点。

在 §2 选取的有界个点 $E$ 上，增大 $C$ 后 (2) 给出
$$
 \sum_E r_z^2>d^2,\qquad 3r_z>d\quad(z\in E)
$$
（第二式用 $\delta>1/3$）。若 $d\ge3$，则 $d-2\le3(r_z-1)$，故
$$
 (d-2)\sum_E r_z\le3\sum_E r_z(r_z-1)\le3(d-1)(d-2),
 \qquad \sum_E r_z^2\le(d-1)(d-2)+3(d-1)=d^2-1,
$$
矛盾。这里先把格数限制住，避免将 (2) 的误差累加 $k^2$ 次。九格推论取 $\delta=1/3+\epsilon$ 和 $0<\eta<9\delta^2-1$。

## 5. 二次情形的整系数证明

若 $F(-i,-j)=0$，平移后为
$$
 Q(x,y)+l x+h y=0,\qquad Q(x,y)=a x^2+bxy+c y^2.
$$
设 $B\ge1$ 控制 $|b|,|c|,|l|,|h|$。记 $R=Q(h,-l)$。若 $R=0$，则或者一次项为零，或者切线是分量，均与绝对不可约性矛盾。令 $g=g_z,\ u=x_i/g,\ v=y_j/g,\ W=Q(u,v)$。约去 $g$ 后 $gW+lu+hv=0$。直接相乘得
$$
 \begin{aligned}
 Ru^2&=W[h^2+g((bh-cl)u+chv)],\\
 Rv^2&=W[l^2+g((bl-ah)v+alu)].
 \end{aligned}
$$
因此 $W\mid R$，用到 $\gcd(u,v)=1$。由 $R\ne0$ 有 $1\le|W|\le|R|$。第一式给 $u^2\le4B^2gu$，原等式给 $g\le 2Bu$。乘回 $g$ 即得 §1 的双侧界。可以对每格独立选 $B$，也可以由平移系数统一取最大值。高度比较只给平方根级的对数误差，这里的误差为 $O(\log(2B))$。

## 6. 两种直接的检验

**大格分支确实有必要。** 对任意 $d\ge1,\ N\ge k$，取
$$
 m=N^d+N-k,\qquad n=N^d-k,\qquad
 (i,j)=(k-t^d-t,\ k-t^d),\quad t\in\mathbb Z_{\ge0},\quad t^d+t<k.
$$
有 $m-n=N$，且
$$
 g_{ij}=\gcd(N^d-t^d+N-t,N^d-t^d)=N-t.
$$
关系式为 $(X-Y)^d=Y+k$，所列格都是光滑点。取 $N$ 超过 $k$ 的任意固定幂，则对固定 $d$，有无界多个 $w_z$ 一致趋于 $1/d$。故不能对一般分离区间无例外地要求大格平方和至多 $1+o(1)$。另取 $m=N^d+N^r-k,\ n=N^d-k$，对 $1\le r\le d$ 有 $g_{kk}=N^r$，所以单格可趋于任意这种分数。这里没有假定碰撞。例如第一族固定 $d$、取 $N=(2k)^{2k}$ 时，[一致交数界](erdos677-four-jets.md) §1 已排除充分大 $k$ 上的单向整除。

**小对偶向量现在给出整张表的预测。** 用[严格候选的格](erdos677-bent-rows.md)，令 $T\le Y\le2T,\ T\ge k^{24},\ P=\max(1,1/\lambda_3)$。实际碰撞满足严格候选条件，且 $X=2m+k+1,\ Y=2n+k+1,\ 1<X/Y<4$。由[完整对角模数](erdos677-diagonal-transfer.md) §§2–3，在 $P\le Y$ 时，$K\ne0$ 给非零八次以内整式 $\mathcal R(X,Y)=0$，$K=0$ 给 $2l[n_0 l(X^2+Y^2)+5J_1XY]=L$，$l\ne0$。两支系数都为 $(kP)^{O(1)}$，此处 $n_0$ 为辅助系数。代入中心得到过 $(m,n)$ 的非零关系。因 $n\asymp m$，若 $H>C_0\log(kP)$，用 §2 的因子论证和 (3)，得到绝对常数 $C_1$ 和**同一个** $1\le d\le 8$，满足
$$
 \max_z\left|w_z-r_z/d\right|\le C_1\sqrt{\log(kP)/H}.                \tag{4}
$$
其余情形取整格平凡界。故令
$$
 D_8=\min_{1\le d\le8}\ \max_z\ \min_{0\le r\le d,\ r\in\mathbb Z}
                   |w_z-r/d|
$$
（外层也只取整数），有绝对常数 $c>0$ 使
$$
 \boxed{\log(kP)\ge c H D_8^2.}                                    \tag{5}
$$
特别地，若 $D_8\ge\gamma>0$ 且 $\log k=o(H)$，则 $\lambda_3\le k\,m^{-c\gamma^2}$。即使每个格独自接近某个分母不超过八的分数，仍须同一个分母对全部格有效。先有一条次数不超过八的关系时，(4) 还要求分子来自该关系的同一不可约分量。若另接受[可变二元型输入](erdos677-moving-degenerate.md) §§1–6，$H>C_2\log(kP)$ 时已有直线或光滑二次曲线，用 §5 可将分母范围改成 $d\le2$、误差改为 $O(\log(kP)/H)$，故 $\log(kP)\gg H D_2$。

这个检验主要针对中低高度。对 $H/k\to\infty$，[一致交数界](erdos677-four-jets.md)已给 $\max_z w_z=o(1)$，此时 $D_8=o(1)$，不能据此推出统一的固定次幂节省。

## 7. 为什么格行列式本身不能提供所需下界

上一轮[有理迹估计](erdos677-moving-degenerate.md)在外部前提下给出 $\log Y=o(k\log(kP))$。若在实际点上还能证明 $\log P=O(\log k+\log Y/k)$，就能排除 $\log Y\gg k\log k$ 的序列。以下说明为何仅用允许的周期比和格的几何形状无法做到。

固定任何 $k\ge5$ 和 $1\le A<B,\ (A,B)=1,\ AB\mid L_{k-1}$。让带端 $T\to\infty$，**不假定带内有候选**。对[二阶选行 §2](erdos677-bent-rows.md) 的格有
$$
 \lim_{T\to\infty}\frac{\log P}{\log T}=\frac43.                    \tag{6}
$$
格余体积为 $\asymp_{k,A,B}T^{-4}$。三个独立向量张成的平行体体积至少是余体积，故 $\lambda_3\gg_{k,A,B}T^{-4/3}$。

反向，若有某个 $0<\epsilon<1$ 和无界的 $T$ 满足 $\lambda_3\ge T^{-4/3+\epsilon}$，由[叉积估计](erdos677-curve-step.md) §1 的未舍入形式得到非零整数向量 $(Q,v,u)$，对固定的 $\xi=(B/A)^{1/k}$ 有
$$
 |Q|\ll T^{10/3-\epsilon},\quad
 |v-\xi Q|\ll T^{-2/3-\epsilon},\quad
 |u-\xi^2Q-(P_1/P_2)(v-\xi Q)|\ll T^{-8/3-\epsilon}.
$$
这里 $P_1,P_2$ 是格中的固定代数系数，$P_2\ne0$，隐常数允许依赖 $k,A,B$。这三个线性型的系数矩阵行列式为一，绝对值之积 $\ll T^{-3\epsilon}$。非零向量迫使最终 $Q\ne0$，由 $\xi$ 无理知 $|Q|\to\infty$。向量最大范数 $\ll T^{10/3}$，故乘积最终小于该范数的 $-\epsilon/2$ 次幂。应用 Schmidt 子空间定理的单实处乘积形式，可参见[本项目所用的子空间定理文献](erdos677-subspace-read.md#4-定量子空间定理的代入)。有无穷多个向量落在同一个真有理子空间。除以 $Q$ 取极限得 $(1,\xi,\xi^2)$ 在其中，与[方向次数至少三](erdos677-subspace-read.md)矛盾。这就得到 (6)。

因此即使取 $A=1,B=2$ 再逐个令 $k$ 增长，每个 $k$ 都可取任意大的 $T$ 使 $\log P\ge\log T$。不存在上述只靠周期整除和格而与 $k$ 无关的上界。此处先固定 $k$，没有把固定次数子空间定理的阈值当作关于 $k$ 的一致阈值。这些带无须有解，因而 (6) 没有否定在真实碰撞上加入额外条件后的下界。


## 8. 对真实区间的大格计数改进

固定 $\delta>0$，以下只要求 $M_m\mid M_n$。在 $H>C_\delta\log(2k)$ 时，
$$
 \boxed{\#\{z:g_z\ge m^\delta\}
 \ll_\delta 1+k/H+\sqrt k\,(\log(2k))^{O_\delta(1)}.}               \tag{7}
$$
这里计完整公因数，同样限制约化因子。若 $1/2<\delta$，可去掉最后一项。若排除了过大点和大格的直线或二次曲线，次数至少三时最后一项的 $\sqrt k$ 可改为 $k^{1/3}$，且无需直线项 $k/H$。

取 $\eta=1$，若 (1) 不成立则个数至多 $2/\delta^2$。否则 §2 的同一个分量含有全部这些格，因为曲线外公因数只有 $(2k)^{O_\delta(1)}$。次数 $d\ge2$ 时对 $F(-X,-Y)$ 使用 Bloom 和 Lichtman [The Bombieri–Pila determinant method，定理 1](https://arxiv.org/pdf/2312.12890#page=1) 的统一版本。实不可约性由绝对不可约性保证。该定理的阈值只依赖次数，给出 $k^{1/d}(\log(2k))^{O(d)}$ 个点，有限个小 $k$ 由放大常数处理。若 $\delta>1/2$，由 §4 只可能有一次或二次，二次又由 §5 的上界排除。

在直线情形取任一大格，写 $x_i:y_j=u:v$ 既约，$u>v\ge1$。其余在线的格按步长 $(u,v)$ 排列。[直线比例界](erdos677-multiscale.md#2-一张曲线上有多少个大格)给出
$$
 \lfloor k/2\rfloor\log(m+1)\le\log((k-1)!)+2uk\log4.
$$
因 $H>C_\delta\log(2k)$，可取 $C_\delta$ 足够大使 $u\gg H$，故至多 $1+O(k/H)$ 格。

这在固定阈值下把先前[分层估计](erdos677-multiscale.md)的非直线项从 $k^{2/3}$ 降到平方根乘对数幂。在阈值趋于零时仍应使用该文随阈值统一的界。§6 的 $d=2$ 参数族给 $\gg\sqrt k$ 个格，表明对只要求分离的非直线情形，不能把平方根换成更低的固定指数。该族没有验证单向整除，故不说明 (7) 对原题已最优。
