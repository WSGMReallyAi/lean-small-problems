# Erdős 677 在固定素数集上的一阶联合指数区域

2026-12-28。承接[联合赋值秩 §5–6](erdos677-joint-rank.md)。这里同时问三个量能有多大。第一是实数方向的逼近精度，第二是格子能装下多少共同素数幂，第三是实际差值在这些素数上又能多出多少精度。

下文给出**固定 $k$、固定有限素数与位置时的渐近充要条件**。证明用到 Evertse–Ferretti 子空间定理和二维格基约化。有限同余与筛法已有本地 Lean 证明，完整渐近结论为纸笔。没有使用 OpenAI 的外部雅可比估计，也不声称已证明原猜想。

## 1. 数据与结论

沿用前文的 $M_u,P_u,F(u)=P_u/M_u,L_k,G=\gcd(M_m,M_n)$，$\Delta_0=|M_m-M_n|/G$。固定 $k\ge3$，两个模 $L_k$ 的剩余类，记相应损耗 $F_m>F_n$，$\xi=(F_m/F_n)^{1/k}>1$ 是代数无理数，$c=(k+1)/2$。

固定有限素数集 $\Sigma$，包含所有 $p\le k$。每个 $p\in\Sigma$ 指定位置 $(i_p,j_p)$，并记 $\ell_p=\lfloor\log_p k\rfloor$。对小素数，要求指定位置与起点剩余类相容，即 $m+i_p,n+j_p$ 在指定类上都是 $p^{\ell_p}$ 的倍数。可以要求每格都有一个大素数，也可允许有空格。另取任意固定 $D\ge1$，素因子全在 $\Sigma$ 中。

考虑真实区间 $n\to\infty,\ m\ge n+k$，要求起点在指定类中，$m/n\to\xi$，以及
$$
 v_p(m+i_p)=v_p(n+j_p)=a_p>\ell_p\quad(p\in\Sigma).
$$
此时 $v_p(G)=a_p$。允许 $a_p$ 随区间变化。定义
$$
 e_\infty=\left|\frac{m+c}{\xi(n+c)}-1\right|,\qquad
 b_p'=\min\{a_p-\ell_p,v_p(\Delta_0)\},\qquad v_p(0)=+\infty .
$$
这里截断到该格子因子的第一幂。这正是[逐格检验](erdos677-peak-precision.md)在该素数处能通过的一阶最大子模数的指数。采用下列极限，若有必要先取收敛子列，
$$
 \eta=\lim\frac{-\log e_\infty}{\log n},\quad
 \gamma_p=\lim\frac{(a_p-\ell_p)\log p}{\log n},\quad
 \beta_p=\lim\frac{b_p'\log p}{\log n}.
$$

每个素数还有一条固定有理线性型。令
$$
 A_p=F_n\prod_{r\ne i_p}(r-i_p),\qquad
 B_p=F_m\prod_{r\ne j_p}(r-j_p),\qquad
 L_p(X,Y)=A_p X-B_p Y .
$$
两个线性型若相差非零有理倍数，就归于同一类 $\tau$。定义
$$
 \gamma=\sum_{p\in\Sigma}\gamma_p,\qquad
 \beta=\sum_{p\in\Sigma}\beta_p,\qquad
 \beta_\tau=\sum_{p:\,[L_p]=\tau}\beta_p .
$$

**定理。** 能够由同一列真实区间实现的指数向量恰好满足
$$
 \boxed{\quad \eta\ge0,\quad 0\le\beta_p\le\gamma_p,\quad
 \eta+2\gamma+\beta\le2,\quad
 \gamma+\beta_\tau\le1\quad(\text{每个方向类 }\tau).\quad} \tag{1}
$$
必要性允许还有其他共同素数。充分性可同时保证以下更强条件。

* $\Sigma$ 以外完全没有共同素因子。每个 $p\in\Sigma$ 只在指定格产生高层因子 $p^{a_p-\ell_p}$，故 $G=\prod_{p\in\Sigma}p^{a_p}$。若每格预留大素数，则前文的全部 $2k$ 项乘法独立也成立。
* $M_m>M_n$，并且 $M_m/M_n-1=n^{-\eta+o(1)}\to0$。若 $\eta=0$，此处仍要求差值趋零，只是没有固定的幂次速度。
* 可使 $v_p(\Delta_0)=v_p(D)+b_p$，其中 $1\le b_p\le a_p-\ell_p$ 且 $b_p\log p/\log n\to\beta_p$。若 $\beta_p=\gamma_p$，可直接取 $b_p=a_p-\ell_p$。因此 $\beta=\gamma$ 时可让一阶全表检验精确通过，另有 $D\Omega\mid\Delta_0$，其中 $\Omega=G/L_k$。

**两个边界。** 若 $\beta=\gamma$，则 $\eta+3\gamma\le2$。当 $\eta\ge1/2$ 时，这已保证 $2\gamma\le1$，所有方向条件自动满足。若 $\eta<1/2$，把全部正质量放在同一方向上会额外强迫 $\gamma\le1/2$。将质量均分给两个不同方向时，$\beta_\tau\le\gamma/2$，仅由总量条件即可。因而只保留三个总量会丢掉信息。若 $\beta=0$，则只剩 $\eta+2\gamma\le2$。

## 2. 外部工具与必要性

用 J.-H. Evertse 和 R. G. Ferretti 的 [A further improvement of the quantitative Subspace Theorem，v1，§3，式 (3.11) 与推论 3.2](https://arxiv.org/pdf/1008.2340v1#page=14)。只需下述定性形式。对固定有限处集 $S$ 含无穷处，维数 $d\ge2$，每处取 $d$ 个固定的线性独立代数系数线性型 $L_{v,j}$。对任意 $\epsilon>0$，满足
$$
 0\ne x\in\mathbb Z^d,\qquad
 \prod_{v\in S}\prod_j |L_{v,j}(x)|_v\le\|x\|_\infty^{-\epsilon} \tag{2}
$$
的向量被有限个真有理线性子空间覆盖，标准化为 $|p|_p=1/p$。

为核对与原文的接口，先将 $x$ 除去整数内容。整数倍 $g$ 在 $S$ 上的绝对值乘积至少一，所以 (2) 对本原向量仍成立。此时射影高度就是无穷范数，在每个有限处坐标最大范数为一。向量有理，原文的伽罗瓦作用固定它。除以高度的 $d$ 次方后即得到 (3.11) 所需的指数，固定行列式因子可缩小 $\epsilon$ 吸收。矮的本原点只给出有限条有理直线。下文也使用形如 $X^{-\epsilon}$ 的右端，只要 $\|x\|_\infty$ 被 $X$ 的固定次幂控制即可。

**总量不等式。** 记 $X_p=m+i_p,\ Y_p=n+j_p$。对 $p\in\Sigma$，
$$
 F_nP_m-F_mP_n=F_m F_n(M_m-M_n)
   \equiv L_p(X_p,Y_p)\pmod {p^{2a_p}}. \tag{3}
$$
因为乘积在指定因子处展开后其余项含 $X_p^2$ 或 $Y_p^2$。故 $v_p(L_p(X_p,Y_p))\ge a_p+b_p'$。取向量 $(m,n,1)$，在无穷处取
$$
 X-\xi Y+(1-\xi)cZ,\qquad Y,\qquad Z,
$$
在 $p$ 处取
$$
 X+i_p Z,\qquad L_p(X+i_p Z,Y+j_p Z),\qquad Z .
$$
每组线性独立。三型的无穷处乘积为 $n^{2-\eta+o(1)}$，全部有限处相乘至多为 $n^{-2\gamma-\beta+o(1)}$。若违反第一条总量上界，(2) 使无穷多向量落在同一真有理子空间，即有非平凡有理等式 $a m+b n+d=0$ 沿子列成立。除以 $n$ 取极限与 $\xi$ 无理矛盾。若 $-\log e_\infty/\log n$ 沿子列趋正无穷，同一论证也排除这种情形。

**方向不等式。** 任选一类 $\tau$ 的本原整数线性型 $L$，令 $z=L(m,n)$。因为斜率有理，$|z|\asymp n$。对 $p\in\Sigma$，
$$
 v_p(z+L(i_p,j_p))\ \ge\
 a_p+\mathbf1_{[L_p]=\tau}\,b_p'-O(1).
$$
所有 $p$ 都给出 $a_p$，同类素数由 (3) 再多给出 $b_p'$，其中固定有理倍数只影响常数。对 $(z,1)$ 用 (2)，无穷处取两个坐标，在 $p$ 处取 $X+L(i_p,j_p)Y,\ Y$。乘积至多为 $n^{1-\gamma-\beta_\tau+o(1)}$。若 $\gamma+\beta_\tau>1$，则 $z$ 仅取有限多个值，与 $|z|\asymp n$ 矛盾。此处同类的各素数可以有不同平移常数。

## 3. 格陪集与行列式

先证明严格范围 $0<\eta<2$、$2\gamma+\beta+\eta<2$、$\gamma+\beta_\tau<1$ 下的充分性。用 $X\to\infty$ 作目标高度，取
$$
 a_p=\ell_p+\max(1,\lfloor\gamma_p\log X/\log p\rfloor),\quad
 b_p=\max(1,\lfloor\beta_p\log X/\log p\rfloor),\quad
 t_p=b_p+v_p(D).
$$
于是 $1\le b_p\le a_p-\ell_p$。可把 $a_p,b_p$ 改成任何具有相同极限且满足这两个不等式的整数。

先照[前文 §6.1](erdos677-joint-rank.md)提升。差别是右侧的归一化单位目标加上 $p^{t_p}$，模数用 $p^{t_p+1}$。目标仍是单位，包括 $p=2$。所得基点 $(m_*,n_*)$ 满足两侧指定位置的指数恰为 $a_p$，并且
$$
 (M_{m_*}-M_{n_*})/p^{a_p}\equiv p^{t_p}\pmod {p^{t_p+1}} .
$$
对 $p\le P=16k^2$ 且 $p\notin\Sigma$，照旧固定两个起点为 $0\bmod p$。用中国剩余定理取正基点。

置 $f_p=v_p(F_m F_n)$，$w_p=f_p+a_p+t_p+1$，选固定 $C_p=f_p+v_p(D)+2$。允许在基点上加格 $\Lambda\subseteq\mathbb Z^2$ 中的任意向量 $(u,v)$，条件为
$$
 p^{a_p+C_p}\mid u,v,\qquad p^{w_p}\mid L_p(u,v)\quad(p\in\Sigma). \tag{4}
$$
另对已固定为零的素数要求 $p\mid u,v$。指定的 $a_p$、周期类都保持。对多项式 $F_nP_m-F_mP_n$，移动的差与 $L_p(u,v)$ 模 $p^{w_p}$ 相同，因为其余项都含 $(m_*+i_p)u,u^2,(n_*+j_p)v,v^2$ 中至少一个，且 $2a_p+C_p\ge w_p$。这正是 [JointLinear.move](../LeanSmallProblems/Erdos677/JointLinear.lean) 的内容。因此所有正起点都保持 $v_p(\Delta_0)=t_p$。基点之外是否还有共同素因子不影响这一局部结论。

设 $J=2\gamma+\beta$。由[前文 §5 的周期公式 (11)](erdos677-joint-rank.md)，$v_p(A_p)=v_p(B_p)=f_p$。先对两坐标提出 $p^{a_p+C_p}$，剩余一条线性同余的本原系数至少有一个是单位，故局部指数为
$$
 p^{2(a_p+C_p)+\max(0,w_p-a_p-C_p-f_p)}=p^{2a_p+b_p+O(1)}.
$$
不同素数条件由中国剩余定理相乘。故
$$
 Q=[\mathbb Z^2:\Lambda]=X^{J+o(1)}, \tag{5}
$$
且 $Q$ 的素因子都在 $\Sigma\cup\{p:p\le P\}$ 中。

## 4. 两个独立的小移动

在 $\mathbb R^2$ 中作线性变换
$$
 \mathcal A(u,v)=((u-\xi v)/X^{1-\eta},v/X).
$$
由 (5)，变换后格的行列式为 $X^{-\omega+o(1)}$，其中 $\omega=2-\eta-J>0$。目标是给出 $\Lambda$ 的一组基，使两向量在变换后长度都小于 $X^{-\rho}$，其中 $\rho>0$ 与 $X$ 无关。

取变换后欧氏长度最短的非零格向量，记原向量为 $(u,v)$，变换后长度为 $\lambda_1$。它在格中本原，故可扩成一组基。第二向量减去第一向量的适当整数倍后，沿第一向量的投影长度至多为 $\lambda_1/2$。记其变换后长度为 $\lambda_2$。由 $\lambda_2\ge\lambda_1$，夹角正弦至少 $\sqrt3/2$，故
$$
 \lambda_1\lambda_2\le (2/\sqrt3)X^{-\omega+o(1)}. \tag{6}
$$
这也直接给出 $\lambda_1\ll X^{-\omega/2+o(1)}$。这里不需要高维的逐次极小值定理。

取 $\epsilon=\omega/8$。若 $\lambda_1\ge X^{-\omega/2-\epsilon}$，则由 (6) 有 $\lambda_2\ll X^{-\omega/2+\epsilon+o(1)}$。否则对 $(u,v)$ 用 §2 的 (2)，在无穷处取 $u-\xi v,v$，在每个 $p\in\Sigma$ 取 $u,L_p(u,v)$。乘积至多为
$$
 \lambda_1^2 X^{2-\eta}\prod_{p\in\Sigma}p^{-a_p-C_p-w_p}
 \le X^{-2\epsilon+o(1)} .
$$
$\|(u,v)\|_\infty=O(X)$，所以这种异常短向量只落在有限条固定有理直线上。

在其中一条直线上写 $(u,v)=t(u_0,v_0)$，其中 $(u_0,v_0)$ 为本原整数向量。若有 $L_p(u_0,v_0)=0$，所有这样的 $p$ 恰构成一个方向类 $\tau$。若没有，以下取 $\beta_\tau=0$。由 (4) 及原向量互素知，所有素数都要求 $v_p(t)\ge a_p+C_p$，在 $L_p(u_0,v_0)\ne0$ 处还要求 $v_p(t)\ge a_p+b_p-O(1)$。合并得
$$
 |t|\ge X^{\gamma+\beta-\beta_\tau+o(1)} .
$$
因为 $u_0-\xi v_0\ne0$，故 $\lambda_1\gg |t|X^{-1+\eta}$。由 (6) 化简得
$$
 \lambda_2\ll X^{\gamma+\beta_\tau-1+o(1)}.
$$
这解释了方向不等式在充分性中再次出现的原因。每一类的指数都严格小于零，且例外直线只有有限条，所以总能取固定的 $\rho>0$。子空间定理没有在此给出起始高度的有效数值。

## 5. 在格陪集中找到精确的共同因子表

令上述基按正定向组成整数矩阵
$B=\left(\begin{smallmatrix}a&b\\d&e\end{smallmatrix}\right)$，$\det B=Q$。取理想点
$$
 n^\circ=X,\qquad m^\circ=\xi(X+c)-c+X^{1-\eta}.
$$
将理想点减去格陪集基点后用 $B^{-1}$ 表示，坐标向下取整，正变换并加回基点得到陪集中的 $(x,y)$。令 $S=\lceil(\log X)^2\rceil$，考虑整个方框
$$
 (m,n)=(x,y)+B(i,j)^{\mathsf T},\qquad 0\le i,j<S .
$$
在变换 $\mathcal A$ 下，到理想点的距离至多 $2(S+1)X^{-\rho}=o(1)$。所以所有点均满足
$$
 n=(1+o(1))X,\qquad m+c-\xi(n+c)=(1+o(1))X^{1-\eta}.
$$
这给出要求的实数指数和正确的偏移符号，并保证 $m\ge n+k$。由 $0<\eta<2$ 和中心展开 $P_m=(m+c)^k(1+O_k(m^{-2}))$，
$$
 M_m/M_n-1=(k/\xi+o(1))X^{-\eta}.
$$

对每个平移 $(w,t)\in[k]^2$，左乘伴随矩阵，两个坐标变为
$$
 e(x+w)-b(y+t)+Qi,\qquad a(y+t)-d(x+w)+Qj .
$$
若原坐标同被一个素数整除，那么新坐标也同被该素数整除。基向量坐标和 $x,y$ 都是 $O(X)$，而 $Q\le X^{2+o(1)}$，所以第一坐标绝对值至多 $M=\lceil X^4\rceil$。取 $P=16k^2$，由[前文 (17)](erdos677-joint-rank.md) 的估计，禁点比例至多
$$
 k^2\left(4/P+(1+\log_S M)/S\right)<1
$$
对充分大的 $X$ 成立。因此 [JointCoset.simultaneous](../LeanSmallProblems/Erdos677/JointCoset.lean) 同时排除所有 $p>P$ 且 $p\nmid Q$ 的额外共同素因子。余下素数已由陪集条件处理。这样得到一个真实起点对，所有局部目标在该对上同时实现。

**边界。** 对任意满足 (1) 的点，将给定目标向量与 $(\eta,\gamma_p,\beta_p)=(1,0,0)$ 作凸组合，让给定目标的权重从下方趋于一。每个组合都在严格范围内，逐次取高度更大的一个实现，使全部指数误差、起点比例误差都小于 $1/j$，并令 $0<M_m/M_n-1<1/j$。由于指标集固定有限，所得对角序列同时达到全部目标。原来的等式 $\beta_p=\gamma_p$ 在组合下保持，整数选择也一直可取 $b_p=a_p-\ell_p$。这完成 (1) 的充分性。

## 6. 对原问题的作用和限制

* 取任意固定有限的素数集合，若 $m/n\to\xi$ 且 $e_\infty\le n^{-2+o(1)}$，那么这些素数承载的高层共同因子乘积至多为 $n^{o(1)}$。必要性证明不依赖 $\Sigma$ 包含所有小素数。即使两侧实际指数不同，也可在 (3) 中取较小的指数。对任何固定素数，若最高共同指数不超过 $\ell_p$，直接计入 $O(1)$。否则两处最高幂各有唯一位置，取子列固定这些位置即可。故结论也适用于任意预先固定的素数族中的有限子集。
* 真碰撞有 $P_m/P_n=F_m/F_n$。由中心展开可知 $e_\infty=O_k(n^{-2})$。另一方面 $\log G=k\log n+O_k(1)$。所以在任何假想的固定 $k$ 无界碰撞族中，任意固定素数集之外都要承载 $k\log n-o(\log n)$ 的共同因子对数。这里不主张固定 $k$ 真有这样的无界族，也没有从渐近陈述排除有限高度的一对起点。
* 固定 $k$ 与固定素数集至关重要。(2) 的处集、线性型、例外子空间和高度阈值可以依赖这些数据。逐个更换素数并不能控制随起点变化的全部素数的和。相比[外部雅可比估计的有界次数接口](erdos677-jacobian-bridge.md)，这里的优势是固定处上能得到完整的一阶渐近像，代价是没有对变动素数集的一致性。
* 一阶以外仍存在不同的条件。若 $v_p(\Delta_0)>a_p-\ell_p$，(3) 不能直接保留全部额外精度。§3 构造能精确指定到一阶再加固定常数。[前文 §6](erdos677-joint-rank.md) 的另一构造支持任意固定阶数，未证明任意高阶联合区域的必要与充分边界重合。
* 本文 (1) 的条件是对极限指数的刻画。不能据此声称指定任意有限 $m,n$、每个素数的精确整数指数或目标起点高度都可实现。没有计算子空间定理的例外集合。上述外部定理和整体渐近证明尚未在本项目中形式化。
