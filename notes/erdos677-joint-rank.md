# Erdős 677 的联合赋值秩、分段权重和真实区间上的局部相容性

2026-12-28。接[割与首个非零幂和](erdos677-cut-moments.md)。取整数 $k>0,\ n\ge0,\ m\ge n+k$，定义
$$
 x_i=m+i,\quad y_i=n+i,\quad M_u=\operatorname{lcm}_{i=1}^k(u+i),\quad
 P_u=\prod_{i=1}^k(u+i),\quad L_k=M_0,\quad H=\log m,\quad T=P_m/P_n.
$$
下标均在 $[k]=\{1,\ldots,k\}$。将左右各 $k$ 个数看成二部图的顶点。写
$$
 G=\gcd(M_m,M_n),\quad g_{ij}=\gcd(x_i,y_j),\quad
 U_{ij}=\frac{g_{ij}}{\gcd(g_{ij},L_k)},\quad
 \Omega=\prod_{ij}U_{ij}=G/L_k.
$$
最后一式见[格子分解](erdos677-packets.md)。下文 $W$ 指权重的一范数上界，和 $\Omega$ 不同。

* **必要条件。** §§1–4 只假设 $M_m\mid M_n$。在有限高度条件下，若任意有限列有符号权重能由前几阶幂和分开，相应乘积比的素数赋值矩阵便有秩下界。用差分可处理分段常数权重。次数和位置数随 $k$ 增长也可用，最终关系的整数指数无需预先设界。对区间型割还得到多个代价的联合下界。
* **构造与局限。** §§5–7 放开单向整除，固定任意 $k\ge3$、有限阶数 $h\ge1$ 和附加模数 $D\ge1$。同一对任意高的真实区间可以有预定的满支撑格子矩阵、预定的周期损耗、全部 $2k$ 项乘法独立、全部逐格 $h$ 阶检验通过，且 $0<M_m/M_n-1=n^{-2+o(1)}$。周期对覆盖每种可能出现在碰撞中的损耗比，矩阵的素数位置须与周期相容。全表大小条件失败，故这些例子不是原问题的反例。
* **证明边界。** 有限赋值秩、分段恢复、连通充分条件、单位方程、有限格点筛已用 Lean 核验。渐近选择、割的应用、连分数与同余构造的整体拼接是纸笔证明。详见 §8。原问题仍开放。

## 1. 先把相同总指数恢复成零和

定义
$$
 Z(u,v)=\frac{\prod_i x_i^{u_i}}{\prod_j y_j^{v_j}},\qquad
 C_r(u)=\sum_i u_i(-i)^r,\qquad \|u\|_1=\sum_i|u_i|.
$$
两组权重均为整数。假设 $n\ge2k$，$M_m\mid M_n$。由 [Packets.small_ratio](../LeanSmallProblems/Erdos677/Packets.lean)，$T=B/A$，$0<A<B$，$B\mid L_k\le4^k$。因此 $\log T\ge1/B\ge1/L_k$。

对自然数 $N,W$ 使用两个可检查的条件。其一为
$$
 4k^2 W(1/m+1/n)<1/L_k. \tag{1}
$$
其二为 [CutApply.height](../LeanSmallProblems/Erdos677/CutApply.lean)，即[前文 §2 式 (4)](erdos677-cut-moments.md)。明确地，对每个 $1\le r\le N$，将 $r/k$ 约成 $s/a$，令 $M_r'=1+4^r W k^r$、$T_x(r)=2W(k/x)^{r+1}$，要求 $a>\lfloor\log_2 k\rfloor$ 且
$$
 L_k^s (2M_r')^a
 \left[m^r r(T_m(r)+T_n(r))+12^r(4k/n)Wk^r\right]<1. \tag{2}
$$

若 $Z(u,v)=1$，$\sum u_i=\sum v_i=t$，$\|u\|_1,\|v\|_1\le W$，则
$$
 \boxed{\quad C_r(u)=C_r(v)=0\qquad (0\le r\le N).\quad} \tag{3}
$$
事实上，$ku-t\mathbf1,kv-t\mathbf1$ 各自零和，一范数各至多 $2kW$。它们的乘积比为 $T^{-t}$。消去对数的常数项并用 $\log(1+i/x)\le i/x$，得 $|t|\log T\le 2k^2 W(1/m+1/n)$。由 (1) 有 $t=0$。对原权重应用前文的零和定理得 (3)。已知 $t=0$ 时可省去 (1)。

**允许 $W$ 增长。** 对充分大的 $k$ 和 $N,W\ge1$，以下充分条件有绝对常数 $C$，
$$
 N\lfloor\log_2 k\rfloor<k,\qquad
 H\ge Ck\big(\log(2W)+N\log(2k)\big). \tag{4}
$$
由 $P_m/P_n\le 4^k$ 得 $m\le 4(n+k)$，在此范围内 $n\ge m/5$。用 $a\ge k/r,\ a\le k,\ s\le r$，(2) 前两个因子乘积的对数为 $O(k(\log(2W)+r\log(2k)))$，方括号的对数至多 $-H+O(\log(2W)+r\log(2k))$。这同时给出 (1)、(2)。

## 2. 从有限权重到任意大指数

选任意 $s\ge1$ 对整数列 $(f_j,g_j)$，定义
$$
 R_j=Z(f_j,g_j),\qquad K=\sum_{j=1}^s(\|f_j\|_1+\|g_j\|_1),
 \qquad A_{pj}=v_p(R_j).
$$
这里 $p$ 遍历全部素数，$A$ 为有符号整数矩阵。先假设每列两侧总指数相等。要求 $2(N+1)$ 行、$s$ 列的矩阵
$$
 \left(\begin{matrix}C_r(f_j)\\ C_r(g_j)\end{matrix}\right)_{0\le r\le N,\ 1\le j\le s}
$$
列满秩。等价地，同时消去所有这些幂和的整数线性组合只能为零，因为有理系数可以清分母。

令 $L\ge1$，取 $W\ge LK$，并假设 (1)、(2)。设 $r_A$ 为 $A$ 的有理秩，$\mathcal B$ 为任意一组构成行空间基的素数，$C_A=K\lfloor\log_2(m+k)\rfloor$。则
$$
 \boxed{(L+1)^s\le
 \prod_{p\in\mathcal B}\left(1+2L\sum_j|A_{pj}|\right)
 \le(1+2LC_A)^{r_A}.} \tag{5}
$$
特别地，若
$$
 (1+2LC_A)^{s-1}<(L+1)^s, \tag{6}
$$
则 $r_A=s$，任意整数指数的 $\prod R_j^{z_j}=1$ 都有 $z=0$。一个足够的选择是 $L=(2C_A+1)^s$，因为 $(1+2LC_A)^{s-1}\le L^{s-1}(2C_A+1)^{s-1}\le L^s$。

**证明。** 若 $Az=0$ 且所有 $|z_j|\le L$，令 $u=\sum z_j f_j$，$v=\sum z_j g_j$。逐素数分解得到 $Z(u,v)=1$。各自一范数至多 $LK$，总指数相等，由 (3) 得全部指定幂和为零，所以 $z=0$。再将 $\{0,\ldots,L\}^s$ 经 $\mathcal B$ 的行映射到整数向量。若两点像相同，则其差被全部行消去，且在刚才的界内，故两点相同。各坐标取值的绝对值至多 $L\sum_j|A_{pj}|$。逐行计数即得 (5)，最后用每个区间成员的素数指数至多 $\lfloor\log_2(m+k)\rfloor$。满秩后核为零，不再需要待检验指数有界。若矩阵含无限多行，证明仍只选有限个基行。没有把结论外推到无限支撑的列组合。

**只在合并后总指数相等。** 允许列本身不平衡，增添一行 $\partial_j=\sum_i f_j(i)-\sum_i g_j(i)$，$C_A$ 换成 $K(1+\lfloor\log_2(m+k)\rfloor)$。上述证明适用于增广矩阵。因此在 (6) 下，普通赋值秩至少 $s-1$，任何同时满足 $\sum_j z_j\partial_j=0$ 的乘法关系仍只有零解。没有从增广满秩直接推出原矩阵满秩。

## 3. 差分恢复与图上的全部关系

设 $u$ 在 $[k]$ 上只有至多 $N$ 处内部变化，即至多 $N$ 个 $2\le i\le k$ 满足 $u_i\ne u_{i-1}$。在两端补 $u_0=u_{k+1}=0$，令 $d_i=u_i-u_{i-1}$。若 $C_r(u)=0$ 对 $0\le r\le N$ 成立，则
$$
 \sum_{i=1}^{k+1}d_i(-i)^r
 =\sum_{i=1}^k u_i\big((-i)^r-(-i-1)^r\big)=0\quad (0\le r\le N+1).
$$
次数下降一阶，$r=0$ 时括号恒零。$d$ 至多有 $N+2$ 项非零，在支撑上插值即得 $d=0$，进而 $u=0$。这里允许一段包含任意多个位置。

**分段刚性。** 假设 $u,v$ 两侧各自至多有 $N$ 处内部变化，$\sum u_i=\sum v_i$，$Z(u,v)=1$。用它们实际出现的不同整数作标签，共 $s\le2N+2$ 个。每个标签取一列，两侧分别是该标签出现位置的指示函数。故 $K=2k$，任何列组合在两侧分别至多有 $N$ 处变化。由刚证的差分恢复，幂和矩阵列满秩，因为每个标签至少出现一次。取
$$
 C_A=2k(1+\lfloor\log_2(m+k)\rfloor),\qquad
 L=(2C_A+1)^{2N+2},\qquad W=2kL.
$$
若 (1)、(2) 满足，则 (6) 成立，§2 的增广结论应用于标签的真实整数值，推出 $u=v=0$。指数值本身没有进入高度条件。也可以用实际 $s$ 检查 (6)。

若 $k$ 充分大，$N\ge1$，取充分小的绝对常数 $c_0>0$，以下为统一的充分范围，
$$
 N\le c_0\min\left\{\frac{k}{\log(2k)},\frac{H}{k\log(2kH)}\right\}. \tag{7}
$$
因为 $\log(2W)=O(N\log(2kH))$，此时 (4) 成立。也可用 $N\le c_1 k/\log(2k)$ 及 $H\ge C_1 k N\log(2k)$，取足够小的 $c_1$ 和足够大的 $C_1$。在后一高度起点有 $\log(2kH)=O(\log k)$，再用 $H/\log(2kH)$ 单调递增。

**两类应用。**

1. 将两侧各分成 $q$ 个连续段，以任意顺序一一配对，要求配对的长度相等。若 $q-1\le N$，则这 $q$ 个段乘积比乘法独立。它们的积是 $T$，若另加 $T$，所有关系均为这一条的整数倍。也允许同一标签在多个分离的区间出现，只需总的变化次数和每个标签两侧总长度符合条件。
2. 任取边集 $E\subseteq [k]^2$，左右各至多涉及 $a$ 个顶点，$2a\le N< k$。考虑
   $$
     T^b\prod_{ij\in E}(x_i/y_j)^{z_{ij}}=1 .
   $$
   两侧指数为 $u_i=b+\sum_j z_{ij}$ 和 $v_j=b+\sum_i z_{ij}$，总和相等，在相应顶点外为常数，每个例外最多造成两次变化。故 $u=v=0$，由未使用位置得到 $b=0$，全部行和列和为零。反过来这些条件显然足够。选择生成森林，每条非树边同树路径组成偶环，减去适当倍数的交错正负环向量消掉这条边。最后在森林上依次删除叶子，一切系数都为零。因此整数关系恰由偶环生成。非孤立顶点数为 $v$、它们构成 $c$ 个连通分量时，边比值的秩为 $v-c$，加上 $T$ 后为 $v-c+1$。特别地，任意这样的森林和 $T$ 联合独立。四边形的两条对边之积等于另两条对边之积，说明不能忽略环。固定 $a$ 时，高度 $H\ge C_a k\log(2k)$ 足够。

## 4. 平衡割的联合代价

以下是一项直接针对原问题的纸笔应用。对任意 $I,J\subseteq[k]$，$0<|I|=|J|=t<k$，令
$$
 R(I,J)=\frac{\prod_{i\in I}x_i}{\prod_{j\in J}y_j},\qquad
 b(I,J)=\sum_{i,j}|\mathbf1_I(i)-\mathbf1_J(j)|\log U_{ij}.
$$
一个割与其互补视为相同。定义正有理数高度 $\mathcal H(a/b)=\log(ab)$，其中 $a,b$ 互素。设
$$
 D_0=M_n/M_m,\qquad \lambda=\log L_k,\qquad \delta=\log D_0.
$$
仍只需 $M_m\mid M_n$。在真实碰撞中 $\delta=0$。

**低层按素数幂相减。** 考察
$$
 \chi(I,J)=\max_{p^\ell\le k,\ \ell\ge1}
 \left|\#\{i\in I:p^\ell\mid x_i\}
 -\#\{j\in J:p^\ell\mid y_j\}\right|.
$$
这里 $p$ 为素数。若 $I,J$ 各为一个区间，长度相同，逐层计数只有向上或向下取整两种可能，所以 $\chi\le1$。若分别由 $a,a'$ 段组成，每段与长度除以模数的误差小于一，故 $\chi\le a+a'-1$。

令 $d_i=\gcd(x_i,L_k)$，$d'_j=\gcd(y_j,L_k)$。用[任意区间的缺额分解](erdos677-wide.md)得到
$$
 x_i=d_i\prod_j U_{ij},\qquad y_j=d'_j e_j\prod_i U_{ij},\qquad
 e_j=\frac{y_j}{\gcd(y_j,M_m)},\qquad \prod_j e_j=D_0 .
$$
最后一式因为超过 $M_m$ 的每个素数指数只在右侧一个位置出现。整表低层之比 $\prod d_i/\prod d'_j$ 的高度至多 $\lambda$，因为对每个 $p$ 的指数差绝对值至多 $\lfloor\log_p k\rfloor$。它等于 $TD_0$，故 $0\le\delta<\lambda$。对任意一对集合也有
$$
 \mathcal H(R(I,J))\le b(I,J)+\chi(I,J)\lambda+\delta,\qquad
 \mathcal H(T)\le\lambda+\delta. \tag{8}
$$
这一步正是与逐项计算 $\sum \log d_i+\sum\log d'_j$ 的区别。后者对一般集合可达 $O(k\log k)$ 的量级，匹配区间在 (8) 里只损失 $O(k)$。

**联合不等式。** 取 $d\ge1$ 个平衡割 $(I_\alpha,J_\alpha)$，允许重叠。要求拼接后的 $2k$ 维指示向量在模去全一向量后线性独立。记大小 $t_\alpha$、代价 $b_\alpha$、低层差异 $\chi_\alpha$。两侧各自把所有指示函数的变化位置取并集，设其大小均不超过 $N\ge1$。对所有 $0\ne z\in\mathbb Z^d$ 满足
$$
 \sum_\alpha z_\alpha t_\alpha=kc,\qquad c\in\mathbb Z,\qquad
 B=\sum_\alpha |z_\alpha|,
$$
当 (2) 对 $N,W=2kB$ 成立且 $n\ge2k$，有
$$
 \boxed{\ \sum_\alpha |z_\alpha|(b_\alpha+\chi_\alpha\lambda+\delta)
       +|c|(\lambda+\delta)\ \ge\
       2\log\!\frac{1}{E}-E,\qquad
 E=2k^2B(1/m+1/n).\ } \tag{9}
$$
证明时取 $u=\sum z_\alpha\mathbf1_{I_\alpha}-c\mathbf1$，$v=\sum z_\alpha\mathbf1_{J_\alpha}-c\mathbf1$。各自零和，$|c|\le B$，一范数至多 $2kB$。若 $Z=\prod R_\alpha^{z_\alpha}T^{-c}=1$，(3) 的零和版本及差分恢复给出 $u=v=0$，违反指示向量独立性。另一方面 $|\log Z|\le E$。写 $Z=a/b'$ 既约。由 $|a-b'|\ge1$ 和 $\max(a,b')=\exp((\mathcal H(Z)+|\log Z|)/2)$，得 $|\log Z|\ge1/\max(a,b')$，故 $\mathcal H(Z)\ge 2\log(1/E)-E$，再用 (8) 和三角不等式。

**同长与任意长度。** 设每个 $I_\alpha,J_\alpha$ 分别是一个区间，$k$ 充分大，$2d\lfloor\log_2 k\rfloor<k$，$H\ge Ckd\log(2k)$。此时可用 $N=2d$，以下所用 $B$ 均不超过 $dk$。任意两个不同的非平凡割模常数独立，因为若第二个指示向量是第一个的仿射函数，且两者都取到 $0,1$，那么只能相同或互补。

* 两个不同的同尺寸割取 $z=(1,-1),c=0$，得 $b_1+b_2\ge 2H-2(\lambda+\delta)-O(\log k)$。因此在 $H\ge C k\log(2k)$ 时，每种尺寸至多一个这样的割能有 $b\le H/2$。当 $t_1+t_2=k$ 时可用 $z=(1,1),c=1$，损耗至多为 $3(\lambda+\delta)+O(\log k)$。
* 一般令 $q=k/\gcd(k,t_1,\ldots,t_d)$，$L=\lfloor q^{1/d}\rfloor$。把 $\{0,\ldots,L\}^d$ 映到 $\sum t_\alpha z_\alpha\bmod k$，像至多有 $q$ 个元素。$(L+1)^d>q$，两点之差给出 (9) 中的非零 $z$ 且 $|z_\alpha|\le L$、$|c|\le dL$。从而
  $$
   \boxed{\quad
   \sum_{\alpha=1}^d b_\alpha\ \ge\
       \frac{2H-O(\log(2dk))}{\lfloor q^{1/d}\rfloor}
       -2d(\lambda+\delta).\quad} \tag{10}
  $$
  允许各坐标有不同上界 $L_\alpha$，只需 $\prod(L_\alpha+1)>q$，(2) 的 $W$ 随 $\sum L_\alpha$ 调整。此时 (9) 的左侧可换成 $\sum L_\alpha(b_\alpha+\chi_\alpha\lambda+\delta+(t_\alpha/k)(\lambda+\delta))$。因此既可以优化关系的大小，也可以优先压低高代价格的系数。
* 特别地，$d=2$ 时 $H\ge Ck^{3/2}$ 足以保证代价至多 $H/(4\sqrt k)$ 的这种割至多一个。$d=1$ 给出单割的 $k/\gcd(k,t)$ 版本。固定 $d$ 时，新界在 $H\ge C_d k^{1+1/d}$ 给出正的联合代价下界。对每个集合是有界多段之并的情形，使用对应的 $\chi$ 及实际变化位置数即可。前文对完全任意形状的割给出的 $C(k\log(2k))^{3/2}$ 高度结论仍有独立价值。
* 更具体地，有 $d+1$ 个配对的连续块时，取其中 $d$ 块作割。略去的块非空，故模常数后仍独立。若跨块边的总权为 $b$，则 $\sum b_\alpha\le 2b$。由 (10) 得整个分块的权重下界。

## 5. 哪些局部条件可以在同一对区间上实现

从这里起不假设单向整除。保留的量包括两个起点在周期内的剩余类、全部格子的高层素数幂、乘法秩和若干阶的格子读数。

**连通与秩。** 若存在 $p>k$ 使 $v_p(x_i)=v_p(y_j)>0$，则连边 $ij$。只要此图连通，全部 $2k$ 个整数乘法独立。因为同一素数在两段各只出现一次，$Z(u,v)=1$ 强迫每条边上 $u_i=v_j$。连通使全部指数为常数 $c$，继而 $T^c=1$ 和 $T>1$ 给出 $c=0$。这一步只要 $m>n$。与 §2 的幂和方法相比，这一条件依赖素数落在哪些具体位置，不需要高度。两种办法最终都在排除同一个整数核。

**周期的自由度。** 记 $F(u)=P_u/M_u$。对每个 $p\le k$，置 $\ell_p=\lfloor\log_p k\rfloor$。取任意 $i$ 使 $p^{\ell_p}\mid u+i$，则
$$
 v_p(F(u))=v_p((i-1)!(k-i)!). \tag{11}
$$
事实上，除去一个最高幂位置，剩余指数和等于
$\sum_{t=1}^{\ell_p}(\#\{r:p^t\mid u+r\}-1)$，因为更高层至多出现一次。对每个 $t\le\ell_p$，减去位置 $i$ 后只需计数 $p^t\mid r-i$。对 $p>k$ 损耗为零。故 $F(u)$ 仅由 $u\bmod L_k$ 决定。也可直接为每个小素数独立选取一个 $i_p$，再解 $u\equiv-i_p\bmod p^{\ell_p}$。这给出单个周期损耗的全部可能取值，两个起点的周期数据可分别指定。

**构造定理（纸笔）。** 任取 $k\ge3$、两个模 $L_k$ 的剩余类 $m_0,n_0$，只要求 $F_m=F(m_0)>F_n=F(n_0)$。记
$$
 B/A=F_m/F_n\ \text{既约},\qquad \xi=(B/A)^{1/k},\qquad c=(k+1)/2.
$$
逐层的计数差至多一，所以 $B\mid L_k$。由于 $B>1$ 且每个素数在 $B$ 中的指数小于 $k$，$\xi$ 是大于一的无理数。要求损耗顺序的理由是，若 $M_m=M_n$，则 $F_m/F_n=P_m/P_n>1$。这些选择覆盖每个可能出现在碰撞中的周期对。特别地，可将所有小素数放在同一格 $(1,2)$，此时 $F_m=(k-1)!$、$F_n=(k-2)!$、$B/A=k-1$。

选定 $h,D\ge1$。规定一张矩阵如下。

1. 取有限素数集 $\Sigma$，包含全部 $p\le k$ 和全部 $p\mid D$。每个 $p\in\Sigma$ 分给唯一一格 $(i_p,j_p)$。若 $p\le k$，要求 $m_0+i_p\equiv n_0+j_p\equiv0\bmod p^{\ell_p}$。若 $p>k$，位置任意并置 $\ell_p=0$。每格至少分到一个 $p>k$，可先取足够多的新素数。
2. 任选 $a_p>\ell_p$。预设 $u_{ij}=\prod_{(i_p,j_p)=(i,j)}p^{a_p-\ell_p}$，$\Omega=\prod_{ij}u_{ij}$。

则存在无界多对 $m\ge n+k$，同一对同时满足
$$
\begin{aligned}
 m&\equiv m_0,\quad n\equiv n_0\pmod {L_k},\quad F(m)=F_m,\quad F(n)=F_n,\\
 v_p(m+i_p)&=v_p(n+j_p)=a_p\quad(p\in\Sigma),\qquad U_{ij}=u_{ij}\quad(\text{全部格}),\\
 G&=L_k\Omega,\qquad D\Omega^h\mid\Delta_0,\qquad
 \Delta_0=|M_m-M_n|/G,\\
 0<m+c-\xi(n+c)&\asymp_{\rm data} n^{-1}(\log n/\log\log n)^2,\\
 0<M_m/M_n-1&\asymp_{\rm data} n^{-2}(\log n/\log\log n)^2 .
\end{aligned} \tag{12}
$$
下标 data 表示常数可依赖上述固定数据。由连通性，全部 $2k$ 项乘法独立。由[逐格精度公式 (3)](erdos677-peak-precision.md)，任意格子子集、任意逐格阶数 $0\le h_{ij}\le h$ 及模数 $t_{ij}\mid u_{ij}^{h_{ij}}$ 的截断检验同时通过。$D$ 还能吸收任何事先固定的有限个要求整除 $\Delta_0$ 的模数。没有主张通过任意依赖未知起点的模数、所有窗口的完整等式或全表大小约束。

## 6. 同一个起点对上的提升、实数逼近与筛法

### 6.1 先在每个指定素数上求单位解

对 $p\in\Sigma$ 固定 $i=i_p,\ j=j_p,\ a=a_p$，令
$$
 s_p=v_p(D)+h(a-\ell_p)\ge1,\qquad
 m+i=p^a u,\quad n+j=p^a v.
$$
要使 $u,v$ 为 $p$ 进单位，且
$$
 \frac{P_m}{p^a F_m}\equiv\frac{P_n}{p^a F_n}\pmod {p^{s_p}}. \tag{13}
$$
左边是
$$
 C_i u\prod_{r\ne i}\left(1+\frac{p^a}{r-i}u\right),
 \qquad C_i=\frac{\prod_{r\ne i}(r-i)}{F_m}.
$$
右侧类似。由 (11) 两边常数都是 $p$ 进单位，且 $p^a/(r-i)\in p\mathbb Z_{(p)}$，约去分母里的 $p$ 后可在 $\mathbb Z/p^{s_p}\mathbb Z$ 中计算。对 $p>k$ 上述性质直接成立。

在任意有限交换环中，若 $p$ 幂零，则对任意有限系数族，$f(x)=x\prod_r(1+p c_r x)$ 的差 $f(x)-f(y)=(x-y)(1+pt)$，后一因子是单位。因此映射单射、满射，单位目标有唯一单位原像。令 $v=1$，由此唯一求得 $u\bmod p^{s_p}$。这就固定了两起点模 $p^{a+s_p}$ 的剩余类，且两侧指定位置指数恰为 $a$。由 (11) 及剩余类，所用 $F_m,F_n$ 正是实际损耗，故 (13) 是实际最小公倍数除去 $p^a$ 后的同余。

取 $P=16k^2$。对 $p\le P$ 且 $p\notin\Sigma$，有 $p>k$，取 $m\equiv n\equiv0\bmod p$，没有成员被 $p$ 整除。用中国剩余定理合并成模 $Q$ 的一对剩余类，其中
$$
 Q=\prod_{p\in\Sigma}p^{a_p+s_p}
      \prod_{\substack{p\le P,\ p\notin\Sigma\\p\ {\rm prime}}}p
   =L_kD\Omega^{h+1}\prod_{\substack{p\le P,\ p\notin\Sigma\\p\ {\rm prime}}}p. \tag{14}
$$
只剩下避免任何 $p>P,\ p\nmid Q$ 同时整除某个 $x_i$ 和某个 $y_j$。不能仅靠已经指定的同余类推断没有这种素数。

### 6.2 行列式为一的格点方框

选 $\xi$ 的相邻连分数收敛分数 $a/q,b/r$，$0<r<q$，沿无穷多个 $q\to\infty$ 使
$$
 ar-bq=1,\qquad |a-\xi q|<1/q,\qquad |b-\xi r|<1/q .
$$
这是收敛分数的行列式交替和下一分母误差界。取
$$
 S=\left\lceil C_k\frac{\log q}{\log\log q}\right\rceil,\qquad C_k\ge100k^2,
 \qquad n_*=10QqS,\qquad m_*=\xi(n_*+c)-c+10QS/q.
$$
令 $A=\left(\begin{smallmatrix}a&b\\q&r\end{smallmatrix}\right)$。在逆坐标 $A^{-1}(m_*,n_*)^{\mathsf T}$ 中，对每个坐标向下取到对应模 $Q$ 的指定整数类，误差小于 $Q$。指定类由 §6.1 的剩余类乘 $A^{-1}$ 得到。正变换回去得 $(x,y)$，任取整数 $0\le i,j<S$ 置
$$
 m=x+Q(ai+bj),\qquad n=y+Q(qi+rj). \tag{15}
$$
每个逆坐标相对理想点的总改变量绝对值至多 $QS$，所以整个方框内都有
$$
 8QqS\le n\le12QqS,\qquad
 8QS/q\le m+c-\xi(n+c)\le12QS/q. \tag{16}
$$
特别地，高度足够大时 $m\ge n+k$。这个正偏移保证后面差值的符号。

对每个平移 $z=(w,t)\in[k]^2$，置
$$
 A_z=r(x+w)-b(y+t),\qquad B_z=a(y+t)-q(x+w).
$$
由行列式为一，
$$
 \gcd(m+w,n+t)=\gcd(A_z+Qi,B_z+Qj).
$$
右侧按绝对值取最大公因数。对固定 $k,\xi$，有
$$
 |A_z+Qi|=O_{k,\xi}(q+QS).
$$
事实上 $rm_*-bn_*=(r\xi-b)n_*+r((\xi-1)c+10QS/q)$，再加 $rw-bt$ 和逆坐标误差即可。固定 $Q$ 时，充分大的 $q$ 可取统一上界 $M=q^2$。

### 6.3 同时筛掉所有额外素数

下面的计数适用于任意有限平移族 $\mathcal T$，只要求 $Q>0,\ S\ge2,\ |A_z+Qi|\le M$。当
$$
 |\mathcal T|
 \left(\sum_{d=P+1}^S(\lfloor S/d\rfloor+1)^2+
 S(1+\lfloor\log_S M\rfloor)\right)<S^2 \tag{17}
$$
时，存在同一对 $0\le i,j<S$，使每个 $z\in\mathcal T$ 的两个坐标没有共同的 $p>P,\ p\nmid Q$。这里取 $M\ge1$。

* 固定一个平移，对 $P<p\le S$ 且 $p\nmid Q$，每一坐标各至多排除 $\lfloor S/p\rfloor+1$ 个下标。两者同时被整除的点数至多为该数的平方，求和可放宽到所有整数 $d$。
* 对 $p>S$，固定 $i$。第一坐标若为零，整行舍弃，至多发生一次。否则其绝对值至多 $M$，只含至多 $\lfloor\log_S M\rfloor$ 个不同的这种素数。每个与 $Q$ 互素的素数至多排掉一个 $j$。故这部分至多舍弃 $S(1+\lfloor\log_S M\rfloor)$ 个点。
* 对全部平移取并集，(17) 保证至少剩一个点。这个估计对平移随 $q$ 变化仍然有效。

在 (15) 中，第一项至多 $4S^2\sum_{d>P}d^{-2}\le 4S^2/P$。第二项除以 $S^2$ 至多 $(1+2\log q/\log S)/S$，趋于 $2/C_k$。乘上 $|\mathcal T|=k^2$ 后两项之和严格小于一。因此对任意充分大的所选 $q$，都能在方框中同时避开一切额外共同素因子。

### 6.4 验收

对 $p\in\Sigma$，超过 $\ell_p$ 的指数只可能在指定位置出现。其余共同素数已全数排除。于是 $U_{ij}=u_{ij}$，$G=L_k\Omega$。由 (13) 得 $p^{s_p}\mid \Delta_0$，合并给出 $D\Omega^h\mid\Delta_0$。对数估计只用 (16) 及中心展开
$$
 P_u=(u+c)^k(1+O_k((u+c)^{-2})),
$$
其中一次项因 $\sum(i-c)=0$ 消失。令 $\varepsilon=m+c-\xi(n+c)$，则
$$
 \frac{M_m}{M_n}
 =\left(1+\frac{\varepsilon}{\xi(n+c)}\right)^k(1+O_k(n^{-2})).
$$
主偏差为正，量级为 $q^{-2}$，而 $n^{-2}=o(q^{-2})$。固定 $Q$ 时 $S\asymp\log n/\log\log n$，(16) 给出 (12)。固定的 $G$ 最终违反 $P_m\le(k-1)!G$，并且 $M_m>M_n$，故这些区间不满足单向整除。

**可变矩阵。** 还可固定素数与格子的分配，只让幂次随 $q$ 增长。固定 $h,D$，给定 $\theta>0$，每格选一个大素数 $p_{ij}$，将该素数的高层指数取为
$$
 \max\left(1,\left\lfloor\frac{\theta\log q}{(h+1)k^2\log p_{ij}}\right\rfloor\right).
$$
其他指数固定。于是 $\Omega\asymp q^{\theta/(h+1)}$，各格的 $\log U_{ij}/\log\Omega\to1/k^2$，且由 (14) 有 $Q\asymp q^\theta$。在 (17) 中换成 $M=\lceil q^{2+\theta}\rceil$，取 $C_{k,\theta}\ge100k^2(2+\theta)$，其余估计不变。故存在同样通过所有上述整除检验的序列，满足
$$
 G=n^{\theta/((h+1)(1+\theta))+o(1)},\qquad
 M_m/M_n-1=n^{-2/(1+\theta)+o(1)}. \tag{18}
$$
当 $0<\theta<1$ 时，连未除以中心高度的绝对偏移也趋零。若要其他非负的格子对数比例，只需将 $1/k^2$ 换成总和为一的指定比例，零比例处仍保留至少一个固定大素数。对每个 $\theta$，$\log G/\log n$ 的极限小于 $1/(h+1)$，仍远低于真碰撞必需的 $k$。这里的上限描述这项构造，不是普遍不可能性定理。

## 7. 复盘、范围和文献

**有限与无限。** 可以先固定矩阵和周期类，对每个 $h$ 选择一对新的区间，令这些高度增长得足够快，使 $\log Q=o(\log n)$ 及 (12) 的偏差为 $n^{-2+o(1)}$。反过来，若同一对区间有 $\Omega>1$ 且对无界的 $h$ 通过 $\Omega^h\mid\Delta_0$，那么 $\Delta_0=0$。若 $\Omega=1$，此整除检验本身没有信息。有限交性质不足以得到一个固定的自然数起点对。

**两项继续推导。**

1. [固定素数与位置的一阶联合指数区域](erdos677-joint-region.md)给出带匹配构造的上界。记 $\eta$ 为中心相对误差的衰减指数，$\gamma$ 为固定素数集所承载的共同因子增长指数，$\beta$ 为其通过的一阶精度增长指数，$\beta_\tau$ 为其中同一有理线性型方向的部分。固定 $k$、周期类、素数与位置，有 $\eta+2\gamma+\beta\le2$ 以及 $\gamma+\beta_\tau\le1$。加上逐素数的非负和截断界，这些也是实现极限指数的充分条件。证明使用 Evertse–Ferretti 子空间定理。尤其在一阶全通过时 $\eta+3\gamma\le2$，改进了只用 (18) 作构造所达到的范围。对 $\eta<1/2$，方向分布确实不能总被三个总量替代。
2. [三点面积与变动素数](erdos677-joint-area.md)只要求同一乘积方程，直接比较三个或更多候选。同格重合的全部素数都能计入，还保留同一素数在三对之间的重数。严格凹性和曲率给出不能超过的实数上界。这里不需固定素数集，也不调用子空间定理。

**查重与复用。** 对本项目的旧结果，(11) 与 [Farhi–Kane 的周期分解及本库核对](erdos677-literature.md)一致。§2 的计数与 Mathlib 的 Siegel 引理使用相同的鸽巢原理，这里按实际行空间选择读数。原有[局部恢复构造](erdos677-local-block.md)处理单位块的有限轮数，本页则要控制同一对区间的所有格及实数比例。

* Michel Laurent、Arnaldo Nogueira 的 [Inhomogeneous approximation with coprime integers and lattice orbits](https://arxiv.org/abs/1110.5467) 研究带互素要求的非齐次逼近。Alan Haynes 的 [Inhomogeneous approximation by coprime integers，v1 定理 1](https://arxiv.org/abs/1202.5986) 给单对互素整数的误差 $\exp(c\sqrt{\log |n|})/|n|$，$c>2\sqrt{\log 2}$。这里要求同一组坐标满足多组平移后的指定公因数，不能直接逐个调用单对定理。
* Daniel Berend、Rishi Kumar、Andrew Pollington 的 [Simultaneous Visibility in the Integer Lattice，v1 定理 1.1](https://arxiv.org/abs/2406.08197) 对固定有限点集的可见格点数给出盒中上界。本页逆坐标的平移随收敛分数或格基改变，且需要存在性，故补了 (17) 的初等下界。
* J.-H. Evertse、R. G. Ferretti 的 [A further improvement of the quantitative Subspace Theorem，v1 推论 3.2](https://arxiv.org/pdf/1008.2340v1#page=14) 同时用于指数区域的必要性和构造中对格基的控制。详细代入见上述专题 §2、§4。本轮使用 AlphaXiv 核对预印本正文，Exa 配额不足。这是针对性查重，不构成首创性判断。

**下一步。** 真碰撞需要 $P_m\le(k-1)!G$。在 (12)、(18) 中，全部乘法独立、全部指定精度和稠密格子可以并存，却离这条下界很远。因此降低继续单独抬高秩或重复有限阶检验的优先级。对一对未知起点，可具体尝试将三点的切线整除改用于一个真实点和曲线恒有的格点 $(-i,-j)$。任意两个这样的格点与真实点给出的二倍面积为一次式，两格的互素因子乘积整除它。但直接把这些两格估计相乘，只能给每格约 $m^{1/2}$ 的几何平均上界，离需要的约 $m^{1/k}$ 仍有距离。须让一个低次式同时在更多指定格上有足够大的消失阶，并证明它在真实点上不消失。应先对照[格子投影的次数与重数限制](erdos677-cell-projection.md)，避免重复已有的次数损耗。对固定次数，优先用本地幂和与高度估计。只有需要随 $k$ 一致的低次多项式非消失且满足[外部估计接口](erdos677-jacobian-bridge.md)时，再考虑 OpenAI 的雅可比估计。当前没有从上述结论推出所有可能矩阵都失败。

## 8. Lean 核验

| 模块 | 已核验的内容 |
|---|---|
| [JointBox](../LeanSmallProblems/Erdos677/JointBox.lean) | 有限列、任意行指标，按行空间计数，满秩和整数核 |
| [JointInitial](../LeanSmallProblems/Erdos677/JointInitial.lean) | 由相同总指数恢复零和及前缀幂和 |
| [JointPrime](../LeanSmallProblems/Erdos677/JointPrime.lean)、[JointRead](../LeanSmallProblems/Erdos677/JointRead.lean) | 真实赋值的大小、线性组合、恢复对数、有理乘积的整数幂关系 |
| [JointRank](../LeanSmallProblems/Erdos677/JointRank.lean)、[JointDegree](../LeanSmallProblems/Erdos677/JointDegree.lean) | 平衡列的秩和乘法独立，合并后才平衡的增广版本 |
| [JointJump](../LeanSmallProblems/Erdos677/JointJump.lean)、[JointPartition](../LeanSmallProblems/Erdos677/JointPartition.lean)、[JointProfile](../LeanSmallProblems/Erdos677/JointProfile.lean) | 差分恢复，双侧标号，实际整数值和稀疏扰动的有限刚性 |
| [JointGraph](../LeanSmallProblems/Erdos677/JointGraph.lean) | 大素数同指数连通条件推出全体乘法独立 |
| [JointSieve](../LeanSmallProblems/Erdos677/JointSieve.lean)、[JointAvoid](../LeanSmallProblems/Erdos677/JointAvoid.lean) | 逐行计数及 (17) 下的全部平移同时避开 |
| [JointLattice](../LeanSmallProblems/Erdos677/JointLattice.lean)、[JointCoset](../LeanSmallProblems/Erdos677/JointCoset.lean) | 行列式为一的基配合固定步长，任意正行列式的格陪集 |
| [JointUnit](../LeanSmallProblems/Erdos677/JointUnit.lean)、[JointLinear](../LeanSmallProblems/Erdos677/JointLinear.lean) | 幂零参数下单位目标的唯一解，乘积的一阶整除与格内移动 |
| [JointArea](../LeanSmallProblems/Erdos677/JointArea.lean) | 三点接触条件下的联合整除，由凸性输入得到三差乘积界 |

对新增 17 个模块和更新的 [All](../LeanSmallProblems/Erdos677/All.lean) 运行 Lean MCP 的 `lean_diagnostic_messages`，结果完整、成功、诊断为空。独立运行 `lake build LeanSmallProblems.Erdos677.All` 成功。新增 86 条公开定理逐条执行 `#print axioms`，所用公理均在 propext、Classical.choice、Quot.sound 中。MCP 客户端在返回完整结果后，清理子进程时另有 Python 事件循环已关闭的提示。原题文件第 64 行的开放定理仍有原占位，未用于上述证明。未运行数值枚举。

(4)、(7) 的渐近选参、森林和环关系的图论消元、§4 的割估计、§5–6 构造的整体证明及两个后续专题的整体定理仍是纸笔。Lean 的有限条件不依赖子空间定理。
