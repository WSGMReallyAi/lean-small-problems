# Erdős 677 任意指标族、列集与统一指数

后续见[结式与有效列数的 Lean 进展](erdos677-carry.md)。已接通多项式恒等式、结式与幂界的推理，普遍构造仍未完成。

延续[中心行两因子界](erdos677-row-failure.md)。先固定同一个正整数 $x$，让指标集、因子和放置位置变化。之后取 $x=m+i$，研究 Erdős 677 中最小公倍数相等的必要条件。所有上界都针对同一对区间，不能为不同因子分别调整起点。

## 1. 任意指标集的精确取值定理（Lean）

给定任意集合 $I$、位置值 $y_a\in\mathbb N$ 和正整数 $x$。允许位置重复。要求

$$
u_a\mid x,\qquad u_a\mid y_a,\qquad
\gcd(u_a,u_b)=1\quad(a\ne b).
$$

即使 $I$ 不可数，$S=\{a:u_a\ne1\}$ 也满足 $|S|\le\omega(x)$，其中 $\omega$ 计不同素因子。因为给每个非平凡因子选一个素因子，得到到 $x$ 的素因子集的单射。所有包含 $S$ 的有限子集上的乘积都等于 $U=\prod_{a\in S}u_a$。因而不涉及无限乘积的收敛约定。

**精确结论。** 给定自然数 $d$，存在这样一族因子且 $U=d$ 当且仅当

$$
d\mid x,\qquad \forall p\mid d\ \text{素数},\quad
\exists a\in I,\quad p^{v_p(d)}\mid y_a .
$$

必要性由互素性得到。充分性也给出构造。每个素数的完整幂任选一个可容纳它的位置，把分配到同一位置的所有幂相乘，空乘积取 1。即使几个素数只能选同一位置也不冲突。$I$ 为空时仅能取 $d=1$。这证明了整族的同时实现。

若允许使用的实际成员组成有限集合 $J$，定义

$$
K_x(J)=\operatorname{lcm}_{y\in J}\gcd(x,y),\qquad K_x(\varnothing)=1.
$$

当各列都可用时，全部可实现乘积恰是 $K_x(J)$ 的所有因子，最大值也能达到。允许同一列拆成任意多个位置不改变乘积范围。这个压缩针对乘积是无损的，但不能从 $K_x(J)$ 恢复具体位置分配或每格是否通过同余。固定列集时，给定 $d$ 的不同分配也可用上述逐素数选择来描述。

见 [Erdos677/Factors.lean](../LeanSmallProblems/Erdos677/Factors.lean) 的 Fits.finite、Fits.stable、Fits.support_bound、range_iff、capacity_iff 和 Fits.capacity。

## 2. 两列与全部列（Lean）

记 $P_a=\prod_{j=1}^k(a+j)$，$M_a=\operatorname{lcm}_{1\le j\le k}(a+j)$，$L=\operatorname{lcm}(1,\ldots,k)$。取 $k\ge2$，$m\ge n+k$，$x=m+i,\ 1\le i\le k$，$Y=(n,n+k]\cap\mathbb N$。

* 只要 $x\mid M_n$，便有 $K_x(Y)=x$。整行可以实现 $x$ 的每个因子，包括 $x$ 本身。只要求单行整除时，这个现象可发生在任意高处。例如 $k=2$，取任意奇数 $a\ge3$、$m=2a-1,n=a-1,x=2a$。两列 $a,a+1$ 分别承接 $a,2$，乘积正好为 $x$。这个构造没有假设整段最小公倍数相等。
* 若 $M_m=M_n$，$k$ 为奇数且 $i=(k+1)/2$，则对任意 $a,b\in Y$，有 $K_x(\{a,b\})^6\le 50L^{23}x^5$。把容量本身实现为两因子，再用 Central.pair。因此上轮的指数 $5/6$ 适用于分配到这两列的任意指标族。若 $x\le R K_x(\{a,b\})$，则 $x\le 50L^{23} R^6$，容许其余列仍有贡献。
* 对任意 $J$ 和正整数 $s$，$K_x(J)^s\mid N$ 当且仅当所有 $\gcd(x,y)^s\mid N$。用容量的互素实现即可证明。在单行内合并高阶整除时，连小素数幂也无须丢弃。

见 Factors.pair_capacity、Fits.two 和 [Erdos677/Capacity.lean](../LeanSmallProblems/Erdos677/Capacity.lean) 中的 full_iff、two_remainder、power_iff。

## 3. 任意列数的统一幂界（纸笔推导，部分环节已形式化）

以下假设 $M_m=M_n$。任意选定整数 $h\ge1$，记 $s=kh$。存在只依赖于 $k,h$ 的显式 $B,R_0$，使得只要 $m>R_0$，**所有行、所有列集 $J\subseteq Y$ 同时满足**

$$
\boxed{
 K_x(J)^{kh}\le B x^{h|J|+k-1},\qquad
 x^{h|J|}\le B x^{k-1}K_x(J)^{kh}.
} \tag{1}
$$

因子数、各列分配、起点、列集及其大小均不进入常数。任意可行族的乘积 $U$ 整除容量，因此继承上界。下界仅针对最大可实现乘积，任意选取的乘积可以等于 1。

对 $r=|J|<k$，取 $h=k$，便有 $hr+k-1\le k^2-1$。若 $x\le R U$，得到

$$
x^{k(k-r)-k+1}\le B R^{k^2}.
$$

特别地，若 $d\mid x$ 且 $\omega(d)<k$，为每个最高素数幂选择一个左段成员，得到至多 $\omega(d)$ 列，故

$$
x\le B(x/d)^{k^2}.
$$

于是 $x>B$ 时，取 $d=x$ 可知每个右段成员必须有至少 $k$ 种不同素因子。这里仍要求 $m>R_0$。由单行判据，在 $\mathcal L$、$A<B$ 和 $x\ge L^3$ 下违反相应界会迫使这一行有失败格。具体定义见[区域同余笔记](erdos677-signal.md)。满列情形 $r=k$ 不给出这种排除。

对固定 $k$，任给 $\varepsilon>0$ 可取 $h$ 充分大，使任意指标族满足 $U\le B^{1/(kh)}x^{r/k+\varepsilon}$。由 (1) 还得到

$$
\left|\frac{\log K_x(J)}{\log x}-\frac{r}{k}\right|
\le \frac{k-1}{kh}+\frac{\log B}{kh\log x}.
$$

这里描述的是相等假设的必要条件，没有断言存在无穷多个这样的区间对。与[原有全表估计](erdos677-packets.md)第 5 节相比，改成单行后可用 $r\le k$ 重新计数，并直接控制全部公因数的最小公倍数。

## 4. 网格法证明不可约性

这里给出一条不需要数曲线奇点的证明。设 $P(Z)=\prod_{j=1}^k(Z-t_j)$，$t_j$ 为互异实数，$A,B>0,\ A\ne B$。则 $F(X,Y)=AP(X)-BP(Y)$ 在复数域不可约。

### 插值矩阵

记 $w_j=1/P'(t_j)$，$m_e=\sum_j w_j t_j^e$。由拉格朗日插值比较最高次项，$m_e=0$ 对 $0\le e<k-1$ 成立，$m_{k-1}=1$。

对实多项式 $Q=\sum_{a+b<k} c_{ab}X^aY^b$，定义 $V_{ij}=w_j Q(t_i,t_j)$。直接展开得

$$
\operatorname{tr}(V^2)
=\sum_{a,b,c,d} c_{ab}c_{cd}\,m_{a+d}m_{b+c}
=\sum_{a+b=k-1}c_{ab}^2.
$$

非零项需要 $a+d,b+c\ge k-1$。结合 $a+b,c+d\le k-1$，四个和都等于 $k-1$，故 $a=c,\ b=d$。若 $V,V^\mathsf T$ 均有这种表示，$S=V-V^\mathsf T$ 也有。可是 $\operatorname{tr}(S^2)=-\sum S_{ij}^2\le0$，所以 $S=0$。

### 应用于因子

若 $F=GH$，其中 $G$ 的总次数为 $0<d<k$，则 $G$ 在 $X^d,Y^d$ 处的系数 $a,b$ 都不为零，因最高齐次部分相乘等于 $AX^k-BY^k$。每条网格行和列上的 $G$ 都有恰好 $d$ 个互异节点根，由 $P$ 的单根性得到。

令 $M_{ij}$ 为 $G(t_i,t_j)=0$ 的指示数。每个网格点上 $G,H$ 恰有一个为零。在该点求导得

$$
 M_{ij}=w_j\frac{H(t_i,t_j)G_Y(t_i,t_j)}{-B},\qquad
 M_{ji}=w_j\frac{H(t_j,t_i)G_X(t_j,t_i)}{A}.
$$

两个分子都是总次数至多 $k-1$ 的多项式。因 $M$ 为实矩阵，取系数实部即可。由上一步 $M=M^\mathsf T$。比较行列分解，

$$
 b\prod_{q:M_{iq}=1}(t_j-t_q)=G(t_i,t_j)
 =a\prod_{q:M_{qj}=1}(t_i-t_q).
$$

取 $M_{ij}=0$ 的一格，交换 $i,j$ 再用一次上式，得 $a^2=b^2$。另一方面最高齐次部分的所有线性因子 $Y-\lambda X$ 均满足 $|\lambda|=(A/B)^{1/k}$，故 $|a/b|=(A/B)^{d/k}\ne1$，矛盾。

[Grid](../LeanSmallProblems/Erdos677/Grid.lean) 的 moment_eq、trace_square、symmetric 证明了实插值矩阵部分，leading 验证给定实系数行列分解时的绝对值结论。复因子情形可在乘积等式中取绝对值后相乘，或先将 $a,b$ 同除以 $b$，由任一非零格得 $a/b$ 为实数。由多项式分解构造矩阵及最高齐次部分的论证仍为纸笔。

## 5. 统一常数与高阶消去

取 $P(Z)=\prod_{j=1}^k(Z+j)$。由周期系数约化，$A P(m)=B P(n)$ 且 $1\le A<B\le L$。为避免与上界常数重名，本节将周期系数改记为 $A_0,B_0$，令 $F=A_0P(X)-B_0P(Y)$。其系数绝对值之和及各格平移 $F(X-i,Y-j)$ 的相同范数都不超过 $M=2L(k+1)!$。

对 $r=|J|$ 取 $D=hr+k-1$。求总次数至多 $D$、$Y$ 次数小于 $k$ 的非零整数多项式 $G$。对每个 $n+j\in J$ 各配一个次数至多 $s-2$ 的多项式 $Q_j$，要求

$$
G(X-i,Y-j)-F(X-i,Y-j)Q_j(X,Y)
$$

总次数低于 $s$ 的系数全部为零。设 $W=k(k+1)/2$。主未知数有 $N=rs+W$ 个，方程数 $E=rs(s+1)/2$，辅助未知数 $E-rs$ 个。定义

$$
D_*=s+k-1,\quad N_*=ks+W,\quad C=N_*(k+1)^{D_*},
\quad H=(2M+3)^{h(s+1)} C^{2h},\quad B_*=N_*H.
$$

取 (1) 中的 $B=B_*$。主系数在 $[0,H]$ 中取整数，辅助系数在 $[0,CH]$ 中取整数。平移后的主系数绝对值至多 $CH$，每个输出系数绝对值至多 $(M+1)CH$。由 $E\le h(s+1)W$，$rs\le 2hW$，

$$
 H^W\ge (2M+3)^E C^{rs},\qquad
 (H+1)^N(CH+1)^{E-rs}>((2M+3)CH)^E .
$$

故有两组输入输出相同。取差得到所需系数。辅助系数映射单射，因为 $F$ 在每格的最低次数为 1，非零 $Q_j$ 的最低次数至多 $s-2$。因此两组输入的主系数必不同。空列集时同样适用。抽屉原理的两个系数范围及其线性映射版本见 [Boxes](../LeanSmallProblems/Erdos677/Boxes.lean) 的 box_budget 和 small_solution。

由第 4 节的不可约性和 $\deg_Y G<k$，结式 $\operatorname{Res}_Y(F,G)$ 非零。对 Sylvester 行列式逐行用系数绝对值之和估计，其范数不超过

$$
 R_0=M^{D_*} B_*^k .
$$

若 $m>R_0$，它不能在 $m$ 消失，因为非零整数根必整除去掉最低次幂后的常数项。因此 $G(m,n)\ne0$。代入各格 $(x,n+j)$，低次系数消去给出 $\gcd(x,n+j)^s\mid G(m,n)$。同时 $|G(m,n)|\le B_*x^D$。于是第 2 节的幂整除给出 (1) 上界。对补集使用上界，再用 $x\mid K_x(J)K_x(Y\setminus J)$ 即得下界。

上述显式常数满足 $\log B_*=O(h^2 k^2\log k)$，$\log R_0=O(h^2 k^3\log k)$。所以沿着假设相等、$k\to\infty$、$\log m/(k^3\log k)\to\infty$ 的序列，可取逐渐增大的 $h$ 使第 3 节的归一化误差一致趋零。全表笔记另有一种总误差界。取 $h=k$ 时本节给出强制每行至少 $k$ 种素因子的充分高度，对数为 $O(k^5\log k)$。

## 6. 形式化范围与未解决问题

四个 Lean 模块没有使用主猜想。Factors 的任意族取值定理、两列结果及 Capacity 的幂整除和满列结论均无需补充证书。Capacity 中的 Cert 表示一个非零整数、其大小界和各列的幂整除。Fits.joint、sandwich、proper、divisor_bound、divisor_miss 已验证从证书到相应结论的推理。第 4、5 节中把具体多项式接到 Grid、Boxes 及 Cert 的步骤尚未全部形式化。本笔记的纸笔证明尚未经独立复核，未做原创性判断。

全列可达 $x$，所以不能仅靠单行因子的联合可行性排除相等。还需利用不同的行必须共用同一套左段成员和周期系数的限制。一般 Erdős 677 仍开放。
