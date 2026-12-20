# Erdős 677 任意半宽的两带与局部配对

## 1. 研究范围和主要结论

取 $k\ge2,\ n\ge0,\ d=m-n\ge k,\ X=m+n+k+1,\ L=\operatorname{lcm}(1,\ldots,k)$。$M(a,k)$ 和 $P(a,k)$ 分别是区间 $(a,a+k]$ 上的最小公倍数和乘积。格 $(i,l)$ 的两个数为 $m+i,n+l$。记

$$
g_{il}=\gcd(m+i,n+l),\qquad U_{il}=g_{il}/\gcd(g_{il},L),\qquad W(S)=\prod_{(i,l)\in S} U_{il}.
$$

在 $[1,k]^2$ 的整数格内定义

$$
D_a=\{|i-l|\le a\},\qquad S_b=\{|i+l-k-1|\le b\}.
$$

两个半宽 $0\le a,b<k$ 可以独立选择。称 $U_{il}>1$ 的格子为占用格。它等价于存在大于 $k$ 的共同素数幂。以下一组配对指一批占用格，组内没有两格同行或同列。两组不共边表示它们不用同一个格，允许两组共用行或列。由互素性，所有选中格可以由不同的素数分别见证。

**有限定理（Lean）。** 定义

$$
\begin{aligned}
B_k&=2^{2k+1}(2k)!\, L(2L)k^{2k+1},\\
H_k&=\max\{(k-1)!\,4^{6k},\ B_k^2 L^3 (2k)^{2k}\}.
\end{aligned}
$$

假设 $M(m,k)=M(n,k)$ 且 $m\ge H_k$。任取半宽 $0\le j<k$ 和带 $S=D_j$ 或 $S_j$。

1. 在 $S$ 内有两组不共边的配对，每组至少 $j+1$ 对。
2. 任意预先给定 $t$ 条直线，每条可以是行、列、正对角线或反对角线。删去它们后，仍有两组不共边的配对，每组至少 $\max(0,j+1-t)$ 对。更一般地，可删去所有 $U_{il}\mid T$ 的格子，只要求 $1\le T\le(2X)^t$。取 $T=\operatorname{lcm}(1,\ldots,H)$ 时，留下的每格具有超过 $H$ 的共同素数幂。
3. 删去另一个半宽 $b$ 的整条带后，每组至少 $\max(0,j-2b)$ 对。更精确地，若 $W(S\cap R)\le(2X)^t$，则 $S\setminus R$ 中每组至少 $\max(0,j+1-t)$ 对，$R$ 可以是任意格集。

同一个 $H_k$ 对全部半宽、两种方向和全部删除方案有效，$\log H_k=O(k\log k)$。两组配对可随上述选择改变。没有要求同一组配对在不同带宽之间嵌套。第 3 条只靠宽度时对等宽带给出空界，等宽交集的进一步分析见第 5 节。

## 2. 任意反带的下界

仅假设 $d>k$、$\ell\ge k$、$M(m,\ell)\mid M(n,k)$。由 small_ratio，有 $0<A<B$、$B\mid L$ 和 $AP(m,k)=BP(n,k)$。取[反向递推](erdos677-reflect.md)中的 $F_j$。对 $j+2<k$，正性给出

$$
0<F_{j+2}=(k^2-(j+1)^2)(X^2-(j+1)^2)F_j-(2j+3)d F_{j+1}
\le (kX)^2 F_j .
$$

初值 $F_0\le A+B,\ F_1\le (A+B)kX$。按两步归纳得 $F_j\le(A+B)(kX)^j$，这里完全避开了除以 $d$。令 $V(c,j)=\prod_{v=-j}^j(c+v)$。每个 $X+v$ 的公共部分整除 $LW(S_j)$，约化商整除 $F_j$。连续整数的乘积整除阶乘乘其最小公倍数，故

$$
V(X,j)\mid (2j)!\,L W(S_j) F_j.
$$

由 $2j<X$，每个 $2(X+v)\ge X$。合并得

$$
X^{j+1}\le 2^{2j+1}(2j)!\,L(2L)k^j W(S_j).
$$

[Radius](../LeanSmallProblems/Erdos677/Radius.lean) 的 anti_window、anti_error、anti_uniform 验证这些结论。与[正带下界](erdos677-diagonal.md)合并，以 $K_j$ 表示上述系数和 $2L^2 k(2j)!\prod_{i=1}^j(k^2-i^2)$ 两者之大，则任一种带 $S$ 都满足 $X^{j+1}\le K_j W(S)$，且 $K_j\le B_k$。

## 3. 任意两带的交集和差集

设 $S,T$ 半宽分别为 $a,b$，写 $I=W(S\cap T)$。当 $S=D_a,T=S_b$ 时，有

$$
I\mid\gcd\big(V(d,a), V(X,b)\big).
$$

每格因子分别整除所在直线对应的差与和，不同格两两互素。由此还可得 $I\le(2X)^{2b+1}$，两带同向时同样可用较窄一带的窗口控制。对任意 $e\ge1$ 和任意上界 $I^e\le J$，有

$$
\begin{aligned}
X^{(a+1)e}&\le (K_a W(S\setminus T))^e J,\\
X^{(b+1)e}&\le (K_b W(T\setminus S))^e J,\\
X^{(a+b+2)e}&\le (K_a K_b W(S\cup T))^e J.
\end{aligned}
$$

这是 $W(S)W(T)=W(S\cup T)I$ 与两种下界的结果。若找到非零整数 $z$ 使每个交叠格都满足 $g_{il}^e\mid z$，就可以取 $J=|z|$。见 [Crossing](../LeanSmallProblems/Erdos677/Crossing.lean) 的 intersection_dvd、joint 和 certificate。以上结论仍只用单向整除。

## 4. 从乘积到两组配对

恢复第 1 节相等及高度假设。由边界定理可取 $d>k$。对任意格集 $Q$，写 $q(Q)$ 为占用格数。由[割不等式](erdos677-cuts.md)的 pair_bound 和 single_loss，

$$
W(Q)^2\le L^3(2kX)^{q(Q)}.
$$

这里先去掉 $U=1$ 的格子，再选最大因子。它满足跨段公因数平方界，其余任一因子的平方至多为它和最大因子的乘积，故只损失一次 $L^3$。pair_bound 需要的高度条件由 $3\lfloor k/2\rfloor\ge k$ 与 $H_k$ 第一项推出。

假如 $W(S\cap R)\le(2X)^t$，记 $q=q(S\setminus R)$。则

$$
X^{2(j+1)}\le B_k^2 L^3 (2k)^q 2^{2t} X^{q+2t}.
$$

若 $q<2(j+1-t)$，则 $q+2t<2(j+1)\le2k$，前面的系数至多为 $H_k<X$，矛盾。取 $R=\{U_{il}\mid T\}$，两两互素保证 $W(S\cap R)\mid T$。见 [Survival](../LeanSmallProblems/Erdos677/Survival.lean) 的 survive、avoid。

对任意保留行集 $A_0$ 和被排除列集 $B_0$，把屏蔽整数 $T$ 再乘上全部未保留行对应的 $m+i$ 和被排除列对应的 $n+l$。这些数都不超过 $2X$。调用上面的计数就得到

$$
\#\{\text{仍允许的边，从 }A_0\text{ 到 }[1,k]\setminus B_0\}
\ge 2(j+1-t-k+|A_0|-|B_0|).
$$

将这个割条件代入从原匹配证明提取的通用二部图定理 [pack_graph](../LeanSmallProblems/Erdos677/Match.lean)。它用 Hall 定理先分配两份位置，再拆成两组不共边的配对。见 [BandMatch](../LeanSmallProblems/Erdos677/BandMatch.lean) 中 local_cut、two、screen、large、difference、outside_band、certified。任一行、列或两种对角线对应一个至多 $2X$ 的正整数，同线所有格的 $U$ 均整除它，所以第 1 节的几何删除条件由整数屏蔽条件直接推出。

## 5. 等宽交集的高阶估计（纸笔，待独立复核）

这里给出获得小交集的一个充分条件。Lean 已验证给定非零整除证书后的结论，下面构造证书时使用的抽屉原理、绝对不可约性和结式估计尚未在此形式化。

固定 $q\ge1$ 和整数 $\lambda\ge2$，要求 $3\lambda q\le k$。取 $a,b<q$，交集 $Z=D_a\cap S_b$，$t=|Z|$。用坐标 $(i-l,i+l-k-1)$ 可见两坐标的奇偶性关系固定，每对坐标至多确定一格，所以 $t\le\lceil(2q-1)^2/2\rceil\le2q^2$。设

$$
s=16\lambda^2,\qquad D=14\lambda q,\qquad
N=\#\{(u,v)\in\mathbb N^2:u+v\le D,\ v<k\}.
$$

仅保留 $0\le v<3\lambda q$ 已有 $N\ge(75/2)\lambda^2q^2$。因此 $N-st\ge(11/2)\lambda^2q^2$。引入统一常数

$$
M=2^k L^s,\quad C=N(k+1)^D,\quad B_*=(2M+3)^{55\lambda^2} C^7,
\quad J=(k-1)!\,N B_*,\quad M_0=2L(k+1)! .
$$

**纸笔推论。** 在原题相等假设下，若

$$
m>\max\{H_k,M_0^D J^k\},
$$

则 $W(Z)\le X^{q/\lambda}$。当 $a=b=q-1$ 时，两边独有区域内各有两组不共边的匹配，每组至少 $q-\lceil q/\lambda\rceil$ 对。两个区域互不相交，四组之间没有重复使用的格子。取 $\lambda=2$，即 $6q\le k$ 时各组至少 $\lfloor q/2\rfloor$ 对。半宽 0 时该数可能为零。常数与具体两段无关。固定 $\lambda$ 时对数阈值为 $O_\lambda(k^2+kq\log k)$。

**局部系数的归一化。** 写 $F(U,V)=AP(U,k)-BP(V,k)$。在每个格 $(i,l)$，对 $F(U-i,V-l)$ 乘以 $L^{s-1}/(k-1)!$，随后只取总次数小于 $s$ 的项，记作 $F_{il}$。其系数是整数。事实上

$$
\frac{P(U-i,k)}{(k-1)!}
=\frac{(-1)^{i-1}U}{\binom{k-1}{i-1}}
\prod_{1\le v\le k,\ v\ne i}\left(1+\frac{U}{v-i}\right).
$$

二项式系数整除 $L$，一次至 $s-1$ 次项每个分母至多另含 $s-2$ 个整除 $L$ 的因子。因此乘 $L^{s-1}$ 足够，系数一范数又至多为 $M$。只对低次部分作此断言，最后会乘回 $(k-1)!$。

**同一个多项式。** 取总次数不超过 $D$、第二变量次数小于 $k$ 的整系数多项式 $G$，要求对每格存在总次数至多 $s-2$ 的整系数 $Q_{il}$，使

$$
G(U-i,V-l)-F_{il}(U,V)Q_{il}(U,V)
$$

没有总次数小于 $s$ 的项。方程数 $E=ts(s+1)/2\le272\lambda^4q^2$，未知数共 $N+E-st$ 个。将 $G,Q_{il}$ 系数分别取在 $[0,B_*]$ 和 $[0,CB_*]$。每个输出绝对值至多 $(1+M)CB_*$。由

$$
B_*^{N-st}\ge(2M+3)^E C^{st}
$$

可见输入数严格大于输出数。两组输入相减得到非零解。若 $G=0$，由 $F_{il}$ 的最低非零次为 1，各 $Q_{il}$ 也都得为零，矛盾。取差后 $\|G\|_1\le NB_*$。

**验证非零性与整除。** 沿用[不可约性论证](erdos677-gcd.md) §3.1，$F$ 绝对不可约，且 $G$ 的第二变量次数小于 $k$。对第二变量取结式，得到非零整系数多项式，系数一范数至多 $M_0^D(NB_*)^k$。此界来自 Sylvester 行列式各行范数相乘。去掉最低次幂后，非零整数根的绝对值至多为其常数项绝对值。故高度条件保证 $G(m,n)\ne0$。

由局部方程，整系数多项式

$$
(k-1)!\,G(U-i,V-l)-L^{s-1}F(U-i,V-l)Q_{il}(U,V)
$$

的低于 $s$ 次项全消去。代入 $U=m+i,V=n+l$ 得 $g_{il}^{s}\mid z$，其中 $z=(k-1)!\,G(m,n)$。于是

$$
W(Z)^s\le |z|\le Jm^D\le m^{D+1}\le X^{sq/\lambda}.
$$

最后一步使用 $14\lambda q+1\le16\lambda q$。带入 certified 定理即可。这个构造也给出不等宽交集的上界，可令 $q=1+\max(a,b)$。它不要求每个格都占用。

## 6. 距离完整证明还有多远

给每格放置抽象对数权重 $1/k$，那么半宽 $j$ 的任一带总权重为

$$
2j+1-j(j+1)/k\ge j+1.
$$

删掉 $t$ 条指定方向的直线至多丢掉 $t$，且第 5 节范围内交集权重至多 $2q^2/k\le q/\lambda$。所以这些主指数不等式彼此相容。这只是抽象权重，不能构成真实整数反例。若要排除所有反例，必须继续使用更细的算术限制。值得检查的是同时由 $d$ 和 $X$ 的相邻整数产生的两个窗口，能否满足同一组模 $U_{il}^2$ 的端点条件。未进行候选枚举或完整查重。
