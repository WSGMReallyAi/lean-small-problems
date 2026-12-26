# Erdős 677 的有理方向、周期损耗与未共享素数幂

2026-12-26。延续[最优辅助系数](erdos677-auxiliary.md)。本节处理行列式为零的障碍，给出两种足以证明非零的条件及一种几何覆盖的反例。原猜想仍开放。

取 $k\ge2,\ m\ge n+k$，记 $I_v=(v,v+k]\cap\mathbb N$。用 $P(v,h),M(v,h)$ 记从 $v+1$ 起连续 $h$ 个数的积和最小公倍数，记 $\ell(v,h)=P(v,h)/M(v,h)$，$L_h=M(0,h)$。省略第二个参数时长度为 $k$。设

$$
 A:B=\ell(n,k):\ell(m,k),\qquad C:D=P_n:P_m,\qquad R=|CB-DA|,
$$

均取最简比。已有 $R=0\iff M_m=M_n$。以下证明不调用原题的占位声明。

## 1. 任意方向上的整除

借用 Sarvesh Kapre 的预印本 [Separation and prime powers in disjoint blocks with equal least common multiples](https://hexagonmath.org/2612.05245) 引理 3、4 的对齐思路和区间几何。下文独立证明所用结论，未使用推论 2 的有限计算。没有对改进的优先权作判断。

选互素正整数 $s,t$。精确对齐 $tx=sy$ 等价于 $x=sz,\ y=tz$，其中

$$
 u=\max(\lfloor m/s\rfloor,\lfloor n/t\rfloor),\quad
 a=\max(0,\min(\lfloor(m+k)/s\rfloor,\lfloor(n+k)/t\rfloor)-u),\quad
 u<z\le u+a .
$$

右、左段删去对齐项后分别记为 $U,V$。下式在碰撞时成立。

$$
 A s^a \prod_{x\in U}x=B t^a\prod_{y\in V}y.
$$

[Alignment](../LeanSmallProblems/Erdos677/Alignment.lean) 的 exact_cut 和 improved 只要求正整数 $N$ 满足以下两点。

1. 每个整除 $M_m$ 的素数幂整除 $M_n$ 或 $N$。特别地，$M_m\mid M_n$ 时自动成立。
2. 若 $x\in I_m,y\in I_n,tx\ne sy$，则 $\gcd(x,y)\mid N$。

每个未被 $N$ 吸收的右侧素数幂在两段都有承载项，这两项必须对齐。互素性给出 $\gcd(sz,tz)=z$。因此 $M_m\mid\operatorname{lcm}(N,M(u,a))$。把 $P_m$ 中对齐的部分拆开，得到

$$
 s^a\left(\prod_U x\right)\ell(u,a)\gcd(N,M(u,a))\mid \ell(m,k)N.
$$

对每层素数幂 $q$，连续 $a$ 项中至少有 $\lfloor a/q\rfloor$ 个倍数。由损耗层分解得 $\ell(0,a)\mid\ell(u,a)$。若 $L_a\mid N$，则 $L_a$ 也整除 $M(u,a)$，所以左侧最后两因子的积是 $a!$ 的倍数。又 $A\ell(m,k)=\operatorname{lcm}(\ell(n,k),\ell(m,k))\mid(k-1)!$。故

$$
 \boxed{A s^a a! \prod_U x\mid (k-1)!N.}
$$

相较文献引理 3，在相同的 $N=L_H$ 且 $H\ge a$ 时，这里额外保留 $A s^a$。

## 2. 允许吸收的素数幂和剩余行数

定义 $\tau=s+t+\mathbf1_{t=1}$，$T\ge\tau$。假定

$$
 t(m+k)\le s(n+1)+Tk,\qquad s(n+k)\le t(m+1)+Tk. \tag{1}
$$

[DirectionHeight](../LeanSmallProblems/Erdos677/DirectionHeight.lean) 和 [Escape](../LeanSmallProblems/Erdos677/Escape.lean) 证明 $a<k$，置 $d'=k-a,\ H=Td'$，则 $a\le H$，且 (1) 的 $Tk$ 能换成 $H$。两段缩放后不相交时 $a=0$。相交时 $s>t$，若 $a>0$，交集长度至少 $st(a-1)$，按 $t=1$ 和 $t\ge2$ 分别估计即得。故非对齐格的公因数整除 $L_H$。

取 $N=L_HE$，$E>0$。若第 1 条成立，上一节的整除配合 $L_H\le4^H$ 给出

$$
 A(m+1)^{d'}s^a\le(k-1)^{d'-1}4^H E.
$$

现在任选正整数 $J$ 满足 $(k-1)4^T J\le m$，记 $B_0=(k-1)A s^a J^{d'}$。若 $1\le E\le B_0$，上式矛盾。于是对每个这样的 $E$，都存在素数幂

$$
 q>H,\quad q\mid M_m,\quad q\nmid M_n,\quad q\nmid L_HE.
$$

见证可随 $E$ 改变。特别地，若 $M_m\mid M_n$，对区间 $[(m+1)/(n+k),(m+k)/(n+1)]$ 内的每个既约 $s/t$ 都有 $m+1\le(k-1)4^\tau$。

[MissingRows](../LeanSmallProblems/Erdos677/MissingRows.lean) 进一步允许任意 $E>0$。若正整数 $V_0$ 吸收所有上述剩余的 $q$，则

$$
 B_0<E\,\frac{V_0}{\gcd(V_0,L_HE)} .
$$

否则把 $E$ 换成右侧这个整数就能吸收全部剩余见证，与 escape 矛盾。取 $S=\{x\in I_m:x\nmid\operatorname{lcm}(M_n,L_HE)\}$，$V_0=\operatorname{lcm}S$，便得

$$
 \boxed{B_0<E(m+k)^{\#S}.}
$$

因此 $E(m+k)^j\le B_0$ 时必有至少 $j+1$ 行含有剩余素数幂。这里的行按真实区间中的整除关系定义，不能直接当成逐格周期同余失败的行。

## 3. 两个独立的行列式非零判据

**周期比方向检验。** 选 $T\ge\tau$ 且 $(k-1)4^T\le m$。置 $w=Tk-(s+t)(k-1)$，$L=\max(0,t(m+1)-w)$，$U'=t(m+k)+w$。若

$$
 B L^k\le A[s(m+k)]^k,\qquad A[s(m+1)]^k\le B (U')^k ,
$$

则 $R>0$。事实上，假设碰撞，[SlopeProbe](../LeanSmallProblems/Erdos677/SlopeProbe.lean) 的 locate_between 逐项比较得到 $L\le s(n+k),\ s(n+1)\le U'$，恰好推出 (1)。取 $J=E=1$ 矛盾。原先要求 $w=0$ 的方向检验包含在这次的放宽中，适用的高度条件与文献推论 2 不同。

若另有 $m>n+k,\ P_m\le(k-1)!L_k W,\ 24ck\le m+1$，则 band_certificate 给出同一对 $(C,D)$，同时通过全部有效共同尺度、正反窗口和任意保留格集 $S$ 的格子检验，且只要删去部分乘积不超过 $c^k$ 就有 $0<R<W_S$。这里 $W$ 为全表模数乘积，$W_S$ 为保留部分乘积。

**单项余因子检验。** [CofactorHeight](../LeanSmallProblems/Erdos677/CofactorHeight.lean) 允许右长 $r\ge k$。若 $M(m,r)\mid M(n,k)$，任取 $m<x\le m+r$ 和 $p^e\mid x$，其中 $p$ 为素数且 $e\ge1$，则

$$
 \min(x,m+r-k+1)\le(k-1)4^{2(x/p^e)} .
$$

取包含 $x$ 的最靠右的长 $k$ 子段及左侧被 $p^e$ 整除的 $y$。将 $x/y$ 约分，则 $s\le x/p^e$ 且 $\tau\le2s$，应用第 2 节的方向界。等长时只要右段一项满足 $(k-1)4^{2(x/p^e)}\le m$，就能推出 $R>0$。不能由此断言缺失的恰是所选的 $p^e$。

## 4. 几何覆盖的边界

[DirectionGap](../LeanSmallProblems/Erdos677/DirectionGap.lean) 对每个 $b\ge1$ 取 $q=(b+1)k,\ n=(b+1)q,\ m=(b+2)q$。即使固定 $k$ 也可任意高。由 $2(b+1)(b+2)<4^{b+1}$，任何满足高度界的 $T$ 都至多为 $b$。若 $s\le t$，则 $tm-sn\ge q$。若 $s>t$ 且 $\tau\le T$，则 $sn-tm\ge n-tq\ge q$。两种情形均与 (1) 矛盾。

这证明仅靠不相交与起点高，无法保证找到满足 (1) 和高度界的方向。这些起点未要求通过算术筛选，既不能据此否定周期比检验对潜在反例的覆盖，也不能当成原题反例。后续可以针对所有方向都落空的候选，使用第 1 节实际非对齐公因数的最小公倍数替代 $L_H$，保留各素数层的真实损耗。

## 核验范围

专题入口 All 构建通过。六个新文件及 locate_between 共 29 项新增公开结论，连同 SlopeProbe 原有三项公开结论，32 项的公理检查均只有 Lean 的三个标准公理。未做枚举或独立复核。原题声明仍含占位证明。
