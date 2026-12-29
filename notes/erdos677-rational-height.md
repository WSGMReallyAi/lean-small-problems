# Erdős 677 · 有理倍带、先后顺序和真实共同因子

2026-12-29。接[整数倍带](erdos677-integer-bands.md)和[余因子区间筛](erdos677-cofactor-sieve.md)。另见[任意窄区间内的四方向恢复](erdos677-rational-fan.md)。用户提出把整数倍推广到任意有理倍，并要求先检验路线能否终止。

下设 $k\ge1$，$0\le x,\ x+k\le y$，$X=(x,x+k]\cap\mathbb Z,\ Y=(y,y+k]\cap\mathbb Z$。记 $P(z),M_z$ 为相应区间乘积及最小公倍数，$f_z=P(z)/M_z$，$G=\gcd(M_x,M_y)$，$L_n=\operatorname{lcm}(1,\ldots,n)$，$\psi(n)=\log L_n$，$R=y/k$。除标底数外用自然对数。

$$
 \mathcal S\quad\Longleftrightarrow\quad P(y)\le(k-1)!\,G
 \quad\Longleftrightarrow\quad k\binom{y+k}{k}\le G.
$$

这是两段相等的必要条件。下文的新有限性结论仅需 $\mathcal S$，不预设 $M_y\mid M_x$。若 $k=1$，则 $G\le x+1<y+1$，下设 $k\ge2$。

## 1　哪些量词已经处理

对正整数 $a,b$ 定义闭带
$$
 B(a,b)\quad\Longleftrightarrow\quad ax\le b(y+k),\qquad by\le a(x+k).
$$
等价于 $(a/b)[x,x+k]$ 与 $[y,y+k]$ 相交。非正有理倍没有相交情形。若 $x=0$，按乘法不等式读，不必除以 $x$。

* 每对输入都在某个既约带内。取 $(y+k)/(x+k)$ 再约分即可。即便要求命中一对实际整数项，覆盖仍成立。故所有正有理倍带上的排除等价于原题。
* 给定任意分母上限 $D$，不限制分子，满足 $\mathcal S$ 的带内三元组 $(k,x,y)$ 总共有限。这个结论允许 $k$ 和起点一起变化。
* 分母也可变化。令 $C_b=4^{6b+1}$。有一个与全部输入无关的 $K$，使对 $k\ge K$ 同时成立
  $$
    \mathcal S\ \Longrightarrow\ (k\lfloor\log_{256}k\rfloor)^2<32(y+k),\qquad
    \mathcal S\land B(a,b)\ \Longrightarrow\
    k\lfloor\log_{256}k\rfloor^2<32(C_b+1).
  $$
  这里及下文的平方是对整个取整值平方。因而即使分母上限随 $k$ 变，只要 $32(C_D+1)\le k\lfloor\log_{256}k\rfloor^2$，所有 $b\le D$ 的带也同时被排除。特别地 $D=o(\log k)$ 时最终全部排除。

有限性没有证明有限范围为空。高度增长条件也允许分母增长得更快。

## 2　两项损耗如何联合计入

第一项来自次序。早段全部项至多为 $y$，所以 $G\mid\gcd(M_y,L_y)$，而 $\operatorname{lcm}(M_y,L_y)=L_{y+k}$。故
$$
 G L_{y+k}\mid M_y L_y. \tag{1}
$$
第二项来自重复。设 $E_z(q)=\max\{0,\lfloor(z+k)/q\rfloor-\lfloor z/q\rfloor-1\}$。对于每个素数 $p$，
$\nu_p f_z=\sum_{e\ge1} E_z(p^e)$，且逐层 $E_y(q)\ge E_0(q)$。若对 $A<q\le B$ 均有严格不等式，$A,B$ 为正整数，则
$$
 f_0 L_B\mid f_y L_A. \tag{2}
$$
每层只多计一次。结合 $f_0L_k=k!$，两式直接给出
$$
 \frac{P(y)}{(k-1)!G}
 \ \ge\ \frac{k L_{y+k} L_B}{L_k L_y L_A}.
 \qquad
 \mathcal S\ \Longrightarrow\ k L_{y+k} L_B\le L_k L_y L_A . \tag{3}
$$
即使同一个素数出现在两项中也能相乘，因为它们分别来自 $M_y/G$ 和 $f_y/f_0$。这里没有使用二者互素。

**统一选段。** 取
$$
 n=\lfloor 2y/k\rfloor,\qquad A=\lfloor y/n\rfloor,\qquad
 B=\lfloor(y+k)/(n+1)\rfloor .
$$
有 $n\ge2$，$(k-1)/2\le A,B\le k$。对每个 $A<q\le B$，
$$
 q>k/2,\qquad y<nq<(n+1)q\le y+k ,
$$
故 $E_y(q)>0=E_0(q)$。又因 $y<(n+1)k/2$，
$$
 B+1-A>\frac{nk-y}{n(n+1)}>\frac{(n-1)k}{2n(n+1)}\ge\frac{k}{4(n+1)} .
$$
这同时处理所有相对位置。小 $k$ 时这段可能为空。

**终止范围。** 固定整数 $C\ge1$，设 $y\le Ck$，$S_C=8(2C+1)$。若 $k\ge S_C$，则 $B-A>k/S_C$。若 $(k-1)/2\le z\le y+k$ 的整数均满足 $|\psi(z)-z|\le\delta z$，由 (3) 取对数并舍去非负的 $\log k$，得
$$
 B-A\le\delta(2y+2k+A+B)\le\delta(2C+4)k.
$$
取 $\delta=1/((2C+4)S_C)$ 即矛盾。Mathlib 中的 Nat.tendsto_log_lcmUpto_div_atTop 对任意固定 $\delta>0$ 最终保证这一整段误差界。因此有 $K(C)$，使 $k\ge K(C),\,x+k\le y\le Ck$ 时 $\mathcal S$ 一律失败。将 $\delta$ 再减半，(3) 的比值形式还给出纸笔推论 $P(y)/((k-1)!G)>\exp(k/(2S_C))$。此处没有声称 $K(C)$ 的数值有效上界。

## 3　为什么能让分母随起点与长度一起变化

对带内既约 $a/b$ 设 $r$ 为 $ai=bj,\ (i,j)\in X\times Y$ 的命中格数，$\tau=a+b+\mathbf1_{b=1}$。带条件先给出跨度 $\tau k$。再用[对齐后的窗口](../LeanSmallProblems/Erdos677/DirectionHeight.lean)和[删对齐项的乘积界](../LeanSmallProblems/Erdos677/LeadBand.lean)，有 $r<k$，$H=\tau(k-r)$，且
$$
 (y+1)^{k-r}a^r r!\le(k-1)!\,L_H.
$$
所以 $y+1\le k4^\tau$，这里用了 $(k-1)!\le k^{k-r}r!$ 和 $L_H\le4^H$。另一方面，先前的[同一二项式约消](erdos677-integer-bands.md)给出 $k(y+k)^k\le L_k(x+k)^k$。于是 $y+k\le4(x+k)$。当 $y\ge19k$ 时 $y+k\le5x$，故 $a\le5b$。当 $y<19k$ 时直接放入下式。约分不增分母，故不论是否既约，
$$
 \mathcal S\land B(a,b)\quad\Longrightarrow\quad y<k C_b . \tag{4}
$$
将 §2 用于 $C=C_D$ 即得固定分母上限的有限性。

为了得到**先选一个 $K$，再允许任意分母**的结论，利用[共同部分筛](../LeanSmallProblems/Erdos677/SieveHeight.lean)的 tolerant，取损耗参数 $J=1$。它要求的 $(y+1)^k\le k^k G$ 来自 $\mathcal S$。当 $k\ge8$ 时，对任意 $s\ge16$，
$$
 y\le729\cdot4^{4s} k\quad\text{或}\quad (sk)^2<32(y+k).
$$
先用 $s=160$。第一支的系数固定，由 §2 最终排除，第二支推出 $y>729k^2$。再取 $s=\lfloor\log_{256}k\rfloor$。第一支会给出 $y\le729k^2$，矛盾。这样就得到 §1 中两项同时有效的界。再将 $K$ 取到足够大，对任意 $D\ge b$，
$$
 k<\max\{K,C_D\},\qquad y<C_D\max\{K,C_D\}. \tag{5}
$$

**两种补充，均为纸笔。**

1. 对真正的碰撞，可接[旧稿全长度二次下界](erdos677-low-gap.md) §§1–3 的 $y>k^2$，得到全长度的显式 $k<C_D,\ y<C_D^2$。旧稿依赖 Visser 汇总的有限素数间距记录、Dusart 显式估计和其余区间筛证明。这些外部结果没有加入本轮 Lean 的假设。未用这个范围做枚举。
2. 对 $k\to\infty$ 的 $\mathcal S$ 输入，$y/k\to\infty$，故任一相交带满足 $a/b\le(y+k)/x\le e+o(1)$。这里用 $L_k^{1/k}\to e$ 和 $k/x\to0$。分母趋于无穷，取既约表示。因 $H\ge\tau\to\infty$，用 $\log L_H=(1+o(1))H$ 代回同一乘积式，有
   $$
   \log R\le(1+o(1))(a+b),\qquad b\ge\left(\frac{1}{1+e}-o(1)\right)\log R.
   $$
   误差随 $k$ 一致，因为 §1 的界对最小分母也成立。

## 4　真实公因数给出反向的分母界

设 $b_*$ 为相交带所有正有理数的最小分母，$t$ 为任意满足 $k4^t\le y$ 的非负整数。对 $\mathcal S$ 有
$$
 t\le6b_*,\qquad kt\,b_*<x+k. \tag{6}
$$
第一式来自 (4)。为证第二式，注意 $G\ge((y+1)/k)^k>4^{kt}\ge L_{kt}$。所以有 $p^e\mid G,\ p^e>kt$。在 $X,Y$ 中各取它的倍数 $i,j$，置 $g=\gcd(i,j)$，$b=i/g,\ a=j/g$。于是同一格满足
$$
 g>kt,\qquad b g\in X,\qquad a g\in Y,\qquad B(a,b),\qquad kt b<x+k.
$$
这里 $b_*\le b$，没有假定最小分母本身来自这一格。取 $t=\lfloor\log_4 R\rfloor$ 时，上下界分别为对数阶和 $O(R/\log R)$。两者没有相遇。

## 5　同时保留所有跨度和一个大格仍不足

对任意 $k\ge2,\ m\ge4k+16$，令 $t=64m$。取 $Z=2^m z$，其中 $1\le z\le t+1$ 使 $t+1\mid Z+2$。存在性来自 $2^m$ 与 $t+1$ 互素。置
$$
 x=(t Z-3)k,\qquad y=((t+1)Z-1)k,\qquad D=L_{16mk}.
$$
同一对真实正整数区间有下列性质。

* $x+k<y$，$Z/6\le b_*\le Z$。两末项同时被 $(t+1)k$ 整除，故确有大公因数格。由于 $2^m\le Z\le (t+1)2^m$ 且 $R=(t+1)Z-1$，此时 $b_*=\Theta(R/\log R)$。
* $L_k\mid D$，$P(y)\le D$。对所有正整数 $u,v$ 和所有覆盖 $|ui-vj|$ 的统一跨度 $H$，均有 $D\mid L_H$。因此即便只允许一个代入量，全部方向的跨度上界与代入后的大小条件也同时通过。
* 真实 $G$ 却满足 $P(y)>(k-1)!G$。这里的 $D$ 只用来测试上述上界，**并未要求 $D\mid M_x,M_y$**。结论没有声称 (6) 的上界在真实 $\mathcal S$ 输入中可达到。

**分母与跨度证明。** 若在 $B(u,v)$ 中，则 $u>v$。由 $vy\le u(x+k)$ 得 $tu>(t+1)v$，由 $ux\le v(y+k)$ 得 $Z\le3u$。又 $y+k\le2x$，故 $u\le2v$。于是 $Z\le6v$。另由 $t+1\mid Z+2$，将两个末项都除以 $(t+1)k$ 给出分母至多 $Z$ 的方向。

对任意方向，若 $u+v\ge t$，则 $2H\ge(u+v)(k-1)\ge tk/2$。否则 $tu-(t+1)v$ 是非零整数。将 $x,y$ 代入两个端点差，用 $Z\ge4t$ 同样得到 $4H\ge tk$。再由 $y+k\le2^{16m}$ 和 $L_{16mk}\ge2^{16mk}$ 即得关于 $D$ 的两式。

**真实缺额证明。** $2^m$ 整除 $y+k$ 和 $x+3k$，但 $X$ 中没有高于 $3k$ 的 $2$ 幂层，因为它也必须整除 $x+3k-i\in[2k,3k)$。所以 $2^m\le3k(M_y/G)$。而 $\mathcal S$ 要求 $M_y/G\le4^k$，与 $3k4^k<2^m$ 矛盾。这个机制精确指出了遗漏的层。

## 6　复盘与核验

本轮的固定分母终止只把无限高度问题降为有限候选。对不受限的有理数，(6) 的两界相差甚远。§5 说明若只用几何跨度、代入量和一个大格，即便取全部有理方向也不足以弥合这一差距。它没有排除进一步使用**全部真实格子的联合信息**。

[OrderLoss](../LeanSmallProblems/Erdos677/OrderLoss.lean)、[OrderLimit](../LeanSmallProblems/Erdos677/OrderLimit.lean) 核验 (1)–(3) 的整除及必要不等式、选段和有界相对高度终止。[RationalHeight](../LeanSmallProblems/Erdos677/RationalHeight.lean)、[RationalGrowth](../LeanSmallProblems/Erdos677/RationalGrowth.lean) 核验有理带等价性、(4)、(5) 与 §1 的移动分母界。[RationalScale](../LeanSmallProblems/Erdos677/RationalScale.lean) 核验对每个带的下界及至少一个实际格的上界。[RationalBarrier](../LeanSmallProblems/Erdos677/RationalBarrier.lean) 和 [RationalExample](../LeanSmallProblems/Erdos677/RationalExample.lean) 核验 §5 的参数构造、分母和跨度、实际大格与全表大小失败。渐近记号和最小分母的取最小值步骤为纸笔推论。各模块验证汇总及剩余闭合问题见[方向恢复稿末节](erdos677-rational-fan.md)。
