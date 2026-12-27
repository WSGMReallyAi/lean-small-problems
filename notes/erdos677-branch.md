# Erdős 677 的整块分解、长度约束与由单个素数恢复尺度

接[联合平方](erdos677-joint-pin.md)和[最大可用模数](erdos677-mod-join.md)。本轮目标是省去同一模数下所有素数幂在两根间的分配搜索，并判断哪些额外精度有用。**主猜想未解决。** 以下区分 Lean 定理和纸笔推导。

## 1. 两类尺度

设 $k\ge3$，$n\ge0$，$m\ge n+k$。记 $M_z=\operatorname{lcm}_{1\le i\le k}(z+i)$，$P_z=\prod_{i=1}^k(z+i)$。取最简正整数比 $A:B=(P_n/M_n):(P_m/M_m)$，写

$$
 pg=2m+k+1,\qquad qg=2n+k+1.
$$

固定 $k,A,B,p,q$。取 [spanCap](../LeanSmallProblems/Erdos677/RayUnitCap.lean) 给出的 $G$，并沿用[本原多项式 §1](erdos677-primitive-link.md) 中的 $J,K,N,\delta,S=S_D,R=R_D$。令

$$
 h=\lfloor k/2\rfloor,\quad \tau_i=k+1-2i\ (1\le i\le h),\quad
 L_*=\operatorname{lcm}_i \tau_i,\quad H=\sum_i (L_*/\tau_i)^2,\quad C_k=L_*^2H .
$$

$C_k$ 是只含长度的正整数。碰撞 $M_m=M_n$ 要求 $g\mid G$。置 $t=G/g,\ x=t^2,\ U=\texttt{squareCeiling}(k,A,B,p,q)$，则 $0<x\le U$。对每个可用的 $D$，均有 $S\mid x(x-R)$。在 $k\ge4$ 时可直接取最大可用因子 $D_\star$，保留此前所有二次同余。下面的结论也允许单独取任意可用 $D$。

**主要结论。** 碰撞要求以下两种情形之一成立。

1. **零分支**满足
   $$
   \boxed{S\mid x\ \Longleftrightarrow\ (gD)^2\mid C_k},\qquad
   \left(\frac g{\gcd(g,L_*)}\right)^4\mid J .                        \tag{1}
   $$
   因而 $gD$ 必整除 $\prod_{\ell\mid C_k}\ell^{\lfloor \nu_\ell(C_k)/2\rfloor}$。固定长度后这部分的尺度上界与方向和起点都无关，且当 $U<S$ 时整个分支消失。等价和四次幂结论在碰撞假设下由 [joint_zero_iff、zero_fourth](../LeanSmallProblems/Erdos677/RayZeroScale.lean) 核验。
2. **单位分支非空**时，存在一个 $\ell\mid S$、$\ell\nmid R$ 的素数，从 $R\bmod\ell$ 对下文的本原多项式 $P$ 作提升，就能直接恢复 $x$。取任意 $j\ge0$ 满足 $2^{2^j}>U$，只须取第 $j$ 步的最小非负代表。这至多给出 $\omega(S)$ 个值，实际可有重复。不同素数若同时属于同一候选的单位侧，恢复结果必须完全相同。

[RayZeroScale.length_or_prime](../LeanSmallProblems/Erdos677/RayZeroScale.lean) 形式化了这一二分，第二部分带显式系数恒等式假设 $linearTail$。该假设已由 [scaled_linearTail](../LeanSmallProblems/Erdos677/RayTailScale.lean) 补齐。对真实碰撞还可用[长度分母](erdos677-unified.md)指定所有必须恢复成功的约数。无该假设时 [rootSplit.one_prime](../LeanSmallProblems/Erdos677/RayRecover.lean) 保留 $\ell\mid P'(R)$ 这一例外。$S=1$ 时只剩第一种。恢复一个值后仍须核对正平方、$t\mid G$、中心给出的真实起点、周期比、分离和精确的乘积方程。

**式 (1) 的消去。** 记 $C=\gcd(G,L_*)$，$N=(G/C)^2$，$V=L_*/C$。已知 $\delta=\gcd(K,N)=\gcd(H,N)$，$S=ND^2/\delta$，$D$ 与 $H,V$ 互素。于是

$$
 \begin{aligned}
 S\mid t^2
 &\iff ND^2\mid t^2 H\\
 &\iff (gD)^2\mid C^2 H\\
 &\iff (gD)^2\mid L_*^2 H .
 \end{aligned}
$$

第一步用 $\gcd(H,ND^2)=\delta$，第二步同乘 $C^2$ 后消去 $t^2$。第三步反向时，在第一行多出的 $V^2$ 与 $ND^2$ 互素，故可约掉。再写 $w=g/\gcd(g,L_*)$，由 $g^2\mid C_k$ 有 $w^2\mid H$，代入先前的 $\gcd(J,w^4)=w^2\gcd(H,w^2)$ 即可。这里严格区分了最大尺度 $G$ 与实际尺度 $g$。

## 2. 不丢信息地合并同模数的任意条件

[RayRootUnit](../LeanSmallProblems/Erdos677/RayRootUnit.lean) 先证
$\gcd(S,|R|)=\gcd(D^2,|\gamma|)$，其中 $\gamma$ 为约化有符号斜率。任意 $\ell\mid R$ 在 $S$ 中的指数恰为 $2\nu_\ell(D)$，故公共素因子在 $S$ 中恰为二次。这里用到了贝祖系数以及 $H/\delta$ 在 $S$ 中可逆。

令 $a=\gcd(S,x)$，$b=S/a$。由 $\gcd(b,x/a)=1$ 先得 $b\mid x-R$。若某素数同时整除 $a,b$，它就整除 $R$，且平方性给出 $\ell^2\mid x$。此时 $\ell^2\mid S$ 强迫 $\ell^2\mid a$，故 $\ell^3\mid S$，矛盾。因此 [RaySplit](../LeanSmallProblems/Erdos677/RaySplit.lean) 得到唯一分解

$$
 S=ab,\quad \gcd(a,b)=1,\quad a\mid x,\quad b\mid x-R,\quad \gcd(b,xR)=1.       \tag{2}
$$

$S$ 的每个素数幂都完整进入一侧。此结论要求 $x$ 为平方和上述指数界，不能只用一般的 $S\mid x(x-R)$。

现在给定 $T\mid t\mid G$。对任意指标族 $P_i\in\mathbb Z[X]$，只考虑 $S\mid P_i(x)$。称 $d$ 为整块，指 $d\mid S$ 且 $\gcd(d,S/d)=1$，即通常的酉因子。定义

$$
 \begin{aligned}
 Z_0 &=\operatorname{lcm}\{d\text{ 为整块}:d\mid G^2,\ \forall i,\ d\mid P_i(0)\},\\
 Z_1 &=\operatorname{lcm}\{d\text{ 为整块}:\gcd(d,RT)=1,\ R\text{ 为模 }d\text{ 的平方},\
                    \forall i,\ d\mid P_i(R)\}.
 \end{aligned}
$$

[RayBranches](../LeanSmallProblems/Erdos677/RayBranches.lean) 对给定满足 (2) 的 $x=t^2$ 证明

$$
 \boxed{\quad (\forall i,\ S\mid P_i(x))\ \Longleftrightarrow\
                 a\mid Z_0\ \land\ b\mid Z_1 .\quad}                         \tag{3}
$$

因为模 $a$ 只需代入 $0$，模 $b$ 只需代入 $R$，两块互素。空族与无限族都允许。对每个被某一取值排除的约数保留一条失败条件，就得到至多 $2\tau(S)$ 项的共同有限见证，$\tau(S)$ 是约数个数。这个子族对所有满足 (2) 的 $x$ 同时有效。纸笔上还可缩到 $2\omega(S)$ 项，只对每个完整素数幂在两点各保留一个失败见证。内部没有必须预先选定的有限支撑。若没有共同的固定模数，这个结论不直接适用。

[RayLocalSquare](../LeanSmallProblems/Erdos677/RayLocalSquare.lean) 证明 $\operatorname{lcm}(Z_0,Z_1)=S$ 当且仅当存在 $t,a,b$ 满足 (2)、$x=t^2$、$a\mid G^2$、$T\mid t$ 和整族模 $S$ 检验。构造取 $b=Z_1,\ a=S/b$，把各单位侧的平方根用中国剩余定理拼接，再使 $aT\mid t$。这个局部表述允许 $t=0$，没有要求 $t\mid G$ 或 $0<x\le U$。

在实际候选上还有

$$
 x\equiv0\pmod{\operatorname{lcm}(S/Z_1,T^2)},\qquad
 x\equiv R\pmod{S/Z_0}.
$$

[RayAnchor](../LeanSmallProblems/Erdos677/RayAnchor.lean) 允许把原生模数 $m\mid S$ 的多项式乘以 $S/m$ 后按 (3) 处理。额外的 $ux\equiv v\bmod m$ 可保留原精度，先检验 $\gcd(u,m)\mid v$，按贝祖系数得到模 $m/\gcd(u,m)$ 的类。每次合并两个剩余类都要求两余数之差被两模数的最大公因数整除，合并模数为最小公倍数。外部多项式模数不整除 $S$ 时，不能将其全部信息压入 (3)。

## 3. 为什么需要更高精度

[RayScaledPoly](../LeanSmallProblems/Erdos677/RayScaledPoly.lean) 令 $\epsilon=k\bmod2$，取下式的本原部分 $P$，

$$
 B q^\epsilon\prod_i(q^2G^2-\tau_i^2X)-A p^\epsilon\prod_i(p^2G^2-\tau_i^2X).
$$

碰撞必有 $P(x)=0,\ P(0)\ne0$。对任意 $d_i\mid\gcd(G,\tau_i)$，所有系数可同时约去周期差的公共因子 $r$ 和 $\prod_i d_i^2$，各部分之间无需互素。这个同一多项式适用于固定方向的全部尺度。

[系数展开](erdos677-primitive-link.md) 得到逐系数同余

$$
 P(X)\equiv cX^{h-1}(X-R)\pmod S,\qquad \gcd(c,S)=1.                     \tag{4}
$$

这就是 $linearTail$ 的一个证书。当 $k\ge4$ 时它立即说明 $S\mid x(x-R)$ 已经蕴含 $S\mid P(x)$。在 (3) 中仅仅加上这个 $P$ 毫无节省。反过来，若 $\ell\mid S,\ \ell\nmid R$，则 $P'(R)\equiv cR^{h-1}\ne0\bmod\ell$。若 $S\nmid x$，取 (2) 中 $b$ 的任一素因子就得到这样的 $\ell$ 以及 $x\equiv R\bmod\ell$。这解释了第 1 节的单素数恢复。式 (4) 的推导为纸笔，从一般证书到导数非零和恢复已经 Lean 核验。

给任意合并后的剩余类 $x\equiv r_0\bmod M$，其中 $M>0$，令 $d=\gcd(P'(r_0),M)$。由[RayLiftStep](../LeanSmallProblems/Erdos677/RayLiftStep.lean)，此类中存在 $P(x)\equiv0\bmod M^2$ 的解，当且仅当

$$
 Md\mid P(r_0).
$$

设 $aP'(r_0)+bM=d$。通过时所有解恰为

$$
 x\equiv r_1=r_0-aP(r_0)/d\pmod{M(M/d)} .
$$

这是将 $P(r_0+Mz)$ 取模 $M^2$ 后精确求解线性同余。若存在整数根则每一步都可继续。令 $M_0=M$，下一步的导数公因数保持为 $d$，所以

$$
 M_j=d(M/d)^{2^j}.
$$

当 $d<M$ 时，在整个初始类里至多一个整数根，负根也包括在内。给定 $0<x\le U<M_j$ 后直接取 $r_j\bmod M_j$ 即为唯一可能值。若 $d=M$ 且 $M\le U$，只获得 $M^2\mid P(r_0)$ 的必要检验，不能声称恢复成功。

[RayRecover](../LeanSmallProblems/Erdos677/RayRecover.lean) 的 $joint\_recovery$ 把分解、附加条件、原精度同余及提升接到同一 $t$ 上。$prime\_anchor$ 给出奇素数长度、系数 $1:2$ 时的一类具体外部同余。若测试 $\ell^f\mid S$ 属于单位侧失败，$force\_of\_failed$ 证明 **$S$ 中的整个 $\ell$ 幂都必须整除 $x$**，即使 $f$ 只是一位。任意多个失败幂的最小公倍数 $V$ 因而满足

$$
 V\mid x,\qquad V\mid\gcd(G^2,|P(0)|),\qquad V\le U .
$$

任一项不可能即可排除整方向。合并时可以加入任何已证明的必要条件。对于 $S$ 外的素数，须先独立求出允许的类再合并，不可直接套用这个失败判据。

## 4. 用双侧实数界消除共同尺度的不相容性

[RayScaleBand](../LeanSmallProblems/Erdos677/RayScaleBand.lean) 在固定 $k,A,B,p,q$ 且 $\gcd(p,q)=1$ 时，令 $b$ 是首次越界整数。若 $k\le6q$，只需两中心的奇偶、$k<qg$ 及
$$
 b\le g^2,\qquad 3q^2(g^2-b)<2(k-1)(k-2)
$$
就至多有一个尺度。可从 $a=\max(\lfloor k/q\rfloor+1,1+\lfloor\sqrt{\max(b-1,0)}\rfloor)$ 及其后继按奇偶性直接读出。此时对同一基础集合，任何非空族关于 $g$ 的附加条件逐项可行当且仅当同时可行。真实碰撞有 $q<p\le4q$，任一 $d\ge k$ 整除 $p-q$ 或 $p+q$ 已经足够启动这一结论。

更弱的门槛是 $(k-1)(k-2)\le6q^2a$。若连这个门槛也未达到，[跨素数尺度 §5](erdos677-linked-scales.md) 纸笔推出 $q<k/6,\ n<k^2/(12q),\ m<k^2/(3q)+k/6$。[高度下界](erdos677-low-gap.md)已在纸笔上排除这个缺口。直接读出 $g$ 与排除该 $g$ 仍是两个不同的目标。

## 5. 剩余难点和查重

* [整块单位的逐位提升](erdos677-next-unit.md)对奇素数幂长度 $k=\lambda^e$，在 $\lambda\ge5$、$A:B=1:2$、$\nu_\lambda(g)=e-1$ 及指定非平凡方向下，结合[本原多项式 §5](erdos677-primitive-link.md)得到模 $\lambda$ 的单位平方中恰有一个根。在通过首位检验的 $N_0=\lfloor(\lambda+1)/4\rfloor$ 个方向类中，至多 $O(N_0^{2/3})$ 个可能是重根。这里 $\lambda\nmid S$，该精度与旧模数独立。
* [跨素数尺度](erdos677-linked-scales.md)构造了任意大的最小不相容族。每个真子族各有真实区间见证，通过相同方向、真实系数、全部旧联合平方同余，连分数子族还通过平方上界，但所有指定素数没有共同尺度。连分数子族的见证全部违反双侧平方界的严格上端。仅加单向实数逼近界时的情形仍待研究。两项构造及 (4) 均为纸笔。
* 下一步优先将 (4) 的一般系数整除形式化，再在零分支上把 $gD\mid\prod_\ell\ell^{\lfloor\nu_\ell(C_k)/2\rfloor}$ 用于排除由双侧界读出的唯一尺度。单位分支可对同一解的全部有效素数比较恢复值。唯一性没有排除第一个候选，还需要证明它至少违反一条真实区间条件。此处没有固定 $k$ 逐项枚举。

2026-12-27 复核了[已有文献核对记录](erdos677-literature.md)、Danesh–Bianchetti [定理 26](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) 的平方斜率多项式与常数项整除，以及本地 formal-conjectures 的开放陈述。平方变量和常数项取因子的思路已有重合，此处使用 $x=(G/g)^2$ 与联合模数。提升沿用 Hensel 方法，参见 [Mathlib 的素数进版本](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Padics/Hensel.html)。直接复用 Mathlib 的多项式本原部分、差商整除、二阶 Taylor 余项和中国剩余定理。没有据此作首创性声明。

[本次代码](https://github.com/WSGMReallyAi/lean-small-problems/commit/76d33de85f66a99a9e0be9182aaf88f52208bfda)及[尺度恢复补充](https://github.com/WSGMReallyAi/lean-small-problems/commit/6d0787a40245843a64e9497f460c36d956772642)共含十个新模块和统一入口。目标构建通过，71 条公开定理逐条检查仅依赖标准三公理。Lean MCP 的 lean_diagnostic_messages 对十个模块与统一入口均返回完整成功、无诊断。三次批处理在返回结果后的 Python 异步清理中均打印 Event loop is closed。原题 [erdos_677](../LeanSmallProblems/Erdos677.lean) 仍含原有的 sorry。
