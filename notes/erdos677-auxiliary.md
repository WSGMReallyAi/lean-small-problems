# Erdős 677 的最优辅助系数与共同尺度

2026-12-26。沿用[缺失乘积](erdos677-deficit.md)和[文献核对](erdos677-literature.md)的记号。原题仍开放。此次给出精确值域、可计算的选参公式和构造无法成功的判据。

## 1. 哪一部分可以由辅助系数解决

记 $P_a=\prod_{i=1}^k(a+i)$，$M_a=\operatorname{lcm}_{1\le i\le k}(a+i)$。固定周期系数
$A=\mathrm{coef}(n,m,k)$，$B=\mathrm{coef}(m,n,k)$。记

$$
G=\gcd(P_m,P_n),\quad C=P_n/G,\quad D=P_m/G,\quad
\delta=CB-DA,\quad R=|\delta|.
$$

$A,B$ 正且互素，$C,D$ 亦然。对任意保留格集 $S$，设 $W_S$ 为格子模数的乘积，$\mathcal D_S(x,y)$ 为辅助系数的缺失乘积。以
$$
P_S(x,y)=\mathcal D_S(x,y)|xB-yA|
$$
记[行列式排除判据](../LeanSmallProblems/Erdos677/Separation.lean)的左端，须同时满足 $0<P_S<W_S$。

[Auxiliary.lean](../LeanSmallProblems/Erdos677/Auxiliary.lean) 的 lower、optimal、strict_iff 给出

$$
\{P_S(x,y):x,y>0\}=\gcd(W_S,R)\,\mathbb N,\qquad
\exists x,y:\ 0<P_S<W_S\quad\Longleftrightarrow\quad W_S\nmid\delta .
$$

这里 $\mathbb N$ 含零。右侧也等价于周期系数在 $S$ 内至少有一格失败。最小正值可由在 $S$ 上全通过的正系数对达到。即使允许辅助系数部分失败，也无法再减小最小正值。若周期系数全通过，最小正值恰好为 $W_S$，严格不等式无解。取任意区域、任意多组辅助系数均无法绕开全表通过的情形。空集也符合公式。

## 2. 任意有限多个附加线性条件

允许任意数量的齐次线性同余 $q_i\mid u_i x+v_i y$，其中 $q_i>0$，$u_i,v_i$ 是有符号整数，要求真实约分比 $(C,D)$ 通过每个同余。[Probe.lean](../LeanSmallProblems/Erdos677/Probe.lean) 的 Probe.reduce 用 $\gcd(C,D)=1$ 证明单个条件恰好等价于
$$
h_i\mid xD-yC,\qquad h_i=q_i/\gcd(q_i,u_i,v_i).
$$
用两个原线性式消元得到 $q_i$ 同时整除 $u_i(xD-yC)$ 和 $v_i(xD-yC)$，反向用 $C,D$ 的 Bézout 等式。于是合并模数为
$$M=\operatorname{lcm}(W_S,h_1,\ldots,h_l).$$

对要求所有附加检验通过的辅助系数，原格子仍允许部分失败。所有可达代价恰为
$$\boxed{\gcd(M,R)\,\mathbb N}.$$
证明下界时，把辅助系数同乘缺失乘积即通过所有格子，线性条件仍然成立。该对的行列式必须是 $\gcd(M,R)$ 的倍数。反方向为下面的显式构造。注意严格比较仍然使用 $W_S$，不能将右端擅自换成 $M$。增加通过条件只能保持或增大最小正值。

### 可执行公式

对 $g=\gcd(M,R)$，求 $sA+tB=1$ 和 $uM+v\delta=g$。给任意整数 $l$，置
$$
a=l(vC+Mut),\qquad b=l(vD-Mus),\qquad j=|a|+|b|+1,
$$
$$\boxed{(x,y)=(a,b)+Mj(A,B)}.$$
两坐标严格为正，$M\mid xD-yC$，且 $xB-yA=lg$。取 $l=1$ 即可。这里未额外要求辅助系数互素或有预设上界。

[Universal.lean](../LeanSmallProblems/Erdos677/Universal.lean) 中可直接调用 Erdos677.Auxiliary.solve m n k S I。I 是 Query 的有限集。solve_spec 证明返回的正系数对能通过全部附加检验和保留格子，其代价为正且整除任何其他通过附加检验的正系数对的代价。实现只需有限乘积、最小公倍数与扩展欧几里得运算，无需遍历候选系数。

## 3. 如何同时读取尺度、正反窗口

[WindowProbe.lean](../LeanSmallProblems/Erdos677/WindowProbe.lean) 提供下列输入。正反窗口共同假设 $m>n+k$，边界 $m=n+k$ 已由基础模块独立排除。

* commonScale Z 对任意 $Z>0$ 检验 $xP_{m\bmod Z}\equiv yP_{n\bmod Z}\pmod Z$。从共同尺度下的乘积余数得到有效模数 $Z/\gcd(Z,G)$。取 $Z=Gq$ 就能指定任意有效模数 $q>0$。该检验不要求旧的逐行小余量条件，也没有证明旧条件总能满足。
* forward plus t j 读取 $E_j(x,y)$ 对 $d+t$ 或 $d-t$ 的窗口商的整除，$d=m-n$。
* backward plus t j 读取 $F_j(x,y)$ 对 $X+t$ 或 $X-t$ 的窗口商的整除，$X=m+n+k+1$。

两方向都允许 $0\le t\le k,\ j\ge t$，符号由 plus 指定。窗口商采用 Diagonal.residual 的原定义。Query.sound 直接调用 Recurrence 和 Reflect 的整除结论。无需假定最小公倍数相等，因为 $P_m C=P_n D$ 恒成立。

## 4. 所有正整数尺度及无限多个窗口

通过所有正整数尺度当且仅当 $xP_m=yP_n$，故辅助系数只能是 $(C,D)$ 的非负整数倍。它们自动通过全部正反窗口。零倍给零代价。当 $R>0$ 时最小正代价为 $R$，当 $R=0$ 时没有正代价。

Erdos677.Auxiliary.one_scale证明量词可以交换。若每个正整数尺度单独都有一组系数给出严格证书，则存在同一组系数对所有尺度及窗口同时给出严格证书。无需假定系数集合紧。只要取 $T=R$（若 $R=0$ 则取 $T=W_S$），检验一次尺度 $Z=GT$。此时 $T$ 整除该尺度下任何辅助对的行列式，严格证书迫使 $0<R<W_S$。反向直接取 $(C,D)$。该论断针对所有正整数尺度，任意给定的稀疏子族没有此处的选尺度保证。

## 5. 不预设两段不等的高度上界

令 $W=W_{\rm grid}$，$L=\operatorname{lcm}(1,\ldots,k)$，$F=(k-1)!$。对 $k>0,m\ge n+k$，[AuxBound.lean](../LeanSmallProblems/Erdos677/AuxBound.lean) 证明
$$FWR\le4^kP_m.$$
利用 $FW\mid G$，$A,B\le4^k$ 与 $GR=|BP_n-AP_m|$ 即得。再用 $2^k FL<(3k)^k$，得到任意正整数 $c$ 的两个版本。

| 条件 | 结论 |
|---|---|
| $(m+1)^k\le FLW$ 且 $24ck(m+k)\le(m+1)^2$，后者可由 $m+1\ge(24c+1)k$ 保证 | $c^k R<W$ |
| $P_m\le FLW$ 且 $m+1\ge24ck$ | $c^k R<W$ |

这些上界不需要预设 $M_m\ne M_n$。在 $m>n+k$ 时，同一对 $(C,D)$ 可用于所有删去部分乘积至多 $c^k$ 的保留区域。如果任一共同尺度或窗口对周期系数失败，trigger 给出这对系数的同时严格证书。

仍有 $R=0\iff M_m=M_n$。所以单纯优化辅助系数无法独立排除最后一种配置。找到任何独立的正下界 $R\ge1$ 仍是本题实质难点。

## 6. 可直接使用的文献限制

通过 alphaXiv 检索并核对 Sarvesh Kapre 的 [Separation and prime powers in disjoint blocks with equal least common multiples](https://hexagonmath.org/2612.05245) 推论 2。该推论依赖作者的有限计算，本轮没有复算。沿用[既有文献笔记](erdos677-literature.md)的界，未检索到给出一般非零证明的结果。

[SlopeProbe.lean](../LeanSmallProblems/Erdos677/SlopeProbe.lean) 独立证明，若发生碰撞且
$$
 B[t(m+1)]^k\le A[s(m+k)]^k,\qquad
 A[s(m+1)]^k\le B[t(m+k)]^k,
$$
则 $t(m+1)\le s(n+k)$ 且 $s(n+1)\le t(m+k)$。证明使用 $(m+i)/(n+i)$ 随 $i$ 递减及乘积关系。该检验仅用周期对、右起点、长度和所选方向。

Kapre 排除这个区间中互素、$s>t>0$ 且 $s+t\le18$ 或 $s\le9$ 或 $t\le4$ 的方向。slope_certificate 将分数限制作为显式前提 kapreSlopes。在强高度界且 $m+1\ge168k$ 时，命中上述禁止方向可构造同时容许删除乘积至多 $7^k$ 的统一证书。没有证明每个候选都命中某个禁止方向。文献同时给出的 $m\ge179k+10$ 足以覆盖此高度门槛，依赖该下界的使用仍须保留外部输入。

## 7. 核验

六个专题文件接入 All，目标构建通过。37 个新增公开定理及引理的公理输出只有标准公理。SlopeProbe 中的文献前提属于定理参数。没有新增占位证明、枚举或独立复核。原问题入口的占位仍保留。
