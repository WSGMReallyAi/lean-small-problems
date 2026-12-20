# Erdős 677 同一格的正反窗口与素数幂拆分

后续见[邻项的最优余因子](erdos677-carry.md)。已把普通代价和按原检验加权的代价分别优化。

## 1. 问题与结论

取 $m\ge n+k,\ k\ge2$，记 $P(z,k)$ 和 $M(z,k)$ 分别为 $(z,z+k]$ 中整数的乘积和最小公倍数。设

$$
d=m-n,\qquad X=m+n+k+1,\qquad L=\operatorname{lcm}(1,\ldots,k),\qquad H=L^3(m+n+2k).
$$

研究相等 $M(m,k)=M(n,k)$ 的必要条件。正反窗口要共用同一组 $A,B$，满足

$$
0<A<B,\quad B\mid L,\qquad A P(m,k)=B P(n,k).
$$

[已有的乘积比引理](../LeanSmallProblems/Erdos677/Packets.lean)仅需 $M(m,\ell)\mid M(n,k),\ \ell\ge k$。下文的精确公式只用乘积恒等式和 $A>0$。素数幂排除与高度界另用最小公倍数相等。

- [Forms](../LeanSmallProblems/Erdos677/Forms.lean) 给出对所有整数斜率的最大公因数等式，允许窗口任意移动。包含正向与反向商，也允许系数相消。
- [Lift](../LeanSmallProblems/Erdos677/Lift.lean) 限制同一素数幂同时出现在窗口共同因子与商中的重数。
- [Neighbors](../LeanSmallProblems/Erdos677/Neighbors.lean) 排除间距两邻项分别含有超界素数幂的情形。偶数长度对反向两邻项也成立。若两边各除去一个素数幂后余因子不超过 $C_0$，则有显式高度上界。

## 2. 任意整数斜率的等式

沿用一基格子编号 $1\le i,j\le k$。令

$$
x=m+i,\quad y=n+j,\quad g=\gcd(x,y),\quad U=U_{ij}=g/\gcd(g,L),\quad
c_i=(-1)^{i-1}\binom{k-1}{i-1}.
$$

把有符号的系数对约成互素整数

$$
r=\gcd(Ac_j,Bc_i)>0,\qquad a=Ac_j/r,\qquad b=Bc_i/r.
$$

对任意整数 $s$，取 $D=|x+s y|$。任取包含 $y$ 的左窗口 $(z,z+l]$，只需 $l\le k$。记

$$
G=\gcd(D,M(z,l)),\qquad R=D/G.
$$

则 [slope](../LeanSmallProblems/Erdos677/Forms.lean) 证明

$$
\boxed{\gcd(U,R)=\gcd(U,|b+s a|)}. \tag{1}
$$

固定这一格时，右端与窗口起点和长度无关。取 $s=-1$ 和 $s=1$，对原正反窗口得到

$$
\gcd(U,\rho_{i-j})=\gcd(U,|b-a|),\qquad
\gcd(U,\sigma_{i+j-k-1})=\gcd(U,|b+a|).
$$

这里 $R$ 统称窗口约化商。沿用[正向递推](erdos677-diagonal.md)的记号，原商 $R_\delta=\rho_\delta\gcd(G_\delta,L)$，上式用的是 $\rho_\delta$。两式分别适用各自的窗口。若 $b+s a=0$，该式给出 $U\mid R$。若 $b+s a\ne0$，则共享因子至多为 $|b+s a|$。分清这两种情形是应用上界的关键。

**证明。** 令 $T(z)=k\binom{z+k}{k}$。[member_unit](../LeanSmallProblems/Erdos677/Overlap.lean) 将原来的模 $U^2$ 展开写成

$$
c_i T(m)=x v,\quad c_j T(n)=y w,\qquad v\equiv w\equiv1\pmod U.
$$

因此一次同余保留了整个模数 $gU$。由 $A T(m)=B T(n)$ 得 $Ac_j x v=Bc_i y w$。先在整数等式中除去 $rg$，再取模，得到

$$
a(x/g)\equiv b(y/g)\pmod U.
$$

若先取模再除 $r$，可能损失与 $r$ 共有的素因子。令 $x'=x/g,\ y'=y/g$。两对 $(x',y')$ 和 $(b,a)$ 都互素。对任意 $h\mid U$ 与整数 $\alpha,\beta$，若 $h\mid\alpha x'+\beta y'$，则 $h$ 同时整除 $x'(\alpha b+\beta a)$ 和 $y'(\alpha b+\beta a)$，从而整除 $\alpha b+\beta a$。交换两对得到逆向结论。故

$$
\gcd(U,|\alpha x'+\beta y'|)=\gcd(U,|\alpha b+\beta a|).
$$

这是 forms_eq 与 primitive 的组合。取 $(\alpha,\beta)=(1,s)$，左侧第二项是 $D/g$。

最后 $\gcd(D,y)=g$ 且 $g\mid G$。若 $p\mid U$，令 $p^f$ 是整除 $g$ 的最高 $p$ 幂，则 $p^f>k$。若又有 $p\mid G/g$，则窗口中某个成员能被 $p^{f+1}$ 整除。它与 $y$ 都被 $p^f$ 整除，间距小于 $k$，只能相同。这会给出 $p^{f+1}\mid\gcd(D,y)$，矛盾。于是 $\gcd(U,G/g)=1$，从 $D/g=(G/g)R$ 得到 (1)。这一步由 window_coprime 和 window_eq 核验。

**合并任意多格。** 取同一 $s,D,z,l$ 下的任意格子子集 $S$，每格都满足 $|x+s y|=D$ 且 $y$ 属于这个窗口。利用各格的 $U$ 两两互素，line_eq 给出

$$
\gcd\left(\prod_{(i,j)\in S}U_{ij},R\right)
=\prod_{(i,j)\in S}\gcd(U_{ij},|b_{ij}+s a_{ij}|).
$$

Lean 的局部系数函数使用零基下标，line_eq 的集合与原有 grid 一样使用一基下标。

## 3. 共享重数与相邻窗口

差线取 $x-y=D$ 且 $i+j$ 为奇，和线取 $x+y=D$ 且 $i+j$ 为偶。此时取绝对值后，未约分的系数给出正整数

$$
w_{ij}=A\binom{k-1}{j-1}+B\binom{k-1}{i-1}\le 2L^2.
$$

假设窗口中每个成员都能这样配对。若素数幂 $p^e$ 同时整除 $G,R$，则可取窗口中 $p^e\mid y$ 的一格，且 $p^e\mid g$。由 (1) 得 $p^e/\gcd(p^e,L)\mid w_{ij}$。Lift 中用未约分的同余直接证明同一结论，不需要先证明 (1)。由 split_weight、window_dvd、shared_bound 得

$$
p^e\mid Lw_{ij},\qquad p\le 2L^2,\qquad p^e\le 2L^3\quad(e\ge1).
$$

同时 $\gcd(G,R)$ 整除 $L$ 乘以各可用权重的最小公倍数。这里 $2L^3$ 限制的是单个共享素数幂，不能直接用来限制整个 $\gcd(G,R)$。

设 $Q=p^e\mid D$，称它满足本节的排除条件，当且仅当

$$
Q^2>H,\qquad e=1\ \text{或}\ p>2L^2\ \text{或}\ Q^2>4L^6H. \tag{2}
$$

若相等成立，且窗口在左区间内，则 $R^2>H$。证明如下。令 $u=\gcd(Q,G),v=Q/u$，则 $u\mid G,v\mid R$。由已有的 power_square 得 $u^2\le H$。若 $R^2\le H$ 则 $v^2\le H$，所以 $u,v$ 都大于 $1$，排除 $e=1$。它们都是同一素数的幂，较小者同时整除 $G,R$，故 $p\le2L^2$ 且 $\min(u,v)\le2L^3$。这给出 $Q^2\le4L^6 H$，与 (2) 矛盾。

取 $Y=d$，或在 $k$ 为偶数时取 $Y=X$。相等时对应的两个商之积至多 $H$。正向用 small_product。反向用 sum_bound 及 $\gcd(\sigma_{-1},\sigma_1)\mid 2$，得到 sum_product。故 **$Y-1,Y+1$ 不可能各有一个满足 (2) 的素数幂因子**。两边的底数与指数可以独立选取。奇数 $k$ 的反向邻项可能出现系数相消，(1) 仍成立，新的排除条件在该方向未覆盖奇数长度。原有的[大素数排除](../LeanSmallProblems/Erdos677/Pivot.lean)仍适用于所有 $k\ge2$。

## 4. 余因子与高度

若 $p^e\mid Y-1,\ q^f\mid Y+1$，各自的余因子都不超过 $C_0$，令 $Z=2Lk$（$Y=d$）或 $Z=1$（$Y=X$）。由 cofactor_height，相等必有

$$
\boxed{X\le 32 Z^2 C_0^2 L^9.}
$$

因为至少一边所选的幂 $Q$ 不满足 (2)，所以 $Q^2\le 4L^6H$。由 $X\le ZY\le 2ZC_0Q$ 与 $H\le 2L^3X$，平方后约去 $X$ 即得。特别地，两邻项都是素数幂时可取 $C_0=1$。两项都是素数时，原先 twin_height 的常数更好。

## 5. 尚缺什么

公式 (1) 对所有格、所有整数斜率精确成立，但 $U_{ij}$ 本身仍未知。若邻项由许多不同的素数幂组成，可能没有一个幂达到 (2) 的门槛，余因子也会随高度增长。尚不能从上述条件推出一般矛盾。下一步可把 line_eq 代入正反递推，研究多条线共享同一 $A/B$ 时各个商能否同时满足整除条件，特别要保留 $b+s a=0$ 的格子。
