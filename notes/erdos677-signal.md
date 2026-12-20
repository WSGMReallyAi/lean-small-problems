# Erdős 677 任意区域的同余、删线判据和失败格子

沿用[周期系数笔记](erdos677-state.md)的条件 $m\ge n+k,\ k\ge1$。下文简记 $P_a=P(a,k)$、$M_a=M(a,k)$、$L=\operatorname{lcm}(1,\ldots,k)$、$F=(k-1)!$。这里的 $F$ 是常数，与反向递推列 $F_j$ 区分。目标仍是排除 $M_m=M_n$。

## 1. 两个区域提供什么信息

令 $c_a=P_a/M_a$。用 $c_n:c_m$ 约分得到周期系数 $A:B$，它们在核验相等前就可由起点余数得到。另令

$$
G=\gcd(P_m,P_n),\qquad C=P_n/G,\qquad D=P_m/G.
$$

$C,D$ 始终互素并满足 $C P_m=D P_n$，但一般不等于 $A,B$。本节先允许任意测试系数 $a,b\in\mathbb N$，并定义一个整数差

$$
\Delta(a,b)=aD-bC.
$$

对于格子 $z=(i,j)$，令 $x=m+i,y=n+j,\ g=\gcd(x,y),\ U_z=g/\gcd(g,L)$。写 $c_i^*=(-1)^{i-1}\binom{k-1}{i-1}$，把 $(c_j^*x,c_i^*y)$ 同除以正最大公因数得到 $(h_z,l_z)$。当且仅当 $U_z\mid ah_z-bl_z$ 时称这个格子通过。区域 $S\subseteq [1,k]^2$ 的总乘积和通过部分记为

$$
W_S=\prod_{z\in S}U_z,\qquad
Q_S(a,b)=\prod_{z\in S}\gcd(U_z,|ah_z-bl_z|).
$$

即便一个格子没通过，$Q_S$ 也保留其中通过的素数幂。[Signal](../LeanSmallProblems/Erdos677/Signal.lean) 的 score_eq、fits_iff、product_test 证明

$$
\boxed{Q_S(a,b)=\gcd(W_S,|\Delta(a,b)|)},\qquad
\boxed{S\text{ 全部通过}\iff W_S\mid\Delta(a,b)
\iff GW_S\mid aP_m-bP_n.} \tag{1}
$$

证明只用 $C P_m=D P_n$，将上一轮的局部同余作用于 $(C,D)$，再用两对互素向量传递线性式的公因数。最后利用不同格子的 $U_z$ 两两互素。整个过程不假定 $M_m=M_n$。

**这修正了先前对独立性的判断。** 不交区域的模数可以相乘，但它们都在检验同一个 $\Delta$。全表总存在一个通过所有同余的系数对 $(C,D)$。单靠不同区域分别识别系数，不能保证发生矛盾。要利用周期系数的额外限制。对于 $a=A,b=B$，有

$$
\Delta(A,B)=0\iff A P_m=B P_n\iff M_m=M_n.
$$

因此要攻克的问题变成了排除这个特定的零值。将两组数据合并为 $W_S,Q_S$ 能精确保留是否通过和通过的总因子，不保留具体哪些格子失败。

## 2. 如何从同余反推出相等

以下 $W$ 为全矩阵的 $W_S$，$Q_S=Q_S(A,B)$。记 $H=\gcd(M_m,M_n)$。每个长度为 $k$ 的窗口都含 $1,\dots,k$ 中每个数的倍数，故 $L\mid H$。对每个整除 $H$ 的素数幂，两段各有一个成员被它整除。因此全矩阵的格子公因数的最小公倍数正好是 $H$，去掉公共小因子即得

$$
\boxed{LW=H,\qquad FW\mid G.} \tag{2}
$$

第二式用已有的 $P_a t_a=F M_a,\ t_a\mid L$。两式均不要求相等。若相等，则还有必要条件

$$
\mathcal L:\quad P_m\le F L W,\qquad A<B. \tag{3}
$$

下文 $\mathcal L$ 仅指式中的大小不等式，系数顺序另列。由 (1)(2)，$FW Q_S\mid AP_m-BP_n$。因 $P_n<P_m$，若 $A<B$ 且 $BP_m\le FWQ_S$，则两个正整数 $AP_m,BP_n$ 都严格小于模数，只能相等。

由此得到两种用法。

- **先看全局大小。** 若 $W_S\ge LB$，原等式成立当且仅当 $\mathcal L$ 成立、$A<B$ 且 $S$ 全部通过。这是 [Threshold.test](../LeanSmallProblems/Erdos677/Threshold.lean)。更一般地，若 $\mathcal L$ 和 $A<B$ 成立而两段不等，则任意区域都满足 $Q_S<LB$，这是 lift_score 的直接逆否推论。
- **只看保留格子。** 定义条件 $\mathcal E(S)$ 为
  $$
  A<B,\qquad BP_m\le F W_S Q_S. \tag{4}
  $$
  因 $W_S\mid W$，(4) 总是足以推出相等。这里需要区间输入、乘积与周期系数，但不用计算被删格子的 $U_z$，也不用预先核验 $\mathcal L$。

## 3. 删除后何时仍为充要条件

令 $R=[1,k]^2\setminus S$。如果在相等假设下可保证 $W_R\le J$，则

$$
 F L^2 B J^2\le P_m
 \quad\Longrightarrow\quad
 \big(M_m=M_n\iff\mathcal E(S)\big). \tag{5}
$$

相等时由 (3) 得 $P_m\le FL W_S J$，两边平方再代入门槛即可得 $BP_m\le F W_S^2$，此时 $Q_S=W_S$。反向由 §2 已证。[Erase](../LeanSmallProblems/Erdos677/Erase.lean) 还给出不含 $B$ 的充分门槛 $FL^3J^2\le(m+1)^k$。不删格时，$m+1\ge64k$ 就足够，因为 $L\le4^k$ 且 $F\le k^k$。

若被删格可由 $t$ 条直线覆盖，直线 $ai+bj=c$ 上每格的 $U_z$ 都整除 $|am+bn+c|$。每条线对应的这个整数在 $1$ 和 $3(m+1)$ 之间时，可取 $J=(3(m+1))^t$。行、列、正反对角线都满足这个范围，允许混用。故 $2t<k$ 时，[Regions](../LeanSmallProblems/Erdos677/Regions.lean) 给出的一个充分门槛为

$$
(m+1)^{k-2t}\ge F L^3\,3^{2t}.
$$

只删行时，这覆盖任意保留过半行的选择，门槛随删行数改变。这是信息充分性结论，未比较实际运行时间。若先检查 $\mathcal L$，则 region_test 只须 $FL^3 J\le P_m$，此时相等当且仅当 $\mathcal L$、$A<B$ 和保留区域全部通过同时成立。

## 4. 单行与完美匹配

**单行。** [OneRow.single](../LeanSmallProblems/Erdos677/OneRow.lean) 证明对任意 $i\in[1,k]$，若 $m+i\ge L^3$，则

$$
M_m=M_n\iff\mathcal L\ \land\ A<B\ \land\ \text{第 }i\text{ 行全部通过}.
$$

为看出阶乘为什么能消掉，令 $\gamma=\gcd(c_m,c_n)$，则 $c_m=\gamma B$。由 $c_a t_a=F,\ t_a\mid L$，有 $F\mid L\gamma$。若 $\mathcal L$ 成立，则 $\gamma B M_m\le FH\le L\gamma H$，从而对 $u=M_m/H$ 有 $Bu\le L$。又 $x=m+i\mid uM_n$，故 $x\mid u\gcd(x,M_n)$。这一行的乘积 $W_i$ 满足 $\gcd(x,M_n)\mid L W_i$。于是

$$
B(m+i)\le L^2 W_i.
$$

门槛保证 $W_i\ge LB$，可用 §2 的第一种检验。单行结论仍需全局大小条件，不能把它误读成仅凭一行就能判断相等。

**完美匹配。** [Failure](../LeanSmallProblems/Erdos677/Failure.lean) 证明，若

$$
 F L^3 (m+k)^{k-1}\le P_m, \qquad \mathcal L,\qquad A<B, \tag{6}
$$

则有以下二选一。

1. 两段最小公倍数相等，所有格子都通过。
2. 两段最小公倍数不同，失败格子中可选出 $k$ 个，行列均不重复。

证明用 Hall 定理。若存在一组行 $I$，其失败格子只落在少于 $|I|$ 个列组成的集合 $J$ 中，则 $I\times([1,k]\setminus J)$ 全部通过。它的补集由至多 $k-1$ 行或列覆盖，每条对应整数至多为 $m+k$。由 §3 的 region_test 反推相等，矛盾。这也说明在 (6) 下，任意行数与列数之和大于 $k$ 的矩形都可以用来检验相等。

## 5. 仍缺什么

这给出了从局部同余回到原问题的充分条件，尚未证明对每个允许的区间对必有一个格子失败或全局必要条件不成立。尤其不能在假定相等后无条件使用失败格子的匹配定理。其非相等分支明确需要 $M_m\ne M_n$。另一条不能忽略的限制是，取整张表时 $LW$ 就是两段最小公倍数的最大公因数，计算它未必比原问题更简单。

继续研究时可以直接利用 §4 的单行形式。固定 $k$ 和两个起点的余数后，$A,B$ 已确定。在 $\mathcal L$ 范围内，尝试只用某个选定成员的因子分布与带符号二项式系数证明该行不能全部通过，避免重复使用同一个 $\Delta$ 作为独立约束。
