# Erdős 677　逐项公因数与任意幂整除

2026-12-30。接续[临界值的平方因子传递](erdos677-abc-center.md) §2 和[格积的共同高度](erdos677-pole-price.md)。一项可复用的改进是先除去求值时各单项共有的最大公因数，再问由原多项式某个因子产生的高次幂还保留多少。

## 任意幂的保留定理


对 $F(T)=\sum c_iT^i\in\mathbb Z[T]$ 与 $F(z)\ne0$，定义
$$
d_F(z)=\gcd_i |c_i z^i|,\qquad
N_F(z)=|F(z)|/d_F(z).
$$
即 $d_F(z)$ 是 $F(zT)$ 的内容，$N_F(z)$ 是它的本原部分在 1 的绝对值。零项不影响最大公因数。由 Gauss 引理，$d_{FJ}=d_Fd_J$，$N_{FJ}=N_FN_J$。故分组与合并完全相容。对整体常数倍不敏感。同时改用 $az$、$a^{\deg F}F(T/a)$ 也不改变 $N$，其中 $a$ 为非零整数。

设 $P(T)=B\prod_{i=1}^s(T-u_i)$，$B,u_i\in\mathbb Z$，$s\ge1$，$D\in\mathbb Z[T]$，$D(u_i)\ne0$。取正整数 $e$。若
$$
D(T)^e\mid F(P(T))\quad\text{在 }\mathbb Z[T]\text{ 中},\qquad
z=P(x)\ne0,\quad F(z)\ne0,\quad x\in\mathbb Z,
$$
则令 $L_D=\operatorname{lcm}_i|D(u_i)|$，有
$$
D(x)^e\mid L_D^e N_F(z),\qquad
\left(\frac{|D(x)|}{\gcd(|D(x)|,L_D)}\right)^e\mid N_F(z).
$$
不要求 $F$ 无重，不要求 $P$ 的根等距，不要求 $L_D$ 和任何真取值互素。

**证明。** 取 $m=\operatorname{lcm}_i|x-u_i|$，$r_i=m/(x-u_i)$，则 $\gcd_i |r_i|=1$，因为对每个素数都有一项达到最大指数。令
$$
U(T)=\prod_i(1+r_iT),\quad R(T)=D(x+mT),\quad G(T)=F(zT).
$$
此时 $P(x+mT)=zU(T)$，$U(0)=1$，故 $G(U(T))=R(T)^e Q(T)$，其中 $Q\in\mathbb Z[T]$。

记 $c=\operatorname{cont}(R)$。若 $n=\deg D$，则 $c\mid r_i^nR(-1/r_i)=r_i^n D(u_i)$。因此 $c\mid r_i^n L_D$ 对每个 $i$ 都成立。用 $\gcd_i|r_i|^n=1$ 得 $c\mid L_D$。这一步正好用到同一段的全部根。Gauss 引理给
$$
d_F(z)=\operatorname{cont} G\ \mid\ \operatorname{cont}(G\circ U)
=c^e\operatorname{cont}(Q)\ \mid\ L_D^e Q(0).
$$
再由 $F(z)=D(x)^e Q(0)$ 即得第一式。逐素数约去与 $L_D$ 重合的部分得第二式。无需把任两份平方当成互素。证毕。

**Lean 范围。** `scale_coeff` 证明缩放后的系数公式。`root_content` 用 $V_i(T)=D(x+(x-u_i)T)$、次数上界和 Bézout 证书控制内容。`preserve_power` 用多项式内容的乘法公式做任意幂转移。`normalized_divisibility` 在同一输入上联合上述环节，结论为第一条整除的带符号版本。代码把换元、原多项式整除、各根代入和幂的 Bézout 关系作为输入。这里选取 $m$ 并生成这些输入、最后的约分与下述临界值应用仍为纸笔。


## 对连续乘积的应用

沿用 $P_k(T)=\prod_{i=1}^k(T+i)$，取 $z=B P_k(x)=A P_k(y)$，$x\ge0$，$y\ge x+k$，$0<A<B$。记 $V$ 为 $P_k$ 的临界值集。按上述临界值笔记的构造，取 $F$ 的根为 $BV\setminus AV$，取 $D$ 的根为 $B P_k(\gamma)$ 落在这个差集的临界点 $\gamma$。两式取本原无重整式。由重数与 Gauss 引理，$D^2\mid F(BP_k)$ 且 $D\mid P_k'$。每个 $-i$ 处有
$$
|D(-i)|\mid |P_k'(-i)|=(i-1)!(k-i)!\mid(k-1)!.
$$
因此 $L_D\mid(k-1)!$。对 $F(z)\ne0$，归一化以后的 $N_F(A P_k(y))$ 仍然含有至少
$$
\left(\frac{|D(x)|}{\gcd(|D(x)|,(k-1)!)}\right)^2
$$
这一平方因子。根都在 $(-k,-1)$，所以这一平方的正平方根至少为 $(x+1)^{\deg D}/(k-1)!$。这个量的来源是连续区间同一批根的导数值。还没有相应的统一上界。

## 直接使用移动多项式估计的限制

另见[独立包的定理](../formalizations/moving-binary-forms/MovingPolynomial.lean)。对全部 $d\ge2$ 次无重整式和有理输入成立的 $(d-1-\eta)h(q)\le \log\operatorname{rad}|n^{d+1}J(q)|+C(d,\eta)(1+\log\|J\|_\infty)$ 中，$q=m/n$ 既约。通用常数必有 $C(d,\eta)\ge d-1-\eta$。取 $J(T)=(T-N)T^{d-1}+1$，$q=N$，$N$ 为充分大正整数。导数的可能零点 $0,(d-1)N/d$ 均非根，$J(N)=1$。除以 $1+\log N$ 后取极限即得。这个例子只针对通用常数。对上面的本原化多项式在 1 处直接使用这个估计，输入高度为零。需要独立控制归一化后所余的平方。

## 其他整数引理与验证

[NormalizedPower.lean](../LeanSmallProblems/Erdos677/NormalizedPower.lean) 另含四条与格权相接的引理。`leading_vanishes` 从截断展开、首项大小、公因数上界与多一层的整除推出首项为零。`upper_mass` 把固定 $k$ 的格包幂界一次推到任意非空整格权。`gap` 和 `simultaneous_gap` 比较有限整数预算，后者允许在选阈值后再选权表和参数。若 $b<ka$，真同值的晚起点 $m$ 充分大，格包权积 $M$、权和 $s>0$，且 $W\le CM$，$m^D\le VT$，$m^{as}(CLT)^b\le m^{Db}$，$C,L,T$ 为正，则 $WL<V$。要用于任何具体辅助多项式，须另外证明这些输入。

独立 Lake 构建本模块及 [All](../LeanSmallProblems/Erdos677/All.lean) 成功。两份源文件的 Lean MCP 均完整返回空诊断，客户端关闭时另有事件循环清理提示。八条声明的公理在三个标准公理以内。未导入独立 ABC 包，未进行新的候选枚举，原题的占位未改。本文的连续乘积专门化与移动常数下界为纸笔推导。
