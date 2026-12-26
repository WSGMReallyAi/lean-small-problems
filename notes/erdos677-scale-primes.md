# Erdős 677 的中心尺度、周期系数与偏移的最高素数幂

接[分段候选表](erdos677-farey.md)第 3、4 节。第 1 节的主要界、第 2 节式 (1) 及式 (2) 的等价形式已用 Lean 证明，其中式 (2) 对应 [RayMoment](../LeanSmallProblems/Erdos677/RayMoment.lean) 的 `moment_test` 和 `moment_exact`。第 3 节式 (3) 可由 [RayLayers.trim_test](../LeanSmallProblems/Erdos677/RayLayers.lean) 特化得到，换元见[逐层检验](erdos677-prime-profile.md)第 4 节。该特化、其余高阶同余、局部充要判据及联合筛为纸笔推导。没有运行枚举。

设 $k\ge3,\ m\ge n+k,\ n\ge0$。沿用 $P_a=\prod_{i=1}^k(a+i)$、$M_a=\operatorname{lcm}_{1\le i\le k}(a+i)$ 和最简正整数比 $A:B=(P_n/M_n):(P_m/M_m)$。写

$$
\begin{gathered}
x=2m+k+1=pg,\qquad y=2n+k+1=qg,\qquad g=\gcd(x,y),\\
d=m-n,\quad X=m+n+k+1,\quad \epsilon=k\bmod2,\quad f=1+\epsilon,\quad h=\lfloor k/2\rfloor,\\
\tau_i=k+1-2i\ (1\le i\le h),\quad
L_*=\operatorname{lcm}_i\tau_i,\quad L=\operatorname{lcm}(1,\ldots,k),\\
D=\gcd(g,L_*),\qquad w=g/D,\qquad v=L_*/D .
\end{gathered}
$$

碰撞 $M_m=M_n$ 等价于 $AP_m=BP_n$。令

$$
\alpha=Ap^\epsilon,\quad \beta=Bq^\epsilon,\quad
\Delta=\beta-\alpha,\quad\Gamma=\beta q^2-\alpha p^2.
$$

碰撞时 $1<p/q<\xi=(B/A)^{1/k}$，故每个整数 $0\le j\le k$ 均有 $Ap^j<Bq^j$。特别是 $\Delta,\Gamma>0$。这里的 $\Delta$ 是消去中心项后的系数差。

## 1. 周期系数和尺度共用的上界

[RayBudget](../LeanSmallProblems/Erdos677/RayBudget.lean) 用 Lean 证明了以下整除和不等式，允许中心表示未完全约分。

先不假设碰撞。[Period.squeeze](../LeanSmallProblems/Erdos677/Period.lean) 已有

$$
 AB\,\gcd(L,\operatorname{lcm}(k,d,X))\mid L.
$$

有 $g\mid 2d$。偶数长度时 $g$ 为奇数，故总有 $g\mid fd$。又 $D\mid L$，所以 $D\mid\gcd(fL,f\operatorname{lcm}(k,d,X))$。合并得

$$
 AB D\mid fL,\qquad
 D\mid L_0:=\gcd\left(L_*,\frac{fL}{AB}\right).
$$

碰撞时 [RayReduced](../LeanSmallProblems/Erdos677/RayReduced.lean) 给出 $w^2\mid\Delta$。于是

$$
 \boxed{
 (ABg)^2\mid(fL)^2\Delta,\qquad
 g^2\mid L_0^2\Delta .
 }
$$

利用 $\Delta\le(B-A)q^\epsilon$ 得

$$
 (ABg)^2\le(fL)^2(B-A)q^\epsilon,\qquad
 g^2\le L_0^2(B-A)q^\epsilon .
$$

由 [RayLower.raw_lower](../LeanSmallProblems/Erdos677/RayLower.lean) 的
$(k^2-1)(B-A)<3kB(\xi y-x)y$ 可知

$$
 \boxed{
 q^{2+\epsilon}(\xi-p/q)>
 \frac{k^2-1}{3kB L_0^2}
 \ \ge\ \frac{(k^2-1)A^2 B}{3k(fL)^2}.
 }
$$

Lean 中 `budget_lower` 和 `budget_core_lower` 分别给出两个严格下界。因为 $L_0\mid L_*$，使用 $L_0$ 不会弱于旧界。仅使用 $fL/(AB)$ 未必比 $L_*$ 小。

直接纸笔推论为 $4A^3 g^2\le(fL)^2 q^\epsilon$，因为 $4A(B-A)\le B^2$。偶数长度特别得到 $2g\le L$，奇数长度则有 $A^3g^3\le L^2y$。这些界不要求预选高度带。它们没有给出只依赖 $k$ 的一般分母上界。

## 2. 两项系数差的公因数

记
$$
 H=\gcd(\Delta,\Gamma)=\gcd(\Delta,\alpha(p^2-q^2)),\qquad
 \delta=\Delta/H,\qquad \gamma=\Gamma/H .
$$

则 $\delta,\gamma$ 是互素正整数。对所有 $j\ge0$，
$H\mid\beta q^{2j}-\alpha p^{2j}$。这是由于
$\beta q^{2j}-\alpha p^{2j}=\Delta q^{2j}-\alpha(p^{2j}-q^{2j})$。因此整族系数差的最大公因数恰好是前两项的最大公因数。

提取中心项后配对原乘积并约去公共因子，可得

$$
 \alpha P(p)=\beta P(q),\qquad
 P(r)=\prod_{i=1}^h\left(v^2-r^2w^2 c_i^2\right),\qquad c_i=L_*/\tau_i.
$$

逐项相减可知 $(p^2-q^2)w^2\mid P(p)-P(q)$，故
$Hw^2\mid\alpha(P(p)-P(q))=\Delta P(q)$。由于 $\gcd(w,v)=1$，有 $\gcd(w,P(q))=1$，所以

$$
 \boxed{w^2\mid\delta,\qquad g^2\mid L_0^2\delta.} \tag{1}
$$

这里先整除 $H$，没有假设 $H$ 与 $w$ 互素。[RayBudget](../LeanSmallProblems/Erdos677/RayBudget.lean) 的 `budget_content_dvd` 和 `budget_content_core` 将 $H$ 写作 $\gcd(\Delta,\alpha(p^2-q^2))$，使用 [RayDigit](../LeanSmallProblems/Erdos677/RayDigit.lean) 中的互素引理，证明了式 (1)。

对 $S=\sum_i c_i^2$，将配对多项式的每项系数直接除以 $H$，再模 $w^4$，利用 $\gcd(v,w)=1$ 得

$$
 \delta v^2\equiv\gamma S w^2\pmod{w^4},
 \qquad
 \gcd(\delta/w^2,w^2)=\gcd(S,w^2). \tag{2}
$$

最后一步用到了 $\gcd(\gamma,\delta)=1$。[RayMoment](../LeanSmallProblems/Erdos677/RayMoment.lean) 的 `moment_test` 和 `moment_exact` 分别证明了式 (2) 两条结论的等价形式。具体地，`strippedDiff` 为 $\delta$，而

$$
 \text{strippedSlope}=\frac{\alpha(p^2-q^2)}H=q^2\delta-\gamma .
$$

`moment_test` 给出 $w^4\mid v^2\delta+w^2(q^2\delta-\gamma)S$，由 (1) 可去掉 $w^2 q^2\delta S$。`moment_exact` 给出 $\gcd(\delta,w^4)=w^2\gcd(S,w^2)$，两边约去 $w^2$ 即得 (2) 的第二式。

以下高阶同余为纸笔推导。记 $e_j$ 为 $c_i^2$ 的第 $j$ 个初等对称多项式，$e_0=1$。对 $0\le r<h$，

$$
 \sum_{j=0}^r(-1)^j
 \frac{\beta q^{2j}-\alpha p^{2j}}H e_j
 v^{2(r-j)} w^{2j}\equiv0\pmod{w^{2(r+1)}} .
$$

这是将完整恰为零的多项式截断，并约去可逆的 $v^{2(h-r)}$。若 $h=1$，式 (2) 中第一个同余甚至是等式。

## 3. 任意尺度指数与偏移的分层

式 (2) 只检验 $w$ 的素因子。若某素数在 $g$ 中的指数等于或低于它在 $L_*$ 中的指数，该素数不出现在 $w$ 中。下面同时处理这三种情形。

### 任意指数的局部同余

对任意素数 $\lambda$，写 $\mu_i=\nu_\lambda(\tau_i)$。记

$$
\begin{aligned}
 u&=\nu_\lambda(L_*)=\max_i\mu_i,\quad
 a=\nu_\lambda(g),\quad l=\min(a,u),\quad b=a-l,\quad z=g/\lambda^l,\\
 J&=\{i:\mu_i=l\},\quad r=\#\{i:\mu_i>l\},\quad
 m_i=\min(\mu_i,l),\quad s_i=\tau_i/\lambda^{m_i}.
\end{aligned}
$$

因此 $\nu_\lambda(z)=b$。当 $r>0$ 时必有 $a<u$，所以 $b=0$ 且 $z$ 为单位。取 $s=p,q$，逐个偏移提出 $\lambda^{2m_i}$，得到

$$
 B_s(T)=\prod_{i=1}^h\big(s_i^2-s^2\lambda^{2(l-m_i)}T\big),\qquad
 \mathcal F(T)=\frac{\beta B_q(T)-\alpha B_p(T)}H.
$$

配对乘积等式在这些变量下恰为 $\mathcal F(z^2)=0$。展开乘积时，每个选择 $j$ 个含 $T$ 项的单项都以 $\beta q^{2j}-\alpha p^{2j}$ 为公因子，因而可在这个单项中直接约去 $H$。特别地 $\mathcal F\in\mathbb Z[T]$，即使 $\lambda\mid H$ 也能在约分后讨论整除。

令 $C=\prod_{\mu_i<l}s_i^2$，它是 $\lambda$ 进单位。定义

$$
 F_{\lambda,l}(T)=
 \frac{\beta q^{2r}\prod_{i\in J}(s_i^2-q^2 T)
       -\alpha p^{2r}\prod_{i\in J}(s_i^2-p^2 T)}H
 \in\mathbb Z[T].
$$

则有

$$
 \mathcal F(T)=C(-T)^r F_{\lambda,l}(T)+\lambda^2 R_l(T),
 \qquad R_l(T)\in\mathbb Z[T].
$$

事实上，$\mu_i<l$ 时含 $T$ 项带有因子 $\lambda^2$，$\mu_i>l$ 时常数项带有因子 $\lambda^2$。保留其余项恰得第一项。上述因子来自偏移本身，约去系数差的 $H$ 后仍保留。若 $r=0$，每个被删去的项都带有 $T$，因此 $R_l(0)=0$。

代入 $T=z^2$。当 $r>0$ 时 $-z^2$ 可逆，当 $r=0$ 时余项可再提出 $z^2$。两者共同给出

$$
 \boxed{F_{\lambda,l}(z^2)\equiv0\pmod{\lambda^{2b+2}}.} \tag{3}
$$

这个必要条件不要求 $\lambda\nmid pq$，也没有约去可能不为单位的偏移乘积。

* $a<u$ 时，$l=a$，(3) 要求多项式在模 $\lambda^2$ 的某个单位平方 $T=z^2$ 处为零。高于第 $a$ 层的偏移在系数中保留 $p^{2r},q^{2r}$。若 $J$ 为空，必要条件简化为 $\lambda^2\mid(\beta q^{2r}-\alpha p^{2r})/H$。
* $a=u$ 时，$r=b=0$，(3) 要求仅保留全部最高偏移后的多项式模 $\lambda^2$ 在某个单位平方处为零。若 $u=0$，全部偏移都在 $J$ 内，故该多项式取值直接等于零。
* $a>u$ 时，$r=0$，$b=a-u\ge1$。所有次数至少二的项都含 $\lambda^{4b}$，其中 $4b\ge2b+2$。约去最高偏移的常数乘积 $\prod_{i\in J}s_i^2$ 得

$$
 \delta\equiv\gamma z^2\sum_{i\in J}s_i^{-2}\pmod{\lambda^{2b+2}}.
$$

### 唯一最高偏移下的局部充要条件

以下限于 $a\ge u$ 且恰有一个偏移 $i$ 满足 $\mu_i=u$。此时 $l=u,\ r=0,\ J=\{i\}$。(3) 为
$\gamma z^2\equiv\delta s_i^2\pmod{\lambda^{2b+2}}$。由 $\gcd(\delta,\gamma)=1$ 与 $\nu_\lambda(z)=b$，先知 $\lambda\nmid\gamma$，再得

$$
 \boxed{
 t:=\nu_\lambda(\delta)=2b,\qquad
 \gamma\frac{\delta}{\lambda^t}
 \text{ 是模 }\lambda^2\text{ 的单位平方。}
 } \tag{4}
$$

反过来，只要 $t=2(a-u)$ 且满足上述单位平方条件，就能取一个 $\nu_\lambda(z)=a-u$ 的 $z$ 使 (3) 成立。具体地，若 $r_0^2\equiv\gamma\delta/\lambda^t\pmod{\lambda^2}$，取 $z=\lambda^{t/2}Z$，其中 $Z\equiv s_i r_0/\gamma\pmod{\lambda^2}$。

还可以把这一检验提升到**完整的局部乘积方程**。这里的局部解指 $z\in\mathbb Z_\lambda$ 满足 $\nu_\lambda(z)=b$ 且 $\mathcal F(z^2)=0$，只要求这一素数处的加权乘积等式。由 $R_u(0)=0$，除以单位 $C$ 得

$$
 G(T):=\mathcal F(T)/C
  =\delta s_i^2-\gamma T+\lambda^2 T R(T),\qquad
 R(T)\in\mathbb Z_{(\lambda)}[T].
$$

固定 $a\ge u$，局部解的充要判据如下。

* 当 $\lambda$ 为奇素数时，(4) 即为充要条件。其中的单位平方也可以只检验模 $\lambda$。
* 当 $\lambda=2$ 时，充要条件为 $\nu_2(\delta)=2b$、$2\nmid\gamma$ 且
  $G(2^{2b})\equiv0\pmod{2^{2b+3}}$。单独检验 (4) 中的模 $4$ 平方只保证 (3)。

**证明。** 设 $\lambda\nmid\gamma$，这是两项判据与真实局部解都要求的条件。对任意 $T_1,T_2\in\mathbb Z_\lambda$，$G(T_1)-G(T_2)$ 是 $T_1-T_2$ 乘以一个模 $\lambda$ 等于 $-\gamma$ 的单位，故两差的赋值相等。方程

$$
 T=\gamma^{-1}\big(\delta s_i^2+\lambda^2 T R(T)\big)
$$

右侧为 $\mathbb Z_\lambda$ 上的严格压缩，迭代给出唯一根 $T_*$。取 $T_1=T_*,T_2=0$ 比较差的赋值，得 $\nu_\lambda(T_*)=t$。要使 $T_*=z^2$ 且 $\nu_\lambda(z)=b$，必须 $t=2b$。此时

$$
 T_*/\lambda^{2b}\equiv (\delta/\lambda^{2b})s_i^2/\gamma
 \pmod{\lambda^2}.
$$

奇素数下，一个单位是 $\lambda$ 进平方当且仅当它模 $\lambda$ 为平方，充分性由 Hensel 引理提升单位平方根。右侧乘以单位平方 $(\gamma/s_i)^2$ 后正好给 (4)。当 $\lambda=2$ 时，单位是 $2$ 进平方当且仅当它模 $8$ 为 $1$，充分性由强 Hensel 引理在初值 $1$ 处得到。故须且只须 $T_*\equiv2^{2b}\bmod 2^{2b+3}$，由 $G$ 保持差的赋值，等价于上述 $G(2^{2b})$ 条件。证毕。

因此唯一最高偏移时，$a$ 只能小于 $u$，或在 $t$ 为偶数且局部判据通过时恰为 $u+t/2$。若 $a<u$，仍要使用 (3) 在实际层 $l=a$ 的限制。单素数处的局部解不保证存在共同正整数 $g$，也不自动保证该 $g$ 生成给定的周期系数。

唯一最高偏移适用于以下整类素数幂。

* $k$ 为偶数、$\lambda$ 为奇素数且 $\lambda^u>(k-1)/3$ 时，全部正偏移是 $1,3,\ldots,k-1$，只有 $\lambda^u$ 达到最高层。
* $k$ 为奇数、$\lambda$ 为奇素数且 $\lambda^u>(k-1)/4$ 时，全部正偏移是 $2,4,\ldots,k-1$，只有 $2\lambda^u$ 达到最高层。
* $k$ 为奇数、$\lambda=2$ 时，总有 $2^u\le k-1<2^{u+1}$，唯一最高偏移等于 $2^u$。

## 4. 哪些层能向指定方向贡献损耗

这里先不要求碰撞。给定 $k,p,q$ 和目标系数 $A,B$。约定 $p,q$ 互素，实际尺度 $g$ 仍未指定。取任意素数 $\lambda$，记 $e=\nu_\lambda(L),\ a=\nu_\lambda(g)$。设 $t=1,\ldots,e,\ Q=\lambda^t$，$c=\lfloor k/Q\rfloor$。由[周期系数的逐层公式](erdos677-state.md)，

$$
 \nu_\lambda(B)-\nu_\lambda(A)
 =\sum_{t=1}^e\big(N_m(Q)-N_n(Q)\big),
 \quad N_s(Q)=\#\{1\le i\le k: Q\mid s+i\}.
$$

$Q\mid k$ 时两者相同。否则每边可能取 $c$ 或 $c+1$。下面使用指向指定系数的两种附加限制。

1. 若 $Q\mid d$ 或 $Q\mid X$，两段平移或反射后逐项同余至多差一个负号，命中数相同。所需判断只依赖 $a$ 和比例，因为 $2d=(p-q)g,\ 2X=(p+q)g$。
2. 若 $Q\mid x=pg$，则 $i\mapsto k+1-i$ 把 $m$ 段命中位置映到命中位置。偶数长度时命中数必须是偶数。奇数长度时若 $Q\mid x/2$，正中项也命中，故命中数为奇数。对于 $\lambda$ 奇素数，这两个结论直接给 $N_m(Q)\equiv k\pmod2$。对于 $\lambda=2$、$k$ 奇且 $\nu_2(x)=t$，正中项不命中，命中数为偶数。每当命中数奇偶确定，$c,c+1$ 中只有一个可能。$n$ 段则使用 $y=qg$。所需赋值分别是 $a+\nu_\lambda(p)$ 和 $a+\nu_\lambda(q)$。

给定 $a$ 后，按这些规则在每层留下 $N_m-N_n$ 的允许集合 $S_t(a)\subseteq\{-1,0,1\}$。具体地，先按第 2 条约束两侧的可选命中数，再求差集，遇到固定层则与 $\{0\}$ 取交。必须有

$$
 \nu_\lambda(B)-\nu_\lambda(A)\in S_1(a)+\cdots+S_e(a). \tag{5}
$$

右端是整数集的和集。单层非空时都是连续整数区间，因而只需将各层上下端分别相加。该条件允许不同层各自选取命中数，真实区间要求这些选择来自同一对中心，故这里只主张必要性。

特别地，若 $\sqrt{k}<\lambda<k$ 是奇素数且 $\lambda\nmid k$，则只有一层。$\lambda\mid B$ 时必须 $N_m=c+1,\ N_n=c$。如果 $c\equiv k\pmod2$，就有 $\lambda\nmid p$，否则有 $\lambda\nmid q$。$\lambda\mid A$ 时交换 $p,q$。这些排除不需要先猜测 $g$，还保留了系数的方向。

## 5. 同一候选的联合筛与整段排除

先以第 1 节的条件核验 $AB\mid L$，并要求 $1<p/q<\xi$。令 $r_\lambda=\nu_\lambda(L_0)$。由 $D\mid L_0$ 和 (1) 得

$$
 \min(a,u)\le r_\lambda,\qquad
 a\le u+\lfloor\nu_\lambda(\delta)/2\rfloor.
$$

因此只需考虑 $\lambda\mid L_0\delta$ 的非零指数，其余素数必有 $a=0$。这里取所有整除 $L\delta$ 的素数作有限检验，包括其中已知 $a=0$ 的素数。范围以外的素数也可另加局部条件。令 $g=\lambda^a V$，$V$ 为未知局部单位。对每个相关素数，保留符合上面两个界及以下条件的一切可能指数。

* 在任一层 $a$，要求 (3) 和 (5)，包括 $a<u$ 时取 $l=a$ 的同余。若 $a\ge u$ 且存在唯一最高偏移，可将 (3) 加强为第 3 节的完整局部判据，即奇素数用 (4)，$\lambda=2$ 用修正后的模 $2^{2b+3}$ 检验。
* 当 $a>u$ 时还要求 (2) 在该素数处成立。代入 $w=g/D,\ v=L_*/D$，消去 $D$ 的单位部分后，第一条同余等价于
  $\delta(L_*/\lambda^u)^2\equiv\gamma S\lambda^{2(a-u)}V^2\bmod\lambda^{4(a-u)}$。
  对第二条等式只需比较两边在 $\lambda$ 处的赋值。若只用 (2) 的第二条，该项检验本身无需指定 $V$。

同一个素数下，含未知单位的有限同余要求存在同一个 $V$ 同时通过，此时 $z=\lambda^b V$。使用完整局部方程时，若其解存在，(2) 在此素数的同余也由精确乘积展开得到。不同素数则暂时允许分别选择局部单位。

若有一族指数为空，给定方向与系数下不存在碰撞。否则令 $a_\lambda^*$ 为保留下来的最大指数，$W=\prod_{\lambda\mid L_0\delta}\lambda^{a_\lambda^*}$。真解必满足

$$
 g\mid W,\quad W^2\mid L_0^2\delta,\qquad
 3kB\,W^2 q^2(\xi-p/q)>(k^2-1)(B-A).
$$

这里 $W$ 只依赖 $k,A,B,p,q$。最后的不等式由 `raw_lower` 代入 $g\le W$ 而得。对任意有理上界 $u'/v'>\xi$，

$$
 (k^2-1)(B-A)v'<3kB\,W^2 q(u'q-v'p).
$$

当右端点与候选方向相邻时，括号内为 $1$，检验可直接排除该方向的全部高度。未证明所有方向都违反这个不等式。即使每个素数各自允许某个指数和单位，尚须检验同一个 $g$ 同时符合全部条件。

## 6. 与已有结论的关系

* [周期系数与两项递推](erdos677-state.md)第 1 节和 [Exclusive.squeeze](../LeanSmallProblems/Erdos677/Exclusive.lean) 已能扣除平移、反射及长度固定层。第 1 节直接使用这一结构，第 4 节进一步区分哪侧有额外命中的可能。
* Danesh 与 Bianchetti 的 [Prime-Power Transport and a Three-Site Reduction](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) 式 (25)、(36)–(38) 利用系数互素性以及间距与系数差的联系。本文把周期限制与中心配对尺度联立。第 3 节的局部公式保留与尺度指数对应的偏移，并把高于该层的偏移计入系数。
* 第 2 节的同余来自有限配对多项式，能与同一候选的其他差商检验重叠。它的重要用途是先精确约去全部系数的共同因子 $H$，再分析局部平方条件，尤其处理 $a=u$ 的临界层。另见[尺度的局部恢复](erdos677-central-powers.md)第 3–5 节对一般高层素数的局部充要判据和全局整数恢复条件。两篇的符号按各页定义使用。未将这些必要条件视为原猜想的证明。
