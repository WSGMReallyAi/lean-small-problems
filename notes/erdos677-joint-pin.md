# Erdős 677 的固定模数、共同尺度和平方剩余障碍

接[上轮尺度上限](erdos677-prime-profile.md)。设 $k\ge3,\ n\ge0,\ m\ge n+k$，$P_a=\prod_{i=1}^k(a+i)$，$M_a=\operatorname{lcm}_{1\le i\le k}(a+i)$。用最简正整数比 $A:B=(P_n/M_n):(P_m/M_m)$，则碰撞 $M_m=M_n$ 等价于 $AP_m=BP_n$。写成

$$
 2m+k+1=pg,\qquad 2n+k+1=qg.
$$

先固定 $k,A,B,p,q$，再改变 $g$。若 $p,q$ 已约分，$g$ 就是双倍中心的最大公因数。以下主整除式仍适用于未完全约分的表示。原题仍未解决。

## 1. 可以直接排除的一族方向

[RayEndpoint.endpoint_square](../LeanSmallProblems/Erdos677/RayEndpoint.lean) 证明，对任意奇素数 $\lambda$ 和正整数 $e$，若

$$
 k=\lambda^e+1,\qquad \lambda\mid p,\qquad \lambda\nmid qB,
$$

则碰撞必有

$$
 \boxed{B(B-A)\text{ 是模 }\lambda\text{ 的平方。}} \tag{1}
$$

允许平方为零。交换两区间也可应用，因为该定理没有用到起点顺序。对 $A=1,\ B=2$，由 Mathlib 的 `ZMod.exists_sq_eq_two_iff`，$\lambda\equiv3,5\pmod8$ 的这批方向全部被排除，见 `endpoint_two`。

**推导。** 令 $Q=\lambda^e$，$L_*$ 为 $1,3,\ldots,k-1$ 的最小公倍数。长度 $Q+1$ 在每层 $\lambda^j$（$1\le j\le e$）正好多出一个位置。周期损耗的指数为只依赖长度和素数的常数加上 $\min(e,\nu_\lambda(2a+k+1))$。由 $\lambda\mid p,\ \lambda\nmid qB$ 得 $Q\mid g$，否则 $m$ 段损耗会多出至少一层，迫使 $\lambda\mid B$。见 `endpoint_layers` 和 `endpoint_forced`。

写 $w=g/\gcd(g,L_*),\ v=L_*/\gcd(g,L_*)$。因 $\nu_\lambda(L_*)=e$，$v$ 为单位。正偏移 $\tau_i=k+1-2i$ 中，只有 $\tau_1=Q$ 达到这一层。取模 $\lambda$ 后，其余配对因子都是 $v^2$，可以约去。置 $u=wL_*/Q$，由加权等式得

$$
 A v^2=B(v^2-q^2 u^2),\qquad B(B-A)=(Bq u/v)^2\quad\text{于 }\mathbb F_\lambda .
$$

### 真实周期系数下，旧尺度检验仍不能排除的无穷族（纸笔）

取上面两类素数、任意 $e\ge1$，限制 $k>4$。令 $P$ 为不超过 $k$ 的最大的 $2$ 的幂。此时 $P<k<2P$，因为 $\lambda^e$ 模 $8$ 只可能是 $1,3,5$。设 $g=L_*$，令

$$
 n_0=\begin{cases}
 0 & k-P\ge P/2,\\
 P/2-1 & k-P<P/2.
 \end{cases}
$$

取 $q$ 满足 $q\equiv-P\pmod\lambda$ 且 $qg\equiv 2n_0+k+1\pmod{2P}$，再令 $p=q+P$。因 $g$ 为奇数，两个同余可由中国剩余定理同时实现，$q$ 可任意大且为奇数。故 $p,q$ 互素，起点由中心式反解为整数，$m-n=Pg/2\ge k$。

任意不超过 $k$ 的奇素数幂都整除 $g$，所有低于 $P$ 的二进制层也整除 $m-n$，这些层没有命中数差。最高层 $P$ 上，$n,m$ 的余数为 $0,P/2$ 或 $P/2-1,P-1$，两种情况都是 $m$ 段多一次命中。因此真实系数恰为 $A=1,\ B=2$。下文的 $J=1,\ F=P$，新旧最大尺度都等于 $L_*$，且 $w=1$。固定 $k$ 让 $q$ 沿上述剩余类增大，修正平方比趋于 $1$，所以旧尺度检验的全部下界最终都成立。然而 (1) 排除这一方向的全部尺度。

这一区分针对旧最大尺度、周期系数与单调下界。未断言例子通过完整的双向实数逼近或所有旧检验，也没有获得原题的反例。

## 2. 正反方向同时收紧尺度

回到任意 $k\ge3$。沿用 $\epsilon=k\bmod2$，$\tau_i=k+1-2i$，$1\le i\le\lfloor k/2\rfloor$，$L_*=\operatorname{lcm}_i\tau_i,\ L_k=\operatorname{lcm}(1,\ldots,k)$。记

$$
\begin{gathered}
 c_i=L_*/\tau_i,\quad H=\sum_i c_i^2,\quad
 \alpha=Ap^\epsilon,\quad \beta=Bq^\epsilon,\quad \Delta=\beta-\alpha,\\
 r=\gcd(\Delta,\alpha(p^2-q^2)),\quad J=\Delta/r,\quad E=\alpha(p^2-q^2)/r,\quad
 \gamma=q^2J-E=(\beta q^2-\alpha p^2)/r.
\end{gathered}
$$

碰撞要求 $p>q,\ \Delta>0$。比例的正反方向同时占用周期系数的素数指数。设

$$
 T=\operatorname{lcm}(p-q,p+q),\qquad F=\gcd(T,(AB)^k).
$$

[RayUnitCap](../LeanSmallProblems/Erdos677/RayUnitCap.lean) 在没有假定碰撞时就给出

$$
 \gcd(w,AB)=1,\quad ABF\mid 2L_k,\quad
 \nu_\lambda(ABgT)\le\nu_\lambda(2L_k)\quad(\lambda\mid AB).
$$

这是把 $g(p-q)=2(m-n)$、$g(p+q)=2(m+n+k+1)$ 代入 [Period.squeeze](../LeanSmallProblems/Erdos677/Period.lean) 得到的。若 $\lambda\mid g$，其在 $2L_k$ 的指数至多比在 $L_*$ 的多一层。若同时 $\lambda\mid AB$，这一层已被系数占用，所以 $\lambda\nmid w$。

将[上轮](erdos677-prime-profile.md)的 $C$ 缩为 $C'=\gcd(C,2L_k/(ABF))$。用原来的最大指数 $a_*(\lambda)$，置

$$
 G=C'\prod_{\substack{\lambda\mid J\\\lambda\nmid (L_*/C')AB}}\lambda^{a_*(\lambda)}.
$$

`span_joint_iff` 证明，先通过 $ABF\mid 2L_k$，再检验 $G$，对原周期上限、原公因数等式、新增互素与方向指数限制、任意沿整除向上传递的条件，给出同时可行的充要判据。真解满足 $g\mid G\mid g_*$。最大性限于这些条件，尤其不能把 $G$ 的真实周期系数直接当成 $A,B$。

## 3. 将随起点变化的模数固定下来

写

$$
 t=G/g,\quad x=t^2,\quad W=G/\gcd(G,L_*),\quad M=L_*/\gcd(G,L_*),\quad
 N=W^2,\quad K=L_*^2J/G^2.
$$

这里 $K$ 为整数。由 $vW=wMt$ 得 $v^2J=w^2Kx$。[RayComplement.complement_iff](../LeanSmallProblems/Erdos677/RayComplement.lean) 给出无损换元

$$
 w^4\mid v^2J+w^2EH
 \quad\Longleftrightarrow\quad
 N\mid x(Kx+EH).
$$

关键是 $w^2\mid z$ 等价于 $g^2\mid L_*^2z$，再同乘 $t^2$。$G$ 自身满足公因数等式，故 $\delta:=\gcd(K,N)=\gcd(H,N)$。除以 $\delta$，令 $S=N/\delta$。由贝祖等式可求出固定整数 $R$，使右式等价于 $S\mid x(x-R)$。具体实现见 [RayResidue.residue_iff](../LeanSmallProblems/Erdos677/RayResidue.lean)。

### 从任意两项的共同因子再取一个平方

取任意无平方因子的正整数 $D$，满足每对不同位置的 $c_i c_j$ 均被 $D$ 整除。各素数可以分别有不同的例外位置。[RayPairs](../LeanSmallProblems/Erdos677/RayPairs.lean) 证明

$$
 (w^2 D)^2\mid v^2\left(v^2J-w^2\gamma H\right),
 \qquad ND^2\mid M^2 x(Kx-\gamma H). \tag{2}
$$

展开配对积时，每个二次及以上的项均含两个不同的 $c_i^2,c_j^2$，而所有系数差都含 $r$。`pair_remainder` 用归纳证明这件事。先在整数中约去 $r$，余下含 $v^{2\lfloor k/2\rfloor}$ 的因子。由于 $w,v$ 互素且 $D$ 无平方因子，`squarefree_cancel` 将其减到 $v^2$，无需假定 $D$ 与 $v$ 互素。第二式来自换元并消去已知的非零因子。

若再有 $\gcd(D,K)=\gcd(D,M^2)=1$，称这个 $D$ 可用。此时 $\gcd(K,ND^2)=\delta$。取 $aK+bND^2=\delta$，定义

$$
 S_D=S D^2,\qquad R_D=a\gamma(H/\delta).
$$

[RayJointPin.joint_hits](../LeanSmallProblems/Erdos677/RayJointPin.lean) 证明，碰撞要求存在**同一个** $t\mid G,\ t>0$，使每个可用 $D$ 同时满足

$$
 \boxed{S_D\mid x(x-R_D),\qquad x=t^2\le U.} \tag{3}
$$

其中 $U=\min(\lfloor G^2/b_0\rfloor,\lfloor(p-q)G/(2k)\rfloor^2)$。$b_0$ 是 [RaySearch.first](../LeanSmallProblems/Erdos677/RaySearch.lean) 给出的首个修正平方越界整数。此处取 $D=1$ 与原矩同余一致，因为 $N\mid J$。即使 $W=1$，$D>1$ 时仍有非平凡模数。第 1 节例子中 $D=\lambda$ 可用，$W=M=K=1$。周期条件还强迫 $\lambda^e\mid g$，故 $\lambda\nmid t$。式 (3) 会要求一个单位平方同余于非平方，给出同一矛盾。

## 4. 短区间唯一性和直接恢复

若 $0<x<y$ 通过同一个模数，则消去 $R_D$ 得 $S_D\mid xy(y-x)$。于是

$$
 4S_D\le 4xy(y-x)\le y^3.
$$

所以 $U^3<4S_D$ 时，式 (3) 至多容许一个正整数，甚至无需先检查平方性。[RayResidue.residue_unique](../LeanSmallProblems/Erdos677/RayResidue.lean) 已证。

还可指定 $|d x-c|\le V$，其中 $d,c$ 为整数，$V$ 为自然数。若有整数 $a,b$ 满足

$$
 a(dR_D-c)\equiv b\pmod{S_D},\qquad U(|a|V+|b|)<S_D,
$$

则必有 $ad x=ac+b$，因为 $S_D\mid x(a(dx-c)-b)$ 且右端绝对值不足一个模数。$ad\ne0$ 时可以直接恢复 $x$。若 $U>0$ 且 $4U^2V\le S_D$，则对任意 $d,c$ 都有这样的 $1\le a\le2U$，见 [RayPin.pin_exact、pin_exists](../LeanSmallProblems/Erdos677/RayPin.lean)。证明用 Mathlib 的 `Real.exists_int_int_abs_mul_sub_le`，作用于 $(dR_D-c)/S_D$，取得 $|b|(2U+1)\le S_D$。取 $d=1,c=0,V=U$ 时，`RayJointPin.joint_reject` 已把商非正、非平方或平方根不整除 $G$ 等失败条件接回原题。唯一性阈值与保证能构造一次等式的阈值不同。

## 5. 任意长度都能做的整块压缩

[RayStrip](../LeanSmallProblems/Erdos677/RayStrip.lean) 处理任意素数 $\lambda$ 和任意非负整数 $d,s,a$，其中 $\lambda^s\mid a$。写 $L=\lambda^d a$，$C(x,L)=\binom{x+L}{L}$。`bin_compress` 证明

$$
 \frac{C(x,L)}{C(\lfloor x/\lambda^d\rfloor,a)}
 \in 1+\lambda^{s+1}\mathbb Z_{(\lambda)} .
$$

Lean 用两个与 $\lambda$ 互素、模 $\lambda^{s+1}$ 同余的整数交叉相乘，避免除以非单位。证明沿 $x$ 递推。每当 $i$ 是 $\lambda^d$ 的倍数，$(i+L)/i$ 恰为短段递推比值。其余位置先除掉 $\lambda^{\nu_\lambda(i)}$，所得比值模 $\lambda^{s+1}$ 为 $1$。

任取 $k+u=L+v$，其中 $u,v\ge0$，记

$$
 X=C(\lfloor m/\lambda^d\rfloor,a)\,A\,P_{m+L}(v)\,P_{n+k}(u),\qquad
 Y=C(\lfloor n/\lambda^d\rfloor,a)\,B\,P_{n+L}(v)\,P_{m+k}(u),
$$

这里 $P_z(b)=\prod_{i=1}^b(z+i)$。`collision_block` 证明，碰撞时对每个 $h\ge0$，

$$
 \lambda^h\mid X\ \Longrightarrow\
 \lambda^h\mid Y,\qquad X\equiv Y\pmod{\lambda^{h+s+1}} .
$$

由对称性可知两侧指数相同。若 $a=1$，二项式直接缩为 $\lfloor m/\lambda^d\rfloor+1$ 和 $\lfloor n/\lambda^d\rfloor+1$。选择最接近 $k$ 的整块可缩短尾段。对于固定很小的模数或过长的尾段，这个检验可能没有节省。

## 6. 复盘与查重

* **共同尺度。** `joint_hits` 量化所有可用 $D$，只有一个共同未知量。若 $U$ 太大，(3) 可能仍允许许多互补平方。尤其 $x$ 和 $S_D$ 不互素时不能约去 $x$。[周期命中数与短余段](erdos677-hit-profile.md)给出强迫某些因子整除 $g$ 的方法，可将部分二次同余化为一次同余。这条路线解释了第 1 节为什么能排掉真实的无限方向族。
* **独立方向。** [直线截面与强制下界](erdos677-ray-obstruction.md)用商环的秩控制整系数辅助多项式。其纸笔结论在 $\log m>Ck^4\log k$ 时强迫每格有不同的共同素数幂，明确阈值见该页式 (6)。这仍容许所有方向都承载足够多的素数。
* **下一步。** 对 $k=\lambda^d a+v$ 或 $k=\lambda^d a-u$，同时对较短尾段使用命中数和 `collision_block`，检验周期强迫的整除是否能消去 (3) 中的 $x$，或给出与平方条件直接相斥的余数。若 $\lambda\nmid pq$ 或最高层有多个位置，(1) 本身不能给出统一矛盾。
* **已有工作。** 核对本地题库、仓库已有的 [Period](../LeanSmallProblems/Erdos677/Period.lean)、[RayCap](../LeanSmallProblems/Erdos677/RayCap.lean)、[RayLayers](../LeanSmallProblems/Erdos677/RayLayers.lean) 和 Mathlib 的 Lucas 定理、狄利克雷逼近、二次互反律。Lucas 的普通模素数同余在两边都为零时无法直接给出第 5 节的约分精度。另对照 Danesh–Bianchetti [原文](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) 的层计数、两位置分离和平方多项式，适用条件见两篇配套笔记。以上查重不构成首创性判断。

**验证。** 代码提交 [9817ed8](https://github.com/WSGMReallyAi/lean-small-problems/commit/9817ed857a152ffff706f8a43b84b189202c35b7)。`lake build LeanSmallProblems.Erdos677.All` 通过。`lake env lean` 核查 55 项公开定理，仅见 `propext`、`Classical.choice`、`Quot.sound`。经 `lmcp` 调用 `lean_diagnostic_messages`，9 个改动文件全部成功、零诊断、无超时和部分结果。完整回复后客户端在清理子进程时报 `Event loop is closed`。独立代理只读复核了八个新模块的数学条件和配套纸笔推导，无独立重建。第 1 节无限族的构造与两篇配套笔记的新推导仍属纸笔。未做数值枚举。[原猜想](../LeanSmallProblems/Erdos677.lean) 保留 `sorry`。
