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

## 6. 不指定素数整除哪一侧的比例

[RaySquare](../LeanSmallProblems/Erdos677/RaySquare.lean) 在 $k\ge3,\ m\ge n+k$ 下证明以下检验。保持第 2 节的真实系数与中心表示。这里 $D$ 无平方因子，且对所有不同位置 $i,j$ 有 $D\mid c_i c_j$。另要求 $\gcd(D,v)=1$，无需假定 $D$ 与 $K$ 互素。此处的 $v$ 依赖实际尺度，稍后用固定高度带的条件替代这一假设。

### 同一个平方根处理不同素数的不同位置

对任一素数 $\lambda$，至少存在一个 $c_i$ 不被 $\lambda$ 整除，否则 $L_*/\lambda$ 仍是所有偏移的公倍数。对 $\lambda\mid D$，这样的位置又至多有一个。所以 $H$ 与 $D$ 互素。记 $H_3=\sum_i c_i^3$，由于混合项都含两个不同位置的平方，得到

$$
 H^3\equiv\sum_i c_i^6\equiv H_3^2\pmod {D^2},\qquad
 H\equiv(H_3 H^{-1})^2\pmod {D^2}.
$$

`moment_square` 给出了显式平方根，不需要按素数分别寻找位置再拼接。

写 $\gamma=Jq^2-E$。由 $\gcd(v,wD)=1$，在 (2) 中先消掉外侧的 $v^2$，再把已知的 $w^2\mid J$ 约去，得到

$$
 j=J/w^2,\qquad v^2 j\equiv\gamma H\pmod{D^2}.
$$

若某个 $\lambda\mid D$ 整除 $\gamma$，它也整除 $j$ 和 $J$，与 $\gcd(J,E)=1$ 矛盾。故 $\gamma,j$ 都可逆。这给出 `collision_unit_square` 和 `collision_square` 的必要条件

$$
 \boxed{\gcd(j\gamma,D)=1,\qquad
 j\gamma\equiv(\gamma H_3 H^{-1}v^{-1})^2\pmod{D^2},\qquad
 J\gamma\text{ 是模 }D^2\text{ 的平方。}} \tag{4}
$$

特别地 $\nu_\lambda(J)=2\nu_\lambda(w)$ 对每个 $\lambda\mid D$ 同时成立。最后一个平方检验不含 $g$，但它允许零平方，单独使用会丢失前两项的限制。

### 长度区间和反向整除

取奇素数 $\lambda$，$Q=\lambda^e$，$b=1+(k\bmod2)$。`single_band` 适用于

$$
 bQ<k\le(b+2)Q.
$$

确实，正偏移中唯一的 $Q$ 倍数是 $bQ$，且它不被 $\lambda Q$ 整除。于是 $D=\lambda$ 满足两两条件，若 $Q\mid g$，则 $\lambda\nmid v$。因此只要下列两项中有一项失败，

$$
 \lambda\nmid\gamma,\qquad J\gamma\text{ 是模 }\lambda^2\text{ 的平方},
$$

就有 `band_obstruction` 给出的

$$
 \boxed{Q\nmid g,\qquad \lambda^{\max(0,\nu_\lambda(G)+1-e)}\mid t.} \tag{5}
$$

这里 $gt=G$，对任何正的整除上界均成立。当 $\lambda\nmid pq$ 时也可用。若周期条件又强迫 $Q\mid g$，整方向排除。否则仍须处理 $Q\nmid g$ 的尺度。

### 所有失败条件和所有模数共用一次判定

在 `joint_band_hits` 中取第 2 节的 $G$，对任意有限组失败的带，将 (5) 右式的因子取最小公倍数 $T_0$。同一个 $t$ 必须满足 $T_0\mid t$，$T_0^2\le t^2\le U$ 及 (3) 中全部条件。故 $T_0^2>U$ 即矛盾。

进一步取任意有限组可用模数，令 $S_0$ 为其最小公倍数。若 $x<y$ 是两个正候选，$C$ 是它们的任何公因数，则每个 $S_D$ 都整除

$$
 (x/C)y(y-R_D)-(y/C)x(x-R_D)=xy(y-x)/C.
$$

`joint_separation` 证明 $C S_0\mid xy(y-x)$，从而 $4C S_0\le y^3$。特别可取 $C=T_0^2$，所以

$$
 \boxed{U^3<4T_0^2 S_0\quad\Longrightarrow\quad\text{至多一个正候选。}} \tag{6}
$$

即使 $T_0$ 与 $S_0$ 不互素，乘积仍有效。若没有失败的带或没有足够大的模数，(6) 可能没有节省。唯一性本身也不能推出候选失败。

### 多个素数同时限制真实方向（纸笔）

取任意大于 $4$ 且不是二幂的偶数 $k$，保留第 1 节中 $P,n_0,g=L_*,p=q+P$ 与模 $2P$ 的条件。对于任意一组不同的素数 $\lambda\ge5$，各有 $Q=\lambda^e$ 满足 $Q<k\le3Q$，以下改用新的模 $\lambda$ 条件。

在 $\mathbb F_\lambda$ 上令 $\chi$ 为二次特征，取 $\chi(0)=0$。计数 $(u-y)(u+y)=2$ 得 $\sum_u\chi(u^2-2)=-1$，故 $\sum_u\chi(2-u^2)=-\chi(-1)$。扣除 $1+\chi(2)$ 个零点和 $u=0$ 的贡献，恰有

$$
 (\lambda-2+\chi(-1))/2>0
$$

个非零 $u$ 使 $2-u^2$ 为非平方。它们均不是 $\pm1$。对每个 $\lambda$ 选一个这样的 $u$，指定 $q\equiv P/(u-1)\pmod\lambda$。中国剩余定理给出任意大的奇数 $q$，且 $p/q\equiv u\pmod\lambda$，$\lambda\nmid pq$。

仍有真实 $A=1,B=2$，因为第 1 节的命中数计算只用了 $g=L_*$ 和二进制条件。于是 $J=1$，$\gamma=2q^2-p^2$ 对指定的所有素数都是非平方。这就排除了 $g=L_*$。对同方向、同系数的任何可能碰撞，$w^2\mid J$ 给出 $g\mid L_*$。每个 $\lambda$ 在 $L_*$ 中的指数恰为 $e$，由 (5) 进一步得到

$$
 g\ \bigg|\ \frac{L_*}{\prod_\lambda\lambda}.
$$

**确实可以排除所有尺度的一个方向族。** 取 $k=6$，$p=q+4$，$q\equiv1\pmod8,\ q\equiv4\pmod5$，取充分大的 $q$。在 $g=15$ 时上述构造给出真实 $1:2$。因 $\gamma\equiv3\pmod5$，保持方向与系数的碰撞必须有 $g\mid3$，又 $2g=m-n\ge6$，故 $g=3$。此时 $n=(3q-7)/2\equiv2\pmod4$，$m\equiv0\pmod4$。长度 $6$ 的二进制最高层在 $n$ 段比 $m$ 段多命中一次，较低层两侧相同，违背 $A:B=1:2$。这个例子说明如何用真实周期条件排掉余下尺度，未覆盖一般方向。

## 7. 复盘与查重

* **共同尺度。** `joint_hits` 量化所有可用 $D$，只有一个共同未知量。若 $U$ 太大，(3) 可能仍允许许多互补平方。尤其 $x$ 和 $S_D$ 不互素时不能约去 $x$。[周期命中数与短余段](erdos677-hit-profile.md)给出强迫某些因子整除 $g$ 的方法，可将部分二次同余化为一次同余。这条路线解释了第 1 节为什么能排掉真实的无限方向族。
* **独立方向。** [直线截面与强制下界](erdos677-ray-obstruction.md)用商环的秩控制整系数辅助多项式。其纸笔结论在 $\log m>Ck^4\log k$ 时强迫每格有不同的共同素数幂，明确阈值见该页式 (6)。这仍容许所有方向都承载足够多的素数。
* **下一步。** 对 $k=\lambda^d a+v$ 或 $k=\lambda^d a-u$，同时对较短尾段使用命中数和 `collision_block`，检验周期强迫的整除是否能消去 (3) 中的 $x$，或给出与平方条件直接相斥的余数。第 6 节已处理单个最高位置、$\lambda\nmid pq$ 且 $Q\mid g$ 时的平方限制。仍需控制 $Q\nmid g$ 或最高层有多个位置时的短段取值，特别是用同一组 $p,q$ 和同一 $t$ 把这些限制合并。
* **已有工作。** 核对本地题库、仓库已有的 [Period](../LeanSmallProblems/Erdos677/Period.lean)、[RayCap](../LeanSmallProblems/Erdos677/RayCap.lean)、[RayLayers](../LeanSmallProblems/Erdos677/RayLayers.lean) 和 Mathlib 的 Lucas 定理、狄利克雷逼近、二次互反律。Lucas 的普通模素数同余在两边都为零时无法直接给出第 5 节的约分精度。另对照 Danesh–Bianchetti [原文](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) 的层计数、两位置分离和平方多项式，适用条件见两篇配套笔记。以上查重不构成首创性判断。

**验证。** 第 6 节见 [987b247](https://github.com/WSGMReallyAi/lean-small-problems/commit/987b247aca64b33c96cb97d95e23d8b47f14dcac)，前五节见 [9817ed8](https://github.com/WSGMReallyAi/lean-small-problems/commit/9817ed857a152ffff706f8a43b84b189202c35b7)。`lake build LeanSmallProblems.Erdos677.All` 通过。`lake env lean` 核查 64 项公开定理，仅见 `propext`、`Classical.choice`、`Quot.sound`。经 `lmcp` 调用 `lean_diagnostic_messages`，10 个改动文件全部成功、零诊断、无超时和部分结果。完整回复后客户端在清理子进程时报 `Event loop is closed`。独立代理只读复核了八个新模块的数学条件和配套纸笔推导，以及第九个模块中至 `band_obstruction` 为止的数学结论，未另行重建。最后两条 `joint_separation`、`joint_band_hits` 由主代理补入并经上述 Lean 检查。第 1、6 节无限族的构造与两篇配套笔记的新推导仍属纸笔。未做数值枚举。[原猜想](../LeanSmallProblems/Erdos677.lean) 保留 `sorry`。
