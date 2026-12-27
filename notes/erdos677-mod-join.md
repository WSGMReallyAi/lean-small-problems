# Erdős 677 的最大可用模数、正反高层命中和方向提升计数

接[固定模数与联合平方](erdos677-joint-pin.md)。取 $k\ge 3,\ m\ge n+k$。记 $P_z=\prod_{i=1}^k(z+i)$，$M_z=\operatorname{lcm}_{i=1}^k(z+i)$，$A:B=(P_n/M_n):(P_m/M_m)$ 为最简正整数比。写

$$
 pg=2m+k+1,\qquad qg=2n+k+1 .
$$

称 $M_m=M_n$ 为碰撞。给定真实系数，碰撞等价于 $A P_m=B P_n$，且要求 $A<B$。以下条件均适用于任意高度。**原题仍未解决。**

## 1. 一次检验保留所有可用模数的信息

沿用[前文第 3 节](erdos677-joint-pin.md)的 $G,t=G/g,x=t^2,N,K,H,M$ 和 $c_i$。这里 $M$ 表示约化偏移分母。称 $D$ 可用，指 $D$ 无平方因子，对每对不同位置满足 $D\mid c_i c_j$，并且 $D$ 与 $K,M^2$ 都互素。给定 $k,A,B,p,q$ 后，在 $k\ge4$ 时令

$$
 D_\star=\operatorname{lcm}\{D:D\mid c_1c_2,\ D\text{ 可用}\}.
$$

这是一个有限族，实际定义无需预先分解全部 $c_i$。任意有限组可用数的最小公倍数仍然可用。于是
$D$ 可用当且仅当 $D\mid D_\star$。这里用到有至少两个不同的位置。$k=3$ 时没有这一对，不能据此断言所有可用数有有限上界。

记 $\delta=\gcd(K,N)$，$S_D=(N/\delta)D^2$，$\gamma=Jq^2-E$。取 $a_D K+b_D ND^2=\delta$，$R_D=a_D\gamma\lfloor H/\delta\rfloor$。碰撞时上一轮已证 $\delta\mid H$。若 $D\mid F$ 且 $F$ 与 $K$ 互素，把两条贝祖等式交叉相减，得到

$$
 S_D\mid S_F,\qquad R_F\equiv R_D\pmod{S_D}.
$$

由此 [RayModJoin.joint_top_iff](../LeanSmallProblems/Erdos677/RayModJoin.lean) 对**任意**自然数 $x$ 证明

$$
 \boxed{
 \big(\forall D\text{ 可用},\ S_D\mid x(x-R_D)\big)
 \ \Longleftrightarrow\
 S_{D_\star}\mid x(x-R_{D_\star}).
 } \tag{1}
$$

这个等价不要求 $x$ 为平方，也不要求 $x$ 与模数互素。它只合并这一族二次同余，不能将通过检验解释为碰撞，更不能直接消去 $x$。其他独立条件仍要保留。

## 2. 一条正反通用的进位判据

取奇素数 $\lambda$，$Q=\lambda^e\ge k$，记 $\nu=\nu_\lambda$。分两套参数使用同一公式。

| 方向 | 步长 $D$ | 方向系数 $R$ | 系数差 $C$ |
|---|---|---|---|
| 平移 | $m-n$ | $p-q$ | $B-A$ |
| 反射 | $m+n+k+1$ | $p+q$ | 偶长取 $B-A$，奇长取 $B+A$ |

这里重用字母 $D$ 表示步长。两行均有 $Rg=2D$。设 $a=\nu(g),\ f=\nu(R),\ c=\nu(C)$。若 $a+f\ge e$，那么 [RayCarry.direction_carry](../LeanSmallProblems/Erdos677/RayCarry.lean) 给出

$$
 \boxed{Q\mid M_n\quad\Longleftrightarrow\quad
 (n\bmod Q)+k\ge Q\quad\Longleftrightarrow\quad a+f\ge e+c.} \tag{2}
$$

第一步用素数幂整除最小公倍数的见证。第二步直接利用 [WindowValuation.forward、reverse](../LeanSmallProblems/Erdos677/WindowValuation.lean) 的等式

$$
 \gcd\left(C,\frac{D}{\gcd(D,L_{k-1})}\right)
   =\frac{D}{\gcd(D,M_n)}.
$$

令 $s=\nu(L_{k-1})<e$。取指数后
$\min(c,a+f-s)=a+f-\min(a+f,\nu(M_n))$，得 (2)。步长版本 `window_carry` 也覆盖素数 $2$，换成中心方向系数时用到 $\lambda$ 为奇数。

**短余段。** 设 $k$ 偶，$\lambda\nmid q$，$f=c$。若 $a+f\ge e$，由 (2) 得命中当且仅当 $Q\mid g$。令 $X=2(n\bmod Q)+k+1$。若 $Q\mid g$，则 $Q\mid X$，而 $X$ 为奇数且 $0<X<3Q$，故 $X=Q$，与命中矛盾。因此 $a<e$，不命中且 $X\ne Q$。非零偶数 $X-Q$ 被 $\lambda^a$ 整除，其绝对值至多 $Q-k-1$。`balanced_bound` 得到

$$
 \boxed{ a+f<e\quad\text{或}\quad k+2\lambda^a<Q. } \tag{3}
$$

若已知 $\lambda^j\mid g$，在 $f+j\ge e$ 且 $Q\le k+2\lambda^j$ 时可直接排除，见 `balanced_reject`。特别地，$k=Q-1$ 且 $f=c\ge e$ 时取 $j=0$ 即可排除整方向，见 `below_power_reject`。该方向族还可由[多位置笔记](erdos677-many-bands.md)中的短余段思路对照理解。若 $a+f<e$，不能继续用式 (2) 反推命中。

## 3. 素数幂两侧不再留下小尺度

令 $Q=\lambda^e$，$\lambda$ 为奇素数，$e\ge1$。设 $\lambda\nmid pqA$，存在有符号整数 $u,v$ 满足

$$
 |u|+|v|\le\lambda,\qquad u+v\text{ 为奇数},\qquad
 vp\equiv uq\pmod{\lambda Q}.
$$

[RayShortMinus.neighbor_short_obstruction](../LeanSmallProblems/Erdos677/RayShortMinus.lean) 在下表任一行的条件下排除该方向的**全部尺度**。这里 $J=(\beta-\alpha)/\gcd(\beta-\alpha,\alpha(p^2-q^2))$，$\alpha=Ap^{k\bmod2},\ \beta=Bq^{k\bmod2}$。

| 长度 | 低尺度的权重条件 | 排除高尺度的附加条件 |
|---|---|---|
| $k=Q-1$ | $A\equiv B\pmod\lambda$ | $\lambda^2\nmid J$，且 $k\ge3,\ m\ge n+k$ |
| $k=Q+1$ | $Ap^2\equiv Bq^2\pmod\lambda$ | $A\not\equiv B\pmod\lambda$ |

低尺度 $Q\nmid g$ 时，令 $H_z=\lfloor z/Q\rfloor+1$。整块压缩给出 $vH_m\equiv uH_n\bmod\lambda$，这里不能假设 $H_m,H_n$ 可逆。于是

$$
 v(pg-2QH_m)-u(qg-2QH_n)
$$

被 $\lambda Q$ 整除。它是奇数，两侧余数的绝对值严格小于 $Q$，所以不可能。高尺度 $Q\mid g$ 时，若 $k<Q$，由 $Q\nmid L_*$ 和 $w^2\mid J$ 得 $\lambda^2\mid J$。若 $k=Q+1$，只剩一个最高偏移，[RaySmallBand.endpoint_weight](../LeanSmallProblems/Erdos677/RaySmallBand.lean) 迫使 $A\equiv B\bmod\lambda$。这两个矛盾都不依赖高度下界。

例子包括 $A=1,B=4$，$\lambda\ge5$，$k=Q+1$，$\lambda\nmid q$ 且 $p\equiv2q\bmod\lambda Q$。其中 $u=2,v=1$。真实参数构造见[短余数第 3 节](erdos677-short-scale.md)，另一个 $Q-1$ 的例族见[多位置第 3 节](erdos677-many-bands.md)。构造为纸笔，整方向排除在上述假设下已经形式化。

## 4. 素数长度能留下多少个提升

令 $k=Q=\lambda^e$，$\lambda$ 奇，$e\ge1$，$\lambda\nmid ABq$，考虑 $Ap\equiv Bq\bmod\lambda$。对 $d$ 满足

$$
 Ap\equiv(B+\lambda d)q\pmod{\lambda Q},
 \qquad z_i=(i\bmod Q)-(Q-1)/2,
$$

[RayPrimeLift.lift_relation](../LeanSmallProblems/Erdos677/RayPrimeLift.lean) 证明碰撞要求

$$
 \boxed{A z_m\equiv (B+\lambda d)z_n\pmod{\lambda Q},\qquad
 2|z_m|,2|z_n|<Q.} \tag{4}
$$

现在取 $e=1$，只考虑 $1\le d<\lambda$。由 `lift_nonzero` 得 $z_n\ne0$。同时调整两个余数的符号，记 $u=|z_m|$，$v$ 为相应的带符号 $z_n$。给定 $u$，$Bv\equiv Au\bmod\lambda$ 和 $2|v|<\lambda$ 至多允许一个 $v$。接下来式 (4) 又强制 $d\bmod\lambda$。若 $u=Bw$，则 $v=Aw$ 本身就在范围内，会迫使 $d=0$。所以 $u$ 是 $1,\ldots,\lfloor\lambda/2\rfloor$ 中不是 $B$ 的倍数的数。

这给出 [RayLiftCount.lift_count](../LeanSmallProblems/Erdos677/RayLiftCount.lean) 的结论。固定 $A<B$ 后，不同的 $d$ 可以分别选取任意合法 $m,n,p,q,g$。任何均有碰撞见证的非零提升集合 $\mathcal D$ 都满足

$$
 \boxed{|\mathcal D|\le
 \frac{\lambda-1}{2}-\left\lfloor\frac{\lambda-1}{2B}\right\rfloor.} \tag{5}
$$

计数单位是 $d$ 的剩余类。它没有对所有方向的分母数、每类的起点数或全部系数对作上界估计。

当 $A=1,B=2$ 时，取 $z=|z_n|$。`prime_lift_quarter`、`quarter_count` 和 `prime_lift_complement` 给出

$$
 \frac{\lambda}{4}<z<\frac{\lambda}{2},\qquad dz\equiv-1\pmod\lambda,\qquad
 4t^2\equiv(qGd)^2\pmod\lambda\quad(gt=G).
$$

最后一个同余可直接作用于第 1 节中的同一个 $x=t^2$。在原有的 $\lambda-1$ 个非零提升中，至多保留 $\lfloor(\lambda+1)/4\rfloor$ 个。该数恰好是仅通过短余数检验的提升数，其可实现性见[纸笔证明第 6 节](erdos677-short-scale.md)。零提升 $d=0$ 不在此计数之内。

## 5. 复盘与验证

* **信息保留。** 式 (1) 对所有 $x$ 等价。式 (2) 仅在指定层已整除步长时对碰撞给出进位等价。式 (3) 和 (5) 是必要界。第 3 节直接排除了两类整方向。
* **推广的边界。** [短余数第 6.2、6.3 节](erdos677-short-scale.md)证明，当 $\lambda\ge5,\ e\ge2$，在 $1:2$ 且 $p/q\equiv2\bmod\lambda$ 的方向族上，允许 $\lambda\nmid g$ 时，模 $\lambda Q$ 的每个提升均可在真实起点上通过该素数处的一位余数与单位检验。这不是碰撞构造。单靠这一位不可能照搬素数长度的四分之一上界。[多位置第 1 节](erdos677-many-bands.md)还给出一组确实存在局部根的多位置情形。
* **下一步。** 固定一个方向和 $G$，研究这些局部根能否对应同一个正整数因子 $t\mid G$。先把式 (4) 中的短余数乘上 $t$，利用 $2z_n t\equiv qG\bmod Q$ 约束余数的选择，再联立最大模数检验。还需处理不同步长未达到整层、方向没有短表示、以及局部允许类很多时的情形。
* **查重。** 对照本地 Formal Conjectures 的 677 陈述、Open Math Agents 相关分题、[此前文献记录](erdos677-literature.md)和 Danesh–Bianchetti [原文](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) 的大素数幂提升与平方斜率多项式。直接复用了本库 WindowValuation、RayStrip、RayJointPin 与 RaySquare 的结果。查重不能确定首创性。
* **验证。** [4acb543](https://github.com/WSGMReallyAi/lean-small-problems/commit/4acb5437dd853a35e25f85248b3b8c65545e4e96) 新增六个模块。统一入口 `lake build LeanSmallProblems.Erdos677.All` 通过，所增 37 条公开定理逐项 `#print axioms`，仅见 `propext`、`Classical.choice`、`Quot.sound`。经 `lmcp` 调用 `lean_diagnostic_messages`，六个新文件及入口均成功，无诊断、部分结果或超时。完整回复后客户端清理子进程时报 `Event loop is closed`。独立代理只读核对了六个模块及两篇配套推导，未另行重建。已澄清短坐标确定提升的方向。没有进行数值枚举。[原猜想](../LeanSmallProblems/Erdos677.lean) 仍保留 `sorry`。
