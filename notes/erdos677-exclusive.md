# Erdős 677 的重复素数幂、方向总和与指数缺额

2026-12-26。接续[有理方向与对齐整除](erdos677-alignment.md)。[余因子区间筛](erdos677-cofactor-sieve.md)给出方向求和的细节及纸笔常数。本页集中说明 Lean 定理、适用范围及与原问题之间的关系。

取自然数 $m\ge n+k$，记 $I_a=(a,a+k]\cap\mathbb N$，$M_a=\operatorname{lcm} I_a$，$P_a=\prod_{x\in I_a}x$，$L_h=\operatorname{lcm}(1,\ldots,h)$，$G=\gcd(M_m,M_n)$。定义

$$
 V=\frac{M_m}{G}.
$$

$V\mid E$ 当且仅当 $M_m\mid M_n E$。因此 $V$ 是补足右段缺失指数所需的最小正整数。若同一素数在两段指数分别是 $e>f$，这里只计入 $p^{e-f}$。记 $d=m-n,\ X=m+n+k+1$。

## 1. 从一张真实表中精确取出独占层

对格子 $z=(i,j)\in[1,k]^2$ 定义

$$
 g_z=\gcd(m+i,n+j),\qquad
 r_z=\max(i-1,k-i,j-1,k-j),\qquad
 l_z=\gcd(g_z,L_{r_z}),\quad U'_z=g_z/l_z.
$$

记 $D_*=\operatorname{lcm}_z l_z$，$W'(S)=\prod_{z\in S}U'_z$。$D_*$ 在 [Exclusive](../LeanSmallProblems/Erdos677/Exclusive.lean) 中名为 D。无需两段碰撞，甚至无需不相交，即有以下结论。

* $p^e\mid D_*$ 当且仅当它整除至少两个不同格的 $g_z$，这里 $e>0$。同一格上，$q=p^e\mid g_z$ 的层还能在别处出现，当且仅当 $q\le r_z$。正向由两个位置之差得出，反向沿一个坐标平移 $q$ 即可。
* 对正整数 $Q$，各 $g_z/\gcd(g_z,Q)$ 两两互素当且仅当 $D_*\mid Q$。每格 $l_z=\gcd(g_z,D_*)$，所以 $U'_z$ 两两互素。任意区域 $S$ 都满足
$$
 \operatorname{lcm}_{z\in S} g_z
 =\left(\operatorname{lcm}_{z\in S} l_z\right)W'(S).
$$
* 全表的 $D_*$ 满足 $L_{\lfloor k/2\rfloor}\mid D_*\mid L_{k-1}$。相对原来按 $L_k$ 约去后得到的全表乘积 $W$，有 $W'([k]^2)=(L_k/D_*) W$。增益 $L_k/D_*$ 无平方因子。对 $p\le k$，增益含 $p$ 当且仅当不超过 $k$ 的最高 $p$ 幂只在一个格子出现。

若删掉格集 $T$ 在每行、每列至多取一格，重复层至少能在另一格保留。于是

$$
 \operatorname{lcm}_{z\notin T}g_z\ W'(T)=G.
$$

特别地，给定 $s,t>0$，取 $T=\{(i,j):t(m+i)=s(n+j)\}$，则

$$
 \boxed{N_*(s,t)=G/W'(T)}.
$$

这也说明直接把 $N_*$ 代入全表恢复式会遇到什么问题。将对齐格和非对齐格的最小公倍数重新合并，恒等于 $G$。仅仅要求 $M_m$ 整除这个量，仍然等价于要求 $M_m\mid M_n$。要从中推出矛盾，必须有独立上界。第 3 节给出这种上界。

## 2. 与周期系数及共同窗口相容的检验

沿用[最优辅助系数](erdos677-auxiliary.md)，$A:B=(P_n/M_n):(P_m/M_m)$，$C:F=P_n:P_m$，均取最简正比，$R=|CB-FA|$。对于 $k>0,d>0$，[Exclusive.squeeze](../LeanSmallProblems/Erdos677/Exclusive.lean) 证明

$$
 AB\mid\frac{D_*}{\gcd(D_*,\operatorname{lcm}(k,d,X))}.
$$

周期损耗中出现额外命中的素数幂必在全表重复。再扣掉两边额外命中数相同的平移、反射和长度固定层，就得到上式。

[LocalSample](../LeanSmallProblems/Erdos677/LocalSample.lean) 把逐格同余模数从 $g_z/\gcd(g_z,L_k)$ 提高到 $U'_z$。其证明只需要左右二项式递推中出现的分母，即各自的实际偏移范围。[ExclusiveTest](../LeanSmallProblems/Erdos677/ExclusiveTest.lean) 证明，对任意保留格集 $S$，周期系数通过所有加强同余当且仅当 $W'(S)\mid R$。

若 $m>n+k$，$P_m\le(k-1)!G$，$24ck\le m+1$，同一个 $(C,F)$ 通过全部有效共同尺度和正反窗口。对所有满足 $W'([k]^2\setminus S)\le (L_k/D_*)c^k$ 的 $S$，同时有 $R<W'(S)$，故周期系数在 $S$ 上全通过等价于碰撞。删除量现在按新模数计算。这个等价式自身没有保证 $R>0$。

## 3. 不假设碰撞的方向总和

选择整数 $h\ge k$。把 $g_z>h$ 的格子按既约对 $(u,v)=((m+i)/g_z,(n+j)/g_z)$ 分组。记

$$
 a=\max(h,\lfloor m/u\rfloor,\lfloor n/v\rfloor),\qquad
 b=\min(\lfloor(m+k)/u\rfloor,\lfloor(n+k)/v\rfloor).
$$

这些公因数的全部取值恰为 $a<g\le b$。只取非空组，令 $c_{uv}=\lceil k/u\rceil$，$W_c=\sum c_{uv}$。按 [DirectionSieve](../LeanSmallProblems/Erdos677/DirectionSieve.lean) 和 [SieveHeight.exact_sieve](../LeanSmallProblems/Erdos677/SieveHeight.lean)，删去任意方向后仍可精确恢复 $\operatorname{lcm}(L_h,N_*)$。取 $s=0,t=1$ 保留所有格子，即可上界 $G$。

每段贡献整除 $L_h\binom b{b-a}$，其中 $L_h$ 只需计入一次。取 $B=\lfloor m/k\rfloor+2$，则 $b\le Bc_{uv},\ b-a\le c_{uv}$。由 [BinomialRate](../LeanSmallProblems/Erdos677/BinomialRate.lean)、[FareyCost](../LeanSmallProblems/Erdos677/FareyCost.lean) 和 [DirectionCost](../LeanSmallProblems/Erdos677/DirectionCost.lean)，

$$
 G\le4^h(3B)^{W_c},\qquad
 2h^2 W_c\le h^2(k+1)+4k(kh+m+k).
$$

求和的关键是把 $v/u$ 放大平移到 $(m+k)v/u-n\in[0,2k]$。每个既约分数与前一项的间距至少 $h/u$，所以除首项外的所有 $c_{uv}$ 可以用这些间距的总和控制。首项用 $u\ge2$。详见[纸笔推导第 2 节](erdos677-cofactor-sieve.md)。

### 显式范围

对所有 $k\ge8$，所有整数 $b_0\ge16,\ J\ge1$，若

$$
 729\cdot256^{b_0}J^4 k<m,\qquad 32(m+k)\le(b_0 k)^2,
$$

则 [SieveHeight.tolerant 和 deficit](../LeanSmallProblems/Erdos677/SieveHeight.lean) 给出

$$
 (kJ)^k G < (m+1)^k,\qquad \boxed{V>J^k}.
$$

取 $h=b_0k$，第二个条件恰使上面的估计给出 $4W_c\le3k$。若第一个结论不成立，取四次方再消去 $k$ 次幂，利用 $Bk\le3m$，得到 $m^4\le729\,kJ^4 4^{4b_0}m^3$，与第一个条件矛盾。又 $(m+1)^k\le k^k M_m$，得第二个结论。取 $J=1$ 即排除弱高度条件 $(m+1)^k\le(k-1)!G$，同时有 $R>0$。

这里的常数很大。令 $C_0=729\cdot256^{b_0}J^4$，高度带含整数当且仅当 $32((C_0+1)k+1)\le(b_0 k)^2$。固定 $b_0,J$ 后，$k\ge C_0+2$ 时 $m=(C_0+1)k$ 就在带内。不能把这个判据解释为对每个小长度都排除了一段非空范围。

### 不保留线性门槛的统一版本

记 $q_k=\lfloor\log_{256} k\rfloor$。[ExponentialDeficit.exponential](../LeanSmallProblems/Erdos677/ExponentialDeficit.lean) 证明

$$
 \boxed{\exists K,\ \forall k\ge K,\ \forall m\ge n+k,\quad
 32(m+k)\le(kq_k)^2\Longrightarrow V>2^k.}
$$

1. 对固定 $C_1$ 和 $m\le C_1 k$，有 $L_{m+k}\mid L_m V$。由 Mathlib 的 Nat.tendsto_log_lcmUpto_div_atTop，$\log L_a/a\to1$。取 $\varepsilon=(1-\log 2)/(2C_1+1)$，充分大时 $\log L_{m+k}-\log L_m>k\log 2$。这里用自然对数。
2. 若 $V\le2^k$，先取任意固定 $b_0$，排除上一节的线性分支，得到 $m$ 最终超过任意给定常数乘 $k^2$。再取 $b_0=q_k$，因 $256^{q_k}\le k$，线性分支的门槛至多 $729\cdot 2^4 k^2$，也被排除。

定理未给出 $K$ 的具体数值。对任意 $E>0$，取 $S_E=\{x\in I_m:x\nmid\operatorname{lcm}(M_n,E)\}$。由 $V\mid E\prod_{x\in S_E}x$，同一高度范围和同一个 $K$ 下，所有 $E$ 同时满足

$$
 2^k<E(m+k)^{\#S_E}.
$$

这刻画了即使吸收部分差异后仍需保留多少行。这里的失败行按整数整除定义，区别于第 2 节的局部同余失败。

## 4. 所有方向和两起点间距

[DirectionDistance](../LeanSmallProblems/Erdos677/DirectionDistance.lean) 与 [JointDistance](../LeanSmallProblems/Erdos677/JointDistance.lean) 允许右段长 $r\ge k$，只要求 $M(m,r)\mid M_n$。记 $a=s+t>0$，$s,t$ 是任意非负整数，不要求互素，$\delta=|tm-sn|$。对 $k\ge2$，

$$
 m+1\le k\left[12\left(\left\lfloor\frac{\delta}{ak}\right\rfloor+2\right)\right]^a .
$$

对齐格存在时，用[单格方向界](../LeanSmallProblems/Erdos677/CofactorHeight.lean)。否则每个公因数整除对应非零差的绝对值。全部差值落在一段长度 $ak$、起点至多 $\delta$ 的正整数区间内，再用二项式上界。更长右段只需取其前 $k$ 项。

对充分大的 $k$，所有 $m,n,r,s,t$ 同时满足

$$
 k q_k^2(ak)^a<64[12(\delta+2ak)]^a .
$$

因此固定方向时，$\delta$ 至少为 $k^{1+1/a}(\log k)^{2/a}$ 量级。方向可以随 $k$ 改变，但当 $kq_k^2<64\cdot24^a$ 时，上式由 $\delta\ge0$ 自动成立。取 $s=t=1$ 得

$$
 \boxed{k^3q_k^2<2304(d+4k)^2.}
$$

取 $s=1,t=0$ 则得到左起点的平方对数下界 $k^2 q_k^2<768(n+2k)$。

## 5. 上一轮未命中任何单方向的起点族

[GapFamily](../LeanSmallProblems/Erdos677/GapFamily.lean) 对整数多项式 $P$、整数 $c$ 和 $P(d)=cn$，证明 $g_{ij}\mid |P(j-i)+cj|$。一行所有这些值的最小公倍数由此给出右段该项的整除约束。若 $d^2+w=an$，$w\ge0,a>0$，单向整除推出 $M_m\mid L_{(k-1)^2+w+ak}$。

取上一轮的 $n=(b+1)^2k,\ m=(b+1)(b+2)k$，则 $d^2=kn$。若 $M_m\mid M_n$，每个 $k\ge2$ 都满足 $b+1<4^{k-1}$，且充分大时还必须有 $k q_k^2<32((b+1)(b+2)+1)$。这是对整族的双侧筛选，仍有未排除范围。

## 6. 参考与核验

此前的[六频判据](erdos677-sums.md)包含更强的纸笔渐近估计，解析步骤未全部形式化。本次没有用这些外部估计。Exa 检索核对了 [Kapre](https://hexagonmath.org/2612.05245) 的分离结果和 [Danesh–Bianchetti](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) 的间距问题。另查到 [Wang 的分区研究 v1.5](https://doi.org/10.5281/zenodo.25211440)，摘要声称在极大长度排除更高的多项式起点范围。这里没有复核或引用其数值证书，也未据检索声称优先权。

13 个新模块已接入 All，专题构建通过。82 项新增公开结论的公理输出仅用标准公理。未做数值枚举，原猜想的占位仍在。下一步可利用真实方向的区间端点、方向间重复素数幂以及周期系数同余，改进第 3 节将最小公倍数放大为所有二项式之积造成的损失。高于相应门槛的任意起点尚未统一排除。
