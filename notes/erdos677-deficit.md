# Erdős 677 的缺失因子、候选分离与部分匹配

2026-12-26。原题仍开放。本轮采取共同结构路线。沿用 [Signal](erdos677-signal.md) 的区域读数和 [高度笔记](erdos677-height.md) 的弱幂界。只用库内已证引理，不使用 Kapre 或 Wang 的外部假设。

## 一次记录任意多格的误差

记 $M_a=\operatorname{lcm}(a+1,\dots,a+k)$，$P_a=\prod_{i=1}^k(a+i)$，$L=\operatorname{lcm}(1,\dots,k)$，$F=(k-1)!$。对 $z=(i,j)$ 令 $g_z=\gcd(m+i,n+j)$，$U_z=g_z/\gcd(g_z,L)$，$W_S=\prod_{z\in S}U_z$，全表简写 $W$。使用 Readout.point 的互素整数对 $(x_z,y_z)$。给任意非负系数 $A,B$ 定义

$$
 q_z=\gcd(U_z,|Ax_z-By_z|),\qquad d_z=U_z/q_z,\qquad
 Q_S=\prod_{z\in S}q_z,\qquad D_S(A,B)=\prod_{z\in S}d_z.
$$

[Deficit.lean](../LeanSmallProblems/Erdos677/Deficit.lean) 中 split、powers、multiply_iff 证明 $Q_SD_S=W_S$，且对任何自然数 $t$，

$$
 D_S(A,B)\mid t\quad\Longleftrightarrow\quad
 \forall z\in S,\quad tAx_z\equiv tBy_z\pmod{U_z}.
$$

故 $D_S$ 是最小正共同乘数。各格缺失因子两两互素，任意不同阶 $e_z$ 也可将逐格整除 $d_z^{e_z}\mid t$ 合并为一次乘积整除。空集乘积为一。$D_S$ 保留每个未通过的素数幂，不能从它单独恢复已经通过部分的大小，须同时保留 $W_S$。本轮的 $D_S$ 与旧单格候选集合 $\mathcal D_{ij}$、删格代价 $\Lambda$ 用途不同。

## 弱高度和两个起点

下文取 $k>0$，$m\ge n+k$。弱高度指 $(m+1)^k\le FLW$。Height.central 给出

$$
 FL\le\prod_{i=k+1}^{2k-1}i,\qquad
 2^{k-1}FL\le(3k)^{k-1},\qquad 2^kFL<(3k)^k.
$$

第二步以 $i\mapsto 3k-i$ 首尾配对再取平方根，适用于奇偶长度和空乘积。paired、short_bound、floor_mass 给出
$2(m+1)\le\max(3k,2W)$ 以及 $3kc\le 2(m+1)\Rightarrow c^k<W$。

固定一张 Plan，只要 $2W\ge k$，上界就推出 $k\le m<k+W,\ 0\le n<W$。若标准余数为 $m_0,n_0$，唯一可行候选为

$$m=k+((m_0+2W-k)\bmod W),\qquad n=n_0.$$

[Separation.lean](../LeanSmallProblems/Erdos677/Separation.lean) 的 recover、direct 在这个候选上同时检验分离、实际实现、弱高度与任意附加谓词。旧 weak_direct 要求 $W\ge16k$，直接用未平移的代表元。新结论没有保证候选存在。

## 禁止区间

用 $A_0,B_0$ 表示线性顺序为 $A_0P_m=B_0P_n$ 的周期系数，记 $D=D_{\rm grid}(A_0,B_0)$。gap 把 paired 与 Height.promote 结合。弱高度下，

$$D[24k(m+k)]^k<(m+1)^{2k}\quad\Longrightarrow\quad M_m=M_n.$$

因此对任意正整数 $c$，若 $m+1\ge(24c+1)k$，criterion 给出

$$M_m=M_n\quad\Longleftrightarrow\quad (m+1)^k\le FLW\ \land\ D\le c^k.$$

相等会迫使 $D=1$。故在弱高度下，$1<D\le c^k$ 不可能。取 $c=1$ 把旧全通过门槛 $65k$ 改为 $25k$。取 $c=7$，只须 $m+1\ge169k$ 即可排除 $1<D\le7^k$。这里的高度是明示条件，无须假定所有反例都在这个范围。

## 两组系数同时近似通过

对任意区域、任意两组非负系数 $(A,B),(C,E)$，取两组缺失乘积的最小公倍数 $t$。Separation 中 cross、distance 证明

$$ W_S\mid t\,|AE-BC|.$$

由 Signal.product_test 对两组系数同乘 $t$ 后的结果交叉消元，得到右式再乘 $P_m$、$P_n$ 都被 $W_S\gcd(P_m,P_n)$ 整除，取最大公因数即可。这里没有预设碰撞。若四个系数都不超过 $4^k$，弱高度成立且 $m+1\ge24ck$，全表上 $t\le c^k$ 即推出 $AE=BC$。正分母时比值唯一。应注意两组分别小于 $c^k$ 并不足以直接套用这个最小公倍数上界。

特别地，若某辅助系数满足
$0<D_S(A,B)|AB_0-BA_0|<W_S$，则碰撞不可能。exclude 对任意区域给出这一检验。尚未找到对所有潜在反例都满足此界的辅助系数。

## 从缺失因子到不同行列

[Spread.lean](../LeanSmallProblems/Erdos677/Spread.lean) 允许先乘任意正整数 $t$。若此后所有失败格被行集 $I$ 和列集 $J$ 覆盖，则

$$D\mid t\prod_{i\in I}\frac{m+i}{\gcd(m+i,L)}
             \prod_{j\in J}\frac{n+j}{\gcd(n+j,L)}.$$

每个缺失素数幂只需计一次。若 $1\le r\le k$ 且 $D>t(m+k)^{r-1}$，则至少有 $r$ 个行列均互异的剩余失败格。证明在 Hall 定理中加入 $k-r$ 个备用列。forced 将此与 gap 合并。

弱高度成立且 $M_m\ne M_n$ 时，若 $m+k\ge\max(50k,(25k)^a)$，且 $a(k-r+1)\ge k$，则原矩阵至少有 $r$ 个行列均互异的失败格。取 $a=2$ 得到超过一半的行列。也可从一个已知失败格推出不等，再应用该定理。它没有单独证明第一个失败格存在。

## 每条直线可以容纳多少非平凡格

[Occupancy.lean](../LeanSmallProblems/Erdos677/Occupancy.lean) 不需要弱高度或两个区间分离。对 $H\ge k$，令 $S$ 中每格满足 $g_z/\gcd(g_z,L_H)>1$。若 $N>0$ 且逐格有 $g_z^{e_z}\mid N$，则

$$ (H+1)^{\sum_{z\in S} e_z}\le N.$$

直接复用 Cuts.witness 与 Cross.unique_pair。每格可选一个超过 $H$ 的素数幂整除 $g_z$，不同格选到的底素数必不同。取直线 $ai+bj=c$ 和 $N=|am+bn+c|\ne0$，得到 $(H+1)^{|S|}\le N$。特别地，$\max(m,n)+k<(H+1)^2$ 时，所有非平凡格互不同行、互不同列。这里计数的是非平凡格，未通过的格子只是其子集。

## 核验与下一步

统一入口构建通过。对四个新增文件的 30 个公开定理和引理分别执行公理检查，均只依赖 propext、Classical.choice 和 Quot.sound。没有枚举、外部假设或独立复核。下一步要找独立于相等假设的辅助系数或几何限制，打破全表 $D=1$ 的可能性。匹配下界不能倒过来用作首个失败格的存在证明。
