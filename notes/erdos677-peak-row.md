# Erdős 677 的最高素数幂与低高度二次型

## 1. 对同一对中心的限制

令 $k\ge2$，$m\ge n+k,\ n\ge0$，$X=2m+k+1,\ Y=2n+k+1$，$\tau_i=k+1-2i$，$1\le i\le k$，$M_z=\operatorname{lcm}(z+1,\ldots,z+k)$。假设单向整除
$$
 M_m\mid M_n . \tag{1}
$$
所有结论因此适用于原题的碰撞。以下是纸笔推导，不预设起点剩余类。

取整数 $a,b,c,N$，设
$$
 P(u,v)=au^2+buv+cv^2-N,\qquad P(X,Y)=0,\qquad
 H=\max(1,|a|,|b|,|c|,|N|/k^2).
$$
在[二阶选行](erdos677-bent-rows.md)的适用范围，合法行的 $N$ 可以在求出中心前由该文式 (3) 给出。因此可以用本页的判据提前排除一个带。也可取任意多条合法行的**整数线性组合**，$N$ 直接作同一组合，组合本身无须再满足选行的大小界。对由独立来源给出的整二次型等式也同样适用。

**两条结论。**

1. 对任意一族这类等式，包括退化或线性相关的等式，§2 给出只用偏移网格及同一组读数的显式最高幂检验。它适用于任意 $k$。
2. 对任一 $N\Delta\ne0$ 的二次型，其中 $\Delta=b^2-4ac$，令 $\sigma=4$ 若 $b=0$，否则 $\sigma=2$。一致地有
$$
 \boxed{\log m\le\left(\frac{k}{\sigma}+O(1)\right)
  \big(\log H+\log k+\log\log(3Hk)+O(1)\big)}
 \qquad(k\to\infty). \tag{2}
$$
常数绝对，实际排除可用 §3 的显式式子。特别地若 $H\le k^D$，$D\ge0$ 固定，则 $\log m\le ((D+1)/\sigma+o(1))k\log k$。直接将所有偏移二次型的绝对值相乘，括号中会出现 $2\log k$。这里用到每个素数只能取一次最高幂，量化了同一素数落在其他格子的损耗。

## 2. 任意多行和任意支撑的判据

给定一族 $\{P_\lambda\}$，对每格令
$$
 G_{ij}=\gcd_\lambda |P_\lambda(\tau_i,\tau_j)|,
$$
全零时取 $0$。无限族的最大公因数等于生成理想的非负生成元，非零时由有限子族达到。也可给不同格使用不同的子族。令 $I$ 为任意非空行集，要求在 $I\times[1,k]$ 上全部 $G_{ij}>0$。

对每个 $i\in I$ 和每个最高幂 $\ell^e\Vert(m+i)$，(1) 保证存在 $j$ 使 $\ell^e\mid n+j$。于是
$$
 X\equiv\tau_i,\quad Y\equiv\tau_j\pmod{2\ell^e},\qquad
 2\ell^e\mid G_{ij}.
$$
所取 $j$ 同时适用于所有二次型。又每个 $G_{ij}$ 都是偶数，因为 $X,Y,\tau_i,\tau_j$ 同奇偶。因此
$$
 \operatorname{lcm}_{i\in I}(m+i)\ \mid\
 \operatorname{lcm}_{i\in I,\,j}(G_{ij}/2).
$$
若 $M_m=M_n$，还可反向用任意列集。对任意非空行集，乘积除以最小公倍数整除 $(k-1)!$，因为每层 $\ell^a$ 只计第一个命中之外的个数，至多 $\lfloor(k-1)/\ell^a\rfloor$。故
$$
 \boxed{\frac{(m+1)^{|I|}}{(k-1)!}
 \ \le\ \operatorname{lcm}_{i\in I,\,j}(G_{ij}/2).} \tag{3}
$$
当 $Y\in[T,2T]$，可把左端的 $m+1$ 换成 $(T+k+1)/2$。在右端先求逐格公因数，再合并最高幂。用各个二次型分别检验时，可能给同一素数幂选择不同的 $j$，从而漏掉 (3) 的联合限制。

若用同一组读数，还可将右端的逐格公因数理解为全部整数行组合在该格残差的最小正值。直接对行作可逆整基变换不会改变 (3)。只要 $G_{ij}=0$ 就不能用该格提供有限上界，故用 (3) 时须完整删去有这种格子的行。若每行都有少量例外，可改用[任意删格界](erdos677-multiscale.md)式 (6)。

## 3. 对一条非退化二次型保留各素数的重复次数

以下 $N\Delta\ne0$。取 $I$ 为没有整零点 $(\tau_i,\tau_j)$ 的所有行，写 $s=|I|$，$e=k-s$。$I$ 在 $i\mapsto k+1-i$ 下不变。$b\ne0$ 时按 $(u,v)\mapsto(-u,-v)$ 分轨，$b=0$ 时按两坐标独立反号分轨。轨道数分别是
$$
 R=\frac{sk+\mathbf1_{\{0\in\tau_I\}}\mathbf1_{\{k\text{ 奇}\}}}{2}
 \quad\text{或}\quad \lceil s/2\rceil\lceil k/2\rceil,
 \qquad \tau_I=\{\tau_i:i\in I\}.
$$
每轨只需一个值，绝对值不超过 $4Hk^2$。为简单起见，以下放宽 (3) 不再除以 $2$。

对素数 $\ell$，令 $n_\ell$ 为 $I\times[1,k]$ 内满足 $P(\tau_i,\tau_j)\equiv0\bmod\ell$ 的格数。至少 $\lceil n_\ell/\sigma\rceil$ 条轨上 $\ell$ 出现一次或更多。其中最高的一次可进入最小公倍数，其他轨的贡献必须扣除。设 $\mathcal G$ 为不超过 $k$ 且不整除 $2N\Delta$ 的素数集。对 $\ell\in\mathcal G$ 令
$$
 D_\ell=\max\left(0,(\ell-1)\lfloor k/\ell\rfloor^2-2e\lceil k/\ell\rceil\right).
$$
则 $n_\ell\ge D_\ell$。事实上 $\mathbb F_\ell$ 上方程 $P=0$ 有至少 $\ell-1$ 个点。$c\ne0\bmod\ell$ 时配方为 $(2cv+bu)^2=\Delta u^2+4cN$。对非零 $\gamma$，$\sum_{u\bmod\ell}\chi(u^2-\gamma)=-1$，由计数 $(u-w)(u+w)=\gamma$ 即得，所以该曲线有 $\ell-\chi(\Delta)$ 个点。$c=0\bmod\ell$ 时每个非零 $u$ 恰给一个 $v$。无论哪种情况，固定 $u$ 最多给两个 $v$。因 $2$ 在该域可逆，每种偏移剩余类至少出现 $\lfloor k/\ell\rfloor$ 次，每一删行至多损失 $2\lceil k/\ell\rceil$ 次命中。

当 $s>0$，对所有这些素数同时扣除得到显式界
$$
 \boxed{\displaystyle
 s\log(m+1)\le\log((k-1)!)+R\log(4Hk^2)
 -\sum_{\ell\in\mathcal G}\max(0,\lceil D_\ell/\sigma\rceil-1)\log\ell.} \tag{4}
$$
右端只涉及给定行和长度。允许用任意素数上的真实 $n_\ell$ 代替下界，也可逐素数幂分别扣除重复轨。

## 4. 一致估计

先给删行数的界。平面曲线 $P(u,v)=0$ 在 $[-k,k]^2$ 的偏移网格上至多有 $34 k^{2/3}$ 个点。若 $c\ne0$，在 $\Delta u^2+4cN>0$ 上写成两支函数，各分支的二阶导数为 $\pm 2\Delta N/(\Delta u^2+4cN)^{3/2}$。定义域至多分两段，每段每支再分至多两条单调弧，加上判别式为零处至多两个点。若 $c=0$，则 $v=(N-au^2)/(bu)$，以 $u=0$ 分两段，每段同样可分至多两条单调弧。

在一条单调弧上按 $u$ 排序，相邻差向量除以 $2$ 后为整数向量，斜率严格单调，向量不会重复。它们第一坐标为正，第二坐标同号且非零，所有向量的两坐标绝对值之和合计至多 $2k$。两个坐标绝对值都不超过 $k^{1/3}$ 的至多 $k^{2/3}$ 个，其余至多 $2k^{2/3}$ 个。故每弧至多 $1+3k^{2/3}$ 个点，这就证明所需估计，特别地 $e\le34k^{2/3}$，充分大时 $s\ge k/2$。

令
$$
 \Omega=\sum_{\substack{\ell\mid 2N\Delta\\\ell\le k,\ \ell\ {\rm prime}}}
       \frac{\log\ell}{\ell}.
$$
由 $D_\ell\ge k^2/\ell-k^2/\ell^2-2k-4ek/\ell$ 得到 (4) 的扣除量至少为
$$
 \frac{k^2}{\sigma}(\log k-\Omega)-O(k^2+ek\log k)
 =\frac{k^2}{\sigma}(\log k-\Omega-O(1)).
$$
这里用了 $\sum_{\ell\le x}\log\ell=O(x)$ 及 $\sum_{\ell\le x}(\log\ell)/\ell=\log x+O(1)$，求和只取素数。前者由 $\operatorname{lcm}(1,\ldots,\lfloor x\rfloor)\le4^x$ 即可，后者在 $\log(\lfloor x\rfloor!)$ 的素数幂和中只保留第一次幂，较高次合计 $O(x)$，去掉取整也只损失 $O(x)$。

因 $\log k-\Omega\ge-O(1)$，将 (4) 除以 $s$ 后，扣除量至少为 $(k/\sigma)(\log k-\Omega-O(1))$。又 $R/s=k/\sigma+O(1)$。最终
$$
 \log m\le(k/\sigma+O(1))(\log H+\log k+\Omega+O(1)).
$$
取 $J=\max(2,\log|2N\Delta|)$。不超过 $J$ 的素数在 $\Omega$ 中共贡献至多 $\log J+O(1)$，其余合计不超过 $\log|2N\Delta|/J\le1$。由 $|2N\Delta|\le10H^3 k^2$ 得 (2)。

## 5. 接入与限制

对原题，真实碰撞给出[周期系数预算](erdos677-scale-primes.md)及严格五系数条件，在 $Y\ge k^{24}$ 的带内再由[二阶选行](erdos677-bent-rows.md)读出整数值。对这些行先作 §2 的联合检验，或对任意低高度组合使用 §3。若三条独立行已经读出唯一解，(3) 仍是这个解必须满足的原始区间条件。这里没有假定三行必有小系数组合，也没有把该联合检验的通过当成原式成立。

[固定长度的大公因数限制](erdos677-gcd.md)和[直线截面](erdos677-ray-obstruction.md)使用乘积方程、局部高阶消去与结式。本页 (3)–(4) 使用的是单向整除与同一组偏移下的整数值，允许按不同素数去掉所有非最高层的重复贡献。格上严格凸弧的计数采用经典的不同斜率论证。未作首创性认定，以上未在 Lean 中形式化。一般三行的系数可能远超 (2) 能排除的范围，原问题仍未解决。

### 与实方向结式界的比较

若另有 $1<X/Y<\xi=(B/A)^{1/k}<4$，$AB\mid L_{k-1}$，以及
$|X/Y-\xi|\le C_0 k^2/Y^2$，$C_0$ 为绝对常数，就可以独立使用[结式估计](erdos677-count-read.md) §2。本段取 $k\ge5$。对严格五系数高处候选这些前提都成立。本段还要求 $Q(T)=aT^2+bT+c\not\equiv0$，即使用的单行或行组合的三个系数不全为零。此时
$$
 |Q(\xi)|\le(1+9C_0)Hk^2/Y^2 .
$$
$\xi$ 的次数至少三，所以 $Q(\xi)\ne0$。在其余共轭处用 $|Q|\le21H$，得到 $Y^2\le A^2(21H)^{k-1}(1+9C_0)Hk^2$，从而
$$
 \log Y\le(k/2)\log H+O(k)
$$
（$A\le4^k$）。当 $b=0$ 且 $k$ 偶时，可以用 $\xi^2$ 和 $aT+c$，把 $k/2$ 降到 $k/4$。这些情形下，单用 (2) 的渐近界没有超过结式。单向整除 (1) 本身并不提供这里的实方向。

**奇数长度的应用。** 若 $k$ 奇，$\xi^2$ 可能有次数 $k$。此时在 $b=0$ 的情形中，(2) 仍有 $k/4$，于是对 $H\ge k^{1+\delta}$、$\delta>0$ 固定、$k$ 充分大时，它比上面一般的次数 $k$ 结式界更强。可以直接排除整带。事实上，给定 $T\le Y\le2T$，若存在非零整数 $a,c$ 使
$$
  |a\xi^2+c|\le |a| k^2/T^2,
$$
则令 $N=aX^2+cY^2$，有 $|N|\le(4+8C_0)|a| k^2$。若 $N\ne0$，(2) 对 $H_0=\max(|a|,|c|)$ 给出
$$
 \log T\le (k/4+O(1))(\log H_0+\log k+\log\log(3H_0k)+O(1)).
$$
若 $N=0$，写 $X/Y=p/q$ 为最简比，得 $q^2\mid a$。直接用 $0<Bq^k-Ap^k$ 为正整数及 $|\xi-p/q|\le C_0 k^2/Y^2$ 得 $\log T\le(k/4)\log H_0+O(k)$，故同一上界仍成立。此推论不必先求 $N$。若给定两条已读混合行，可取 $b_2P_1-b_1P_2$ 去掉混合项，但必须按组合后的实际高度估计。没有证明任意带都能找到满足这里大小要求的 $a,c$。
