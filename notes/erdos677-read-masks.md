# 任意删项该保留哪些位置

2026-12-29。[主文](erdos677-reads.md)的无校正版本。设 $n=k-1\ge1,\ t>n,\ I=\{0,\ldots,n\}$。记 $c_i=|A_i(t)|,\ R_i=(t-i)/\gcd(t-i,L_n),\ D_t=\prod_i R_i$。以下普遍性都是对给定 $n$ 的**所有**平移而言，允许预先去掉任意一个有界高度区间。

## 1　单个素数幂上没有第三种形状

给定素数 $p$，写
$$
 s=\lfloor\log_p n\rfloor,\quad h=p^s,\quad z=n\bmod h,\quad
 C_b=\{i\in I:i\bmod h=b\}\qquad(0\le b<h).
$$
最长的同余类恰为 $C_0,\ldots,C_z$，每个含 $\lfloor n/h\rfloor+1\ge2$ 个位置。对 $p>n$ 只有一个类 $I$。

**二分定理。** 对每个 $a\ge1$，令 $E_a=\{i:p^a\nmid c_i\}$。

* $p^a\mid D_t$ 时，$E_a$ 是单点，且该位置的有符号系数模 $p^a$ 为一。
* $p^a\nmid D_t$ 时，$E_a$ 包含整个最长类。不同的 $a>v_p(D_t)$ 可以共用同一最长类。

第一项由[主文 (1)](erdos677-reads.md)立即得到。为证第二项，取 $q=p^r,\ r\ge1$。令 $u_r=u\bmod q$。对 $c_i=\binom ti\binom{t-i-1}{n-i}$ 分别用 Kummer 公式。第 $r$ 层的进位数是
$$
 \begin{aligned}
 \eta_r(i)
 &= [t_r<i_r]+[(t-i-1)_r<(n-i)_r]\\
 &=\begin{cases}0&t_r=i_r,\\
 [t_r\le n_r]+[n_r<i_r]&t_r\ne i_r .
 \end{cases}
 \end{aligned}                                                     \tag{1}
$$
确实，若 $t_r=i_r$，则 $(t-i-1)_r=q-1$。其余两种大小关系分别代入带借位的减法即可。于是 $v_p(c_i)=\sum_{r\ge1}\eta_r(i)$。

把 $r=0$ 的模数定为一，取
$$
 \ell=\max\{0\le r\le s:t_r\le n_r\},\qquad b=t_\ell.
$$
余数沿整除链不减，故 $b\le n_\ell\le z$。对每个 $i\in C_b$，所有 $r\le\ell$ 都有 $i_r=t_r$，所有 $\ell<r\le s$ 都有 $i_r=b\le n_r<t_r$，低层贡献全为零。

超过 $s$ 后每层至多贡献一。若 $t_{s+a}\le n$，取 $i=t_{s+a}$ 就会有 $p^{s+a}\mid t-i$，因而 $p^a\mid R_i$。第二种情形下必有 $t_{s+a}>n$，其后的层也全部为零。因此 $C_b$ 上 $v_p(c_i)\le a-1$。同一个 $\ell$ 不依赖 $a$。

进一步，$r>s$ 时 $t_r\le n$ 的层恰有 $e=v_p(D_t)$ 个，均指向同一位置 $i_*$（若 $e=0$ 无须选取）。故 $a>e$ 时有精确形状
$$
              E_a=\{i:\sum_{r=1}^s\eta_r(i)<a-e\}.                   \tag{2}
$$
唯一可能少计的 $i_*$ 低层贡献为零，故仍属于两端集合。特别地 $E_a$ 是完整同余类的并。式 (2) 为纸笔推论。

[ReadDigit](../LeanSmallProblems/Erdos677/ReadDigit.lean) 核验了 (1) 及求和。[ReadCover](../LeanSmallProblems/Erdos677/ReadCover.lean) 的 `mark`、`bound` 给出同时适用的最长类。[ReadLift](../LeanSmallProblems/Erdos677/ReadLift.lean) 的 `one`、`wholeClass`、`separate` 给出两种形状和有向不整除的等价判据。

## 2　只取一次公因数的充要条件

取 $S\subseteq I$，希望只用 $S$ 外的系数恢复 $S$ 上的高层。对任意下界 $H$，
$$
\boxed{
\begin{aligned}
&\forall t>\max(n,H),\quad \gcd_{i\notin S}c_i=\prod_{i\in S} R_i\\
&\quad\Longleftrightarrow\quad
  \text{对每个素数，每个最长类都至少有一个位置在 }S\text{ 外。}
\end{aligned}}                                                       \tag{3}
$$
若右边成立，整除左侧公因数的素数幂不可能留下一个最长类。故它属于某一 $R_i$，而该 $i$ 必在 $S$ 中。反向整除永远成立。

若漏掉一个最长类 $C_b$，取任意 $e\ge1$，令
$$
                            t=p^{s+e}+b.
$$
$p^e\mid R_b$，又 $t<p^{s+e+1}$，故 $v_p(D_t)=e$。在 $C_b$ 外，层 $r=s$ 就给出至少一次进位，层 $s+1,\ldots,s+e$ 又各给一次，故 $p^{e+1}$ 整除外面所有系数。$s=0$ 时类外没有位置，公因数按零计算。于是 $E_{e+1}$ 正好等于 $C_b$，多读出的素数层不可能靠提高高度门槛消除。[ReadBad](../LeanSmallProblems/Erdos677/ReadBad.lean) 核验了构造和 `criterion`。

**精确宽度。** 每个最长类首尾差都是 $n-(n\bmod h)$。令
$$
 B=\min_{p\ {\rm prime}}\big(n-(n\bmod p^{\lfloor\log_p n\rfloor})\big).
$$
若 $S$ 落在 $B$ 个连续位置内，就不可能包含完整最长类。前缀 $\{0,\ldots,w-1\}$ 在 $w>B$ 时已经包含某个 $C_0$，因而 $B$ 是统一的最优宽度。又 $n\bmod h<h\le n-(n\bmod h)$，故 $B\ge\lceil(n+1)/2\rceil$。特别地，任取相差至多一项的左右两半 $S,T$，
$$
                         M_t=L_n\gcd_{i\in S}c_i\gcd_{i\in T}c_i .
$$
当 $n=2^u-1,\ u\ge1$，$p=2$ 已使 $B=(n+1)/2$。见 [ReadHalf](../LeanSmallProblems/Erdos677/ReadHalf.lean) 的 `sharp`、`half`、`interval` 和 `compare`。

**另一条只用窗口的充分性证明。** 若 $S$ 落在上述宽度内，对每个素数补成 $[b,b+w)$，其中 $w=n-(n\bmod h)$。若 $p^a$ 整除该窗口外的每个系数，由 Pascal 递推逐步把二项式起点向右移动，得到 $p^a\mid\binom{t-b}w$。用 $w\binom{t-b}w\mid\operatorname{lcm}(t-b-w+1,\ldots,t-b)$ 和 $h\mid w$，可在窗口内找到承载 $p^a$ 的 $R_i$。本位系数余一迫使 $i\in S$。这说明窗口法和逐层法为什么在短段上给出相同结果。见 [ReadWindow](../LeanSmallProblems/Erdos677/ReadWindow.lean) 的 `locate` 和 [ReadBlock](../LeanSmallProblems/Erdos677/ReadBlock.lean) 的 `block`。逐层法还允许位置有缺口。

## 3　先分组取最小公倍数，再合并

设 $\mathcal F$ 是 $I$ 中若干位置组，每组至少两个不同位置。则对任何 $H$，
$$
\begin{aligned}
 &\forall t>\max(n,H),\quad
 \gcd_{S\in\mathcal F}\operatorname{lcm}_{i\in S}c_i=D_t\\
 &\quad\Longleftrightarrow\quad
 \text{每个素数的每个最长类都完整包含某一组 }S\in\mathcal F.          \tag{4}
\end{aligned}
$$
每组有至少两点，故单点不能使一整组都不被 $p^a$ 整除。反之，若 $E_a$ 包含一整个最长类，右侧确保有一整组都不被 $p^a$ 整除。必要性仍用 $E_{e+1}=C_b$ 的任意高构造。这正是 [ReadNet.criterion](../LeanSmallProblems/Erdos677/ReadNet.lean)。单点组不能普遍奏效，可将该点安排成某个高层的唯一提供者。

两项纸笔推论给出代价，均限于无周期校正的 (4)。

* **最少要读几个不同位置。** 只许使用 $T\subseteq I$ 时，可行当且仅当 $T$ 与每个最长类至少交两点，取 $T$ 中所有二元组即够。对达到 $B$ 的素数有 $k-B$ 个互不相交的最长类，故至少要 $2(k-B)$ 个位置。取首尾各 $k-B$ 个即可，因为每个最长类的首、末位置分别在这两个区间中。
* **最少要取多少组。** 对 $n\ge2$，最少为 $\sum_{p\le n}(1+n\bmod p^{\lfloor\log_p n\rfloor})$，求和只取素数。不同素数各自的 $h$ 都大于 $\sqrt n$，因为 $h\ge p,\ hp>n$。两个位置不可能相差两个不同 $h$ 的公倍数。故同一组不能同时放入不同素数的最长类。各类取一对首末位置达到下界。$p>n$ 的条件自动成立。$n=1$ 时只需一组。

这里的下界没有覆盖已知相位的公式。[主文 (5)](erdos677-reads.md)说明一旦允许用相位校正，任意固定两点就足够。
