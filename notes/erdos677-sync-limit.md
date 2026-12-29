# 总积比相同的两列何时一定相同

2026-12-29。[主文](erdos677-sync.md)的无序版本。这里给出一个完全显式的**纸笔定理**。它给“不同的另一列”一个统一的间距上界。原列自己不受这个上界限制。这里只用代数整数的基本性质、均值定理与整数整除。

## 1　范围和结论

取 $k\ge3$ 个正整数 $Z_i$，允许重复，任取正整数 $d$。令
$$
 f(z)=1+d/z,\quad P(z)=z(z+d),\quad
 \prod_i f(Z_i)=b/a,\quad \rho=(b/a)^{1/k},\qquad W=\max Z_i-\min Z_i .
$$
假设 $a,b$ 是正整数，$\rho$ 无理。不要求两侧最小公倍数相等。用主文记号
$$
 \begin{split}
 T_i&=\gcd(Z_i,d),\quad c_i=d/T_i,\quad C_i=\gcd_{j\ne i}c_j,\\
 N_{ij}&=c_i c_j/(C_i C_j),\quad E_i=b Z_i-a(Z_i+d),\quad
 N_*=\min_{i\ne j}N_{ij}.
 \end{split}
$$
任意取 $t_i\mid T_i$，设 $Q_i=t_i/\gcd(t_i,C_i)$。只须有一个整数 $Q\ge1$ 使各 $Q_i\le Q$，无需它们都整除 $Q$。交叉整除时可取 $Q=1$。$Z$ 是连续早段时，即使完全约分也可取 $Q=L_{k-1}$，见主文 (11)。

**定理。** 若存在任意另一列正整数 $X_i$，满足
$$
  Z_i/t_i\mid X_i,\qquad (Z_i+d)/t_i\mid X_i+d,\qquad
  \prod_i f(X_i)=b/a,\qquad \exists i,\ X_i\ne Z_i,
$$
则
$$
                           d\le C(k,b,Q) W .                           \tag{1}
$$
可以显式取
$$
 \begin{split}
 K&=kb+1,\qquad C_1=4kb^4 K,\qquad D_0=(6Qb^2)^k,\\
 N_0&=2 C_1 Q^2 D_0,\\
 C(k,b,Q)&=\max\{N_0,\ (2k+1)b^2 N_0(2N_0 k^2 b^2+1)^{k-1}\}.
 \end{split}
$$
$K$ 仅为本文估计常数。两列都不预设顺序，尤其不假设 $X$ 和 $Z$ 的相对高度。证明分两步。若任意两处以外留下的分母 $N_{ij}$ 都很大，则一个有界分母的正步数被迫靠近它不可能等于的数。若有一对分母较小，则 (9) 中的整数被迫靠近另一个非整数。两步给出同一个阈值。

## 2　分母都大时，只有一处能下降

令 $\epsilon=W/d$。若 $\epsilon\ge1$ 已得 (1)，故设 $\epsilon<1$。写 $v_i=f(Z_i)$，则
$$
 z_0=d/(\rho-1)\in[\min Z_i,\max Z_i],\qquad
 \frac{1}{\rho-1}=\frac{a(1+\rho+\cdots+\rho^{k-1})}{b-a}\le kb.
$$
由 $v_i,\rho\le b/a$ 知 $Z_i,z_0\ge d/b$，由 $Z_i\le z_0+W\le Kd$ 知
$$
       1+1/K\le v_i,\rho\le b/a,\qquad |v_i-\rho|\le b^2\epsilon.      \tag{2}
$$

此节先设 $N_*>N_0$。由主文 (12)，若两处偏差都非零，则
$$
       F_iF_j\ge N_*/Q^2>1,\qquad F_i=\frac{d|X_i-Z_i|}{P(Z_i)}.
$$
下降时 $F_i<1$。由总积相同而两列不同，必有升有降。故恰有一处 $j$ 满足 $X_j<Z_j$。设 $I=\{i:X_i>Z_i\},\ s=|I|\in[1,k-1]$。由主文 (12) 有
$$
        h=\frac{(Z_j-X_j)E_j}{P(Z_j)},\qquad
        Q_j h\in\mathbb Z,\qquad 0<h<b.                              \tag{3}
$$
上界来自 $(h+a)(Z_j+d)< b Z_j$。对每处 $i\in I$，由 $Z_j-X_j<Z_j$ 得
$$
      X_i-Z_i>\frac{P(Z_i)(Z_j+d)}{d^2}\frac{N_*}{Q^2}
                         \ge \frac{d N_*}{b Q^2}.                      \tag{4}
$$

把所有上升位置合成两个乘积
$$
 R=\prod_{i\in I}v_i,\quad R'=\prod_{i\in I} f(X_i),\qquad
 p=R/R'=f(X_j)/v_j>1.
$$
消去 $X_j$，即得
$$
  h=H(v_j,p),\quad H(v,p)=\frac{(b-av)(p-1)}{vp-1},\qquad
  h_s=H(\rho,\rho^s).                                                 \tag{5}
$$
这里 $1-X_j/Z_j=v_j(p-1)/(v_jp-1)$。由 (2) 及 $\log$ 在 $[1,\infty)$ 上导数至多为一，
$|\log R-s\log\rho|\le kb^2\epsilon$。因 $R,\rho^s\le b$ 得 $|R-\rho^s|\le kb^3\epsilon$。又由 (4)
$$
  1-1/R'\le\sum_{i\in I}\frac{d}{X_i+d}\le kb Q^2/N_*,
  \qquad |p-\rho^s|\le kb^3(\epsilon+Q^2/N_*).
$$
在 $1+1/K\le v\le b/a,\ p\ge1$ 上，$(p-1)/(vp-1)\le1$ 且 $p/(vp-1)\le K$。求偏导得
$$
 |H_v|\le b(1+K),\qquad
 |H_p|=\frac{(b-av)(v-1)}{(vp-1)^2}\le bK.
$$
于是
$$
                   |h-h_s|\le C_1(\epsilon+Q^2/N_*).                  \tag{6}
$$

## 3　同一条共轭根恒等式排除两个等号

$\rho$ 是无理代数数，最小多项式有另一根 $z$。它仍满足 $z^k=b/a$，所以 $|z|=\rho$ 且 $\Re z<\rho$。对实数 $\alpha,\beta$ 有
$$
       |\beta-\alpha z|^2=(\beta-\alpha\rho)^2+
                         2\alpha\beta(\rho-\Re z).                    \tag{7}
$$
不要求 $X^k-b/a$ 不可约。

**第一处。** 由 (5)
$$
 (h_s-h)(\rho^{s+1}-1)=P_s(\rho),\qquad
 P_s(X)=(b-(a+h)X)X^s-(b-h-aX).
$$
若 $P_s(\rho)=0$，由 $h\in\mathbb Q$ 得 $P_s(z)=0$。对两等式各取两端模长平方再相减，由 (7) 消去 $2(\rho-\Re z)>0$，得到
$$
                     b(a+h)\rho^{2s}=a(b-h),
$$
与 $0<h<b,\ a>0,\ \rho>1$ 矛盾。令 $m=Q_j$。数 $a m P_s(\rho)$ 是非零代数整数，因为 $mh$ 为整数，且对 $0\le t\le k$ 有 $(a\rho^t)^k=a^{k-t}b^t\in\mathbb Z$。每个共轭的绝对值都至多为 $6Qb^2$，只需对四项分别用 $|\rho^t|\le b/a$ 和 $m\le Q$。在至多 $k$ 次的数域 $\mathbb Q(\rho)$ 中取范数。非零代数整数的范数是非零整数，从而
$$
 |h_s-h|\ge \frac{(6Qb^2)^{1-k}}{Q b}\ge D_0^{-1},                    \tag{8}
$$
这里 $a m(\rho^{s+1}-1)\le Q b$。若同时 $d>N_0 W$ 且 $N_*>N_0$，(6) 的右端严格小于 $D_0^{-1}$。故到此已得
$$
                 d\le N_0W\quad\text{或}\quad N_*\le N_0.              \tag{9}
$$

**第二处。** 记
$$
 L=\frac{b-a\rho}{\rho-1}=a(\rho+\cdots+\rho^{k-1}) .
$$
本节改用 $L$ 表示上面的实数。$L^2$ 是代数整数，所有共轭模长至多 $k^2 b^2$。假如 $L^2=q\in\mathbb Q$，则 $(b-a z)^2=q(1-z)^2$。取模后用 (7) 与 $\rho$ 处的等式相减得 $q=ab$。然而
$$
     (b-a\rho)^2-ab(1-\rho)^2=(b-a)(b-a\rho^2)>0
$$
因为 $k\ge3$。故 $L^2$ 无理。这里不能直接放宽为 $k=2$，该情形恰有 $L^2=ab$。

## 4　一对分母较小时，平方给出间隔

只剩 $N=N_*\le N_0$，取实现它的一对 $i,j$。令 $m$ 为离 $NL^2$ 最近的整数。对非零代数整数 $NL^2-m$ 取范数，其余每个共轭的绝对值至多为 $2N_0 k^2 b^2+1$，因此
$$
        \operatorname{dist}(NL^2,\mathbb Z)\ge(2N_0 k^2 b^2+1)^{1-k}. \tag{10}
$$
另一方面 $p_l=E_l/d=(b-a)Z_l/d-a$ 满足 $|p_l-L|\le b\epsilon$。由 $0<L\le kb,\ \epsilon<1$，
$$
    |p_i p_j-L^2|\le (2k+1)b^2\epsilon.
$$
主文 (9) 给出 $N p_i p_j\in\mathbb Z$。故 (10) 的左端至多为 $N_0(2k+1)b^2 W/d$。代入 (9) 即得 (1)。证明没有取一族输入的极限，也不必固定哪些位置发生了变化。

## 5　如何代回 677

令 $Z$ 为真实连续早段。潜在碰撞的既约总积比 $b/a>1$ 满足 $kb\mid L_k$。取 $p\mid b$，则 $0<v_p(b/a)\le\lfloor\log_2 k\rfloor<k$，所以 $\rho$ 无理。又 $Q_i\mid L_{k-1}$。因此对每个 $k\ge3$，若真碰撞**另外**有一列不同的正整数读数，即使只要求完全约分后的整除，也必满足
$$
           d\le C(k,L_k,L_{k-1})(k-1),\qquad
           x+1\le d/(\rho-1)\le k L_k d .
$$
第一个界用常数对正整数 $b,Q$ 的单调性。原题的全部参数只在“存在不同读数”这个额外前提下由该论证得到固定 $k$ 的有限范围。即使有这个前提，范围有限也还要排除内部取值。没有该前提时，不得以任何一个界限制真碰撞。主文第 5 节进一步指出，允许缺项时，平衡与渐近满密度合起来也推不出这个前提。

与[既有文献记录](erdos677-literature.md)中的条件性固定长度上界相比，这里不调用外部高度定理，但附加了不同读数的存在性。两者的适用前提不能交换。

**核验分界。** [SyncSwap](../LeanSmallProblems/Erdos677/SyncSwap.lean) 的 `opposite` 核验有升有降，`term`、`step`、`escape` 核验交叉整除下的步数和逃离下界。[SyncDebt](../LeanSmallProblems/Erdos677/SyncDebt.lean) 核验带一般 $Q_i$ 的两条整除。[SyncCircle](../LeanSmallProblems/Erdos677/SyncCircle.lean) 的 `circle`、`transfer`、`distance` 和 [SyncLimit](../LeanSmallProblems/Erdos677/SyncLimit.lean) 的 `step`、`square` 核验同圆共轭根和两个等号的不可能性。$N p_i p_j$ 的整数性见 [SyncRemainder.pair](../LeanSmallProblems/Erdos677/SyncRemainder.lean)。有理函数误差、范数下界、常数合并、无理性的原题代入与定理 (1) 的全流程均为纸笔，未作完整 Lean 形式化。本文不需要假定新的素数分布、有效 abc 或丢番图逼近猜想。
