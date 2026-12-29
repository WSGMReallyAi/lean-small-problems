# Erdős 677 · 一次覆盖全部正整数倍，及其不能覆盖的输入

2026-12-29。接[二倍带](erdos677-double-band.md)和[有理方向](erdos677-alignment.md)。另见[按实际整数差恢复共同整数](erdos677-slope-meet.md)。这里沿用用户提出的任意倍数问题，区分两个量词。先问区间真的接近某个整数倍时能否一并排除，再问把检查方向放宽到全部有理数能否保证找出矛盾。

取正整数 $k$，整数 $0\le x,\ x+k\le y$。用 $M_x,P(x)$ 表示 $x+1,\ldots,x+k$ 的最小公倍数和乘积，同理定义 $M_y,P(y)$。记 $L_n=\operatorname{lcm}(1,\ldots,n)$，$G=\gcd(M_x,M_y)$。沿用全表大小条件
$$
 \mathcal S:\quad P(y)\le (k-1)!\,G
 \quad\Longleftrightarrow\quad k\binom{y+k}k\le G .
$$
相等时 $\mathcal S$ 成立。下文各个定理都不使用原题的占位声明。

## 1　全部整数倍的结论

对每个正整数 $a$，允许 $a$ 与两个起点及长度一起变化，有
$$
 \boxed{\quad ax\le y+k,\qquad y\le a(x+k)\quad\Longrightarrow\quad M_x\ne M_y.\quad}
$$
也就是 $-k\le y-ax\le ak$，两个端点都包含。这个条件是两个实闭区间 $a[x,x+k]$ 和 $[y,y+k]$ 相交，不要求某两项恰好成倍数。所有 $a\ge3$ 共用更强的半平面定理
$$
 \boxed{17x\le 6(y+k)\quad\Longrightarrow\quad M_x\ne M_y.}\tag{1}
$$
$a=1$ 只可能 $y=x+k$，用 [erdos_677_boundary](../LeanSmallProblems/Erdos677.lean)。$a=2$ 用上一篇 §§1–4。$a\ge3$ 时 $3x\le y+k$，直接用 (1)，不需要另一端的不等式。既有预印本已给出一些高度和有理方向的分离结果，见[文献笔记](erdos677-literature.md)。本页不主张排除范围的优先权。

### 共同的乘积限制

设 $T=y+k$。对 $1\le i\le k$，两侧交叉相减给出
$$
 (x+k)(y+i)-T(x+i)=(y-x)(k-i)\ge0.
$$
相乘并除以 $k!$，再用 $\mathcal S$ 和区间最小公倍数的整除式，
$$
 T^k\binom{x+k}k\le (x+k)^k\binom{y+k}k,\qquad
 k\binom{y+k}k\le G\le M_x\le L_k\binom{x+k}k.
$$
约掉同一二项式，得到
$$
 kT^k\le L_k(x+k)^k\le\bigl(c(x+k)\bigr)^k,\qquad c=\frac{99}{35}.\tag{2}
$$
首个不等式没有解析前提。第二个用 [Rosser–Schoenfeld 定理 12 及出处](erdos677-jet-obstruction.md) §5 的 $L_k^2\le 8^k$ 以及 $99^2>8\cdot35^2$。选 $c$ 满足 $\sqrt8<c<17/6$ 就有余地，具体常数不重要。

### 半平面的终止

反设 (1) 的前提成立且两段相等。$k=1$ 直接排除。由 (2) 得 $T\le c(x+k)$，又有 $x\le6T/17$，故 $T\le1683k$。

* 若 $k\ge18$ 且 $y\ge k^2$，由 $cx\le T$ 及 $T\ge k^2$ 得
  $$
    k\le \left(\frac{c(x+k)}T\right)^k\le
    \left(1+\frac{17}{6k}\right)^k\le e^{17/6}<18.
  $$
  最后一步用 $e^3<(11/4)^3$、$e^{1/6}\ge7/6$。因此 $y<k^2$ 且 $y<1683k$。
* 若 $2\le k\le17$ 且 $x>100$，则 $k\le(1+k/100)^k$。在 $2\le k\le8$、$9\le k\le14$、$15\le k\le17$ 上，右边依次至多为 $1.08^8<2$、$1.14^{14}<9$、$1.17^{17}<15$。故 $x\le100$，由已有 [erdos_677_k_le_30_n_le_100](../LeanSmallProblems/Erdos677.lean) 排除。没有新增长度或起点枚举。

大长度的两条上界正好接上[素数幂覆盖](erdos677-low-gap.md) §1。对 $y<2^{64}$，用 [Visser §2](https://arxiv.org/abs/1812.02762) 汇总的有限素数间距记录和旧稿给出的六处素数幂补点。对 $y\ge2^{64}$，由 [Dusart 命题 6.8](https://arxiv.org/abs/1002.0442)，$y/(25\log^2 y)<y/1683<k$，故晚段含素数。两种情形都在晚段给出超过早段末项的素数幂，矛盾。不使用无限范围的 Andrica 猜想。

### 还剩什么

相等若成立则 $x>0$，而且
$$
 \left[\frac{y}{x+k},\frac{y+k}{x}\right]\subset(1,2)
 \qquad\text{或}\qquad
 \left[\frac{y}{x+k},\frac{y+k}{x}\right]\subset(2,17/6).
$$
因此继续尝试四倍、五倍等不会触及剩余输入。若把倍数任意放宽到正实数，取 $a=y/x$ 就始终满足相交条件，所得主张等价于原题，并没有从整数倍定理推出。

## 2　所有有理方向的统一跨度估计仍可同时通过

对任意正整数 $u,v$，令 $H$ 为任意整数上界，使
$$
 |u(x+i)-v(y+j)|\le H\qquad(1\le i,j\le k).
$$
只需看两个对角端点。若 $u,v$ 互素且精确命中 $a$ 个格，按[二倍带](erdos677-double-band.md) §1 记共同参数为 $z_0+1,\ldots,z_0+a$。$H\ge a$ 时有
$$
 G\mid L_H\binom{z_0+a}a,\qquad
 \mathcal S\ \Longrightarrow\
 (y+1)^{k-a}u^a a!\le(k-1)!L_H .\tag{3}
$$

**同时通过的例子。** 任取 $b\ge k\ge2$，设
$$
 t=64b,\qquad x=2kt^2,\qquad y=k(3t^2+t).
$$
先固定 $D=L_{16bk}$，之后才允许任取 $u,v,H$。则
$$
 x+k\le y,\qquad L_k\mid D,\qquad P(y)\le D,\qquad D\mid L_H .\tag{4}
$$
因而即便全部方向共用同一个上界代入量 $D$，也能满足 (3) 第一式及 $P(y)\le(k-1)!D$。每个方向的第二式也同时成立，甚至保留全部未对齐项的原乘积也成立。实际上它的左侧不超过 $P(y)$，因为对齐乘积含有 $u^a a!\binom{z_0+a}a$。这里没有要求 $D\mid M_x,M_y$。

证明 $tk\le4H$。当 $u+v\ge t$，两个端点的不等式相加给出 $2H\ge(u+v)(k-1)$。当 $u+v<t$，
$$
 vy-ux=tk\bigl((3v-2u)t+v\bigr),
$$
括号是非零整数，因为 $0<v<t$。同取 $i=j=1$，修正量绝对值小于 $t$，亦足够。故 $16bk\le H$。再用 $y+k\le2^{15}b^3\le 2^{16b}$ 和 $2^n\le L_n$（$n\ge7$，Mathlib 的 Chebyshev.two_pow_le_lcmUpto），即得 (4)。

**同一输入的真实公因数。** 记 $g_{ij}=\gcd(x+i,y+j)$，代入 $(3x-2y)^2=2kx$，有
$$
 g_{ij}\mid (3i-2j)^2+2ki,\qquad 0<(3i-2j)^2+2ki\le11k^2 .
$$
由逐格最小公倍数恒等式，$G\mid L_{11k^2}$。若 $b\ge 2^{11k}$，则
$$
 (k-1)!G\le k^k4^{11k^2}<(kt^2)^k<P(y).
$$
这在每个 $k\ge2$ 都给出任意高的真实输入。所有统一跨度上界都允许的数值，被同一条二次关系直接排除。具体二次式来自这族起点的参数化，尚无同样大小的式子适用于所有起点。原有[几何覆盖反例](erdos677-alignment.md) §4 只针对方向和高度的可选性。本例还保留精确命中校正以及各方向共享的整除上界。

## 3　核验

* [IntegerSpan](../LeanSmallProblems/Erdos677/IntegerSpan.lean) 的 ratio 无解析前提，cap、short、high 和 band 依次核验数值推导和组合。外部最小公倍数估计、素数幂覆盖和前篇二倍带的分段高度估计分别保留为显式前提。没有把它们写成公理。对 $a\ge3$ 单独用 high 即可。
* [SpanBarrier](../LeanSmallProblems/Erdos677/SpanBarrier.lean) 的 spread、joint、allSizes 核验所有方向同时满足的结论。[SpanConic](../LeanSmallProblems/Erdos677/SpanConic.lean) 的 cell、actual、separate 核验同一输入的二次约束和真实大小失败。§2 不依赖外部素数间距记录。

进一步保留每个方向实际出现的整数差，可以[精确恢复 $G$](erdos677-slope-meet.md)。这一步改变了保留的信息。
