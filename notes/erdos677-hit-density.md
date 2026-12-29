# Erdős #677 · 同一起点的所有长度与晚段缺额

2026-12-29。接[共同支撑直线](erdos677-support.md)、[镜像缺额](erdos677-mirror-tests.md)和[首次覆盖](erdos677-return.md)。用户提出将多种约束合到同一真实位置，先检验能否同时处理所有长度。关于两端大素数幂如何限制同一晚段的讨论启发了第 2 节的任意位置版本。

## 1　结论及量词

设 $x,y,k$ 为非负整数，$k\ge 2,\ x+k\le y$。记

$$
 I_z=(z,z+k]\cap\mathbb N,\qquad
 P_z=\prod_{i=1}^k(z+i),\qquad M_z=\operatorname{lcm} I_z,\qquad
 U=\frac{M_y}{\gcd(M_x,M_y)},\quad V=\frac{M_x}{\gcd(M_x,M_y)} .
$$

$U$ 是让 $M_y\mid U M_x$ 成立的最小正整数。若 $M_y\mid M_x$ 则 $U=1$，相等还要求 $V=1$。缺额与两个整数的差值不同。

**主要结果。** 第 7 节证明了一个有匹配上下界的极值结论。固定同一个起点，允许它分别担任早、晚起点，在每种顺序下对所有长度及对侧起点取 $\log U/k$ 的下确界。这两个量都依自然密度收敛到 $1$。例外起点尚未全部排除。下面的定理 A 还在短长度给出按高度计的缺额下界。

**定理 A（纸笔，使用已发表或公开的分析数论定理）。** 给定任意函数 $g(X)\to+\infty$。当整数 $X\to\infty$ 时，

$$
 \#\left\{z\in[X,2X)\cap\mathbb N\;\bigg|\;
 \begin{array}{l}
 \exists\,x,y,k,\quad z\in\{x,y\},\quad k\ge2,\quad x+k\le y,\\
 U\le\sqrt X/g(X)
 \end{array}\right\}=o(X). \tag{1}
$$

同一个例外集同时涵盖两种先后次序、全部长度和任意远的对侧起点。函数 $g$ 在取例外集前给定，不要求单调。没有断言可以去掉 $g$，也没有断言对每个 $z$ 都成立。

**推论。** 具有自然密度一的起点 $z$ 满足，对所有与它不交的等长区间，晚段的最小公倍数都不整除早段的最小公倍数（$k\ge2$）。因而这些起点对所有 $k\ge1$ 满足 [#677](https://www.erdosproblems.com/677)。取 $g(X)=\sqrt X$ 即得分带结果。对 $[1,N]$ 按倍数为二的区间求和，给定 $\varepsilon>0$ 后各个足够高的带至多损失 $\varepsilon X$ 个起点，剩下的初段为固定有限集。长度一的相等由严格次序排除，一般缺额界不能带上长度一，例如 $y+1=2(x+1)$ 时 $U=2$。

**另一方向（定理 B）。** 固定 $\beta>0,\ \gamma\ge0,\ \beta+\gamma<1$，固定 $C>0$。任给 $h(X)\to\infty$。除去 $o(X)$ 个 $x\in[X,2X)$，同时对
$$
 h(X)\le k\le X^\beta,\quad x+k\le y\le C X^{1+\gamma}
$$
有 $M_x\nmid M_y$。这给[所有标号的首次覆盖](erdos677-return.md)统一下界，允许 $k$ 随 $x$ 变化。不能去掉对 $y$ 的限制，因为把起点按 $M_x$ 平移可得任意高的覆盖。

**验证划分。** 下面用 Lean 证明有限的共线、覆盖、缺额代价、长短区间转移、固定乘积比的计数和舍入引理。素数分布、乘法函数短区间定理、取参数与最后的渐近求和为纸笔证明。定理 A 至 D 均未整条形式化。本文不依赖有效 Mordell 高度、Siegel 整点定理、固定小长度的计算或未完成的原题声明。

## 2　把共同整除转成位置约束

### 2.1　共同斜率

设源段为 $I_s$，目的段为 $I_t$，方向可以颠倒。若 $A\in I_s$，素数幂 $q\mid A$ 且 $q\mid M_t$，就存在 $m\in I_t$ 使 $q\mid m$。对 $B,r,n$ 同理。于是
$$
 qr\mid Bm-An,\qquad |Bm-An|\le(k-1)(s+k+t+k).
$$
第一式逐项成立，无须 $q,r$ 互素。第二式来自 $Bm-An=(B-A)m+A(m-n)$。因此设定
$$
 (k-1)(s+k+t+k)<Q^2, \tag{2}
$$
所有含某个同时命中目的段的素数幂 $q\ge Q$ 的位置，在任取命中项后都共用同一比值 $m/A$。称这些源位置为保留位置。这里只要求这个幂在两侧各落到一个位置。不能将整段最小公倍数所含的任意合数直接当作这种幂。

如果源段在前，取三个保留位置 $A<B,\ C>A$，像分别为 $m,n,l$。令 $d=B-A$，因为 $m/A>1$，
$$
 n-m=(m/A)d\ge d+1,\qquad
 l-m=(m/A)(C-A)\le k-1,\qquad
 \boxed{(d+1)(C-A)\le d(k-1).} \tag{3}
$$
这里使用了 $n-m$ 为整数。只需 $A,B$ 和 $A,C$ 两对的素数幂乘积分别超过面积界。即使 $B=C$ 也可用，取 $A,C$ 为首尾就是端点排除。

若源段在后，跨度收缩与上式的论证不兼容。此时 $0<l<C$，且
$$
 C(n-m)=(B-A)l .
$$
故 $\gcd(C,B-A)>1$。特别地，如果有一对距离不超过 $D$，就不能再有与 $L_D=\operatorname{lcm}(1,\ldots,D)$ 互素的保留位置。允许 $C$ 与其中一个位置相同。

见 [HitSlope.align、span、three](../LeanSmallProblems/Erdos677/HitSlope.lean) 及 [HitDefect.joint、reverse、wings](../LeanSmallProblems/Erdos677/HitDefect.lean)。这把两种方向的差别定位到同一条有理直线的斜率与分母。

### 2.2　少数失配也要付出代价

下文将“标记”限定为有**素数** $p\ge Q$ 整除该项。“保留”仍允许素数幂。设 $N$ 为早段中有标记且没有保留的项数。由[逐项缺额乘积](../LeanSmallProblems/Erdos677/MirrorTotal.lean)与周期系数，
$$
 Q^N\le \prod_{i=1}^k\frac{x+i}{\gcd(x+i,M_y)}=V\le L_k U\le 4^k U. \tag{4}
$$
第一步是因为这样的 $p$ 完全不整除对面。仅缺失一个高幂的最后一层，代价可能只有 $p$，不能换成整个幂。中间等式利用同段重复出现的每层素数幂都不超过 $k$，故另一段已有该层。倒数第二步用 $P_y>P_x$ 及 $V aP_y=U bP_x$，其中正整数 $a,b\mid L_k$，见 [JetDefect.scaled_ratio](../LeanSmallProblems/Erdos677/JetDefect.lean)。最后一步见 [QuotientCube.upto](../LeanSmallProblems/Erdos677/QuotientCube.lean)。

若 $U<Q$ 则晚段中的每一个标记都保留，否则整个缺少的素数都会整除 $U$。特别地，若 $p$ 本身是晚段某一项且为素数，则 $p>x+k$，必有 $p\mid U$，从而 $U\ge p$。见 [HitDefect.price、exchange](../LeanSmallProblems/Erdos677/HitDefect.lean) 和 [HitTransfer.retained、prime_price](../LeanSmallProblems/Erdos677/HitTransfer.lean)。

### 2.3　两个短段之间的冲突

取 $D,w\ge1$，使 $2(D+1)w\le k$。若早段最前 $w$ 项中有多于 $\lfloor w/D\rfloor+1$ 个保留位置，则按 $\lfloor(A-x)/D\rfloor$ 分组，有两个相距至多 $D$。末 $w$ 项中若另有保留位置 $C$，则 $C-A\ge k-2w+1$，违反 (3)。所以首尾两个长度 $w$ 的段中至少一个满足
$$
 \#\{\text{标记}\}\ \le\ \lfloor w/D\rfloor+1+N. \tag{5}
$$
这允许任意位置失配。见 [HitCount.pair](../LeanSmallProblems/Erdos677/HitCount.lean) 和 [HitTransfer.surviving、one_wing](../LeanSmallProblems/Erdos677/HitTransfer.lean)。

## 3　为什么不必对长度求并集上界

取任意标记集合 $P$，令 $c(z,H)=\#(P\cap(z,z+H])$。固定 $H,M\ge1$，称 $M c(z,H)<H$ 的起点为坏窗起点。若某段 $(a,a+w]$ 满足 $w\ge2H$ 及 $4M c(a,w)<w$，则 $[a,a+w-H)$ 至少有 $w/4$ 个坏窗起点。理由是
$$
 \sum_{a\le z<a+w-H}c(z,H)\le H c(a,w).
$$
每个标记至多被读 $H$ 次，故好窗至多有 $M c(a,w)<w/4$ 个。

设 $F$ 为一批起点，每个 $x\in F$ 可以独立选择 $k$ 和上述稀疏段，满足 $[a,a+w]\subset[x,x+k]$ 及 $k\le Rw$。所有 $[x,x+k)$ 都落在同一统计域 $J$。令 $E$ 为 $J$ 中的坏窗起点。则
$$
 \boxed{\#F\le 4R\,\#E.} \tag{6}
$$
取最左的 $x$，选它的一个见证区间 $[x,x+k)$，删去其中属于 $F$ 的起点，再对剩下的重复。每次删去至多 $k$ 个起点，至少占用 $k/(4R)$ 个 $E$ 的点。所用区间两两不交，有限归纳即得 (6)。因此各个例外长度的高度、间距和失配位置均可不同。见 [HitCount.packing](../LeanSmallProblems/Erdos677/HitCount.lean) 及 [HitTransfer.incidence、scarce、transfer、uniform](../LeanSmallProblems/Erdos677/HitTransfer.lean)。

完整正向覆盖还有更直接的版本。若 $k\ge4(D+1)H$ 且 (2) 成立，第一个 $H$ 窗已含近对时，末端连续一批窗不能再含近对。用同样的不交区间论证，起点数至多为 $4(D+1)$ 乘以 $J$ 中含大素数幂的位置数不超过 $\lfloor H/D\rfloor+1$ 的短窗数。见 [HitSlope.many](../LeanSmallProblems/Erdos677/HitSlope.lean) 和 [HitCount.simultaneous](../LeanSmallProblems/Erdos677/HitCount.lean)。

## 4　固定连续积之比的计数，无高度上限输入

这是处理小长度的另一个行列式。同样比较两条有理斜率，在这里严格单调性用来保证编码不同。

设 $aP_y=bP_x$，其中 $0<a<b$。令 $\lambda=(b/a)^{1/k},\ t=\lceil\lambda\rceil,\ c_z=2z+k+1,\ K=k-1$。同一比值在任意带 $X_0\le x\le 2X_0,\ X_0\ge k$ 中至多有
$$
 1+2tK^2 \tag{7}
$$
对解，未限制 $y$ 的上界。取带内左起点最小的解 $(x_0,y_0)$，用整数
$$
 j(x,y)=c_y c_{x_0}-c_{y_0}c_x
$$
编码。对给定的 $x$，$P_y$ 严格递增，故 $y$ 唯一。由 [RatioGap.strict、strong_gap、center_power](../LeanSmallProblems/Erdos677/RatioGap.lean)，$c_y/c_x$ 随 $x$ 严格增加，所以 $j$ 从零开始严格增加，并在 $x>x_0$ 时满足
$$
 2j(c_{x_0}^2-K^2)< c_{y_0}c_x K^2,\qquad c_{y_0}\le t c_{x_0}.
$$
再用 $2(c_{x_0}^2-K^2)\ge c_{x_0}^2,\ c_x\le 2c_{x_0}$ 即得 (7)。本轮 [HitRatio.band](../LeanSmallProblems/Erdos677/HitRatio.lean) 对任意有限解集形式化了这个界，故也控制全体解。

若改为限制 $X\le y<2X$，对于 $x\ge k$，每个因子 $(y+i)/(x+i)$ 均在 $[y/(2x),2y/x]$ 内，故
$$
 X/(2\lambda)\le x\le 4X/\lambda .
$$
这些整数可用至多四个以整数为左端、左端至少为 $k$ 的二倍高度带覆盖（从最小的允许整数开始）。$x<k$ 时至多另有 $k$ 对。因此限制任一侧在 $[X,2X)$ 时，每个比值的解对数都是 $O(k^2\sqrt{b/a})$，常数绝对。

若 $U\le T$，由 [JetDefect.ratio_of_lt](../LeanSmallProblems/Erdos677/JetDefect.lean) 可取 $b\mid L_kU$，于是 $1\le a<b\le4^kT$。不需要约成最简分数。用 $\sum_{1\le a<b}\sqrt{b/a}\le2b$，每个 $k$ 产生的起点总数为
$$
 O(k^2\,16^k T^2). \tag{8}
$$
这一步同时控制两侧。没有使用“对固定长度只有有限个解”来交换量词。

## 5　唯一使用短窗统计的地方

以下 $\log$ 为自然对数。取固定 $1/2<\theta<1$，$Q=\lceil X^\theta\rceil$。设 $H\to\infty,\ H\le X$，允许任意慢。对固定整数 $B\ge1$，对除 $o(X)$ 个以外的 $z\in[X,4X)$，$(z,z+H]$ 内既有素数 $p\ge Q$ 整除又与 $B$ 互素的整数所占比例为
$$
 \frac{\varphi(B)}{B}\log(1/\theta)+o(1). \tag{9}
$$
证明中需要的是任意固定正容差。先在 $[Z,2Z]$ 上，$Z=X$ 或 $2X$。充分大时 $Q^2>4X$ 且 $Q>B$，被计数的整数有唯一这样的素因子。按 $n=pm$ 计数，主项与误差是
$$
 \frac{\varphi(B)}{B}Z\sum_{Q\le p\le2Z}\frac1p+O_B(\pi(2Z)+1).
$$
互素数目按固定模数分段计数即可。由素数倒数和的 Mertens 定理与 $\pi(Z)=o(Z)$，除以 $Z$ 后得到 (9) 的常数。端点误差不影响极限。

再用 [Matomäki–Radziwiłł，Multiplicative functions in short intervals，定理 1](https://arxiv.org/abs/1501.04585v4)。对乘性函数 $f:\mathbb N\to[-1,1]$，$2\le H\le Z$，长短平均相差超过 $\delta+C'\log\log H/\log H$ 的整数起点数至多
$$
 CZ\left(\frac{(\log H)^{1/3}}{\delta^2 H^{\delta/25}}+
             \frac1{\delta^2(\log Z)^{1/50}}\right).
$$
已核对原文允许 $f,H,\delta$ 一致变化。用它处理
$$
 f_X(n)=\mathbf1_{(n,B)=1}\,\mathbf1_{\text{所有素因子均小于 }Q}.
$$
它是乘性函数。将其平均从互素数的比例中减去，才得到所要的标记比例。标记函数本身一般不乘性。原文短和包含左端，改为开左端带来至多 $1/H$。先取小的固定容差即足以得到下文的严格不等式，取缓慢趋零的容差也给出 (9)。

**定理 B 的证明。** 取 $(1+\beta+\gamma)/2<\theta<1$，取固定 $D$ 使 $1/D<\log(1/\theta)$。可将 $h$ 截至 $X^\beta$。令 $H=\lfloor h/(4(D+1))\rfloor$。则 (2) 一致成立。早段都落在 $J=[X,4X)$。用 $B=1$ 的 (9)，短窗中不超过 $\lfloor H/D\rfloor+1$ 个标记的起点为 $o(X)$，算上素数幂只会使例外更少。第 3 节末的完整正向覆盖界同时处理所有 $k,y$。

## 6　定理 A 的证明

把 $g(X)$ 截至 $\sqrt X$ 只会增大要估计的集合。设
$$
 T=\sqrt X/g(X),\quad K_0=\left\lfloor\frac{\log g(X)}{\log 16}\right\rfloor,\quad
 D=256,\quad M=16,\quad R=4(D+1),\quad H=\lfloor K_0/R\rfloor .
$$
以下只须处理充分大的 $X$，故 $H\to\infty$ 且 $H\le X$。固定 $\theta=9/10$。标记密度常数 $\log(10/9)>1/16$。

**短长度 $2\le k\le K_0$。** 由 (8)，全部长度的开销合计
$$
 O(K_0^2\,16^{K_0} T^2)=O(X K_0^2/g(X))=o(X).
$$
此处用几何级数求和。后续不再对 $k$ 求和。

**长距离的控制。** 设 $k>K_0$ 且 $U\le T$。[ReturnFirst.scaled](../LeanSmallProblems/Erdos677/ReturnFirst.lean) 给出
$$
 y<4\lceil T^{1/k}\rceil(x+k).
$$
否则 $M_y>T M_x$，与 $M_y/M_x=U/V\le T$ 矛盾。因此两起点只要有一个在 $[X,2X)$，就有 $y\le O(X^{1/(2k)})(2X+k)$。

**长长度 $k\ge X^{2/3}$。** 此时 $y=O(X+k)$，$y\ge X$，从而 $y^{3/5}<k$，因为 $X\le k^{3/2}$。由 [Guth–Maynard，New large value estimates for Dirichlet polynomials，推论 1.3](https://arxiv.org/abs/2405.20552)，$(y,y+y^{3/5}]$ 至少有一个素数。原文对区间长度的范围是从 $y^{17/30+\epsilon}$ 至 $y^{0.99}$，取 $0<\epsilon<1/30$ 即可。这一步也可用更早的 Huxley 短区间素数定理。由 §2.2，$U>y\ge X$，矛盾。

**中间长度 $K_0<k<X^{2/3}$。** 有 $y\le X^{1+o(1)}$，故 (2) 一致成立，因 $1+2/3<2\theta$。两种顺序分别处理。

* 当 $X\le y<2X$，晚段开头 $H$ 项中，除去 $o(X)$ 个起点，由 (9) 同时有超过 $\lfloor H/D\rfloor+1$ 个标记和至少一个与 $L_D$ 互素的标记。这里分别取 $B=1,L_D$，后者虽然大，却是固定常数。由于 $U\le T<Q$，这些标记全部保留。分组得到距离 $d\in[1,D]$ 的一对，又有一项与 $d$ 互素，违反 §2.1 的反向约束。一个前缀就对所有 $x,k$ 起作用。见 [HitTransfer.later](../LeanSmallProblems/Erdos677/HitTransfer.lean)。
* 当 $X\le x<2X$，允许早段有未保留的标记。令 $w=\lfloor k/(2(D+1))\rfloor$，则 $2H\le w$ 且 $k\le Rw$。由 (4)，
$$
 \frac{N}{w}\le \frac{k\log4+\tfrac12\log X}{w\log Q}
      \le\frac{R\log4}{\theta\log X}+\frac1{2\theta w}=o(1).
$$
  由于 $4M/D=1/4$，(5) 右边乘 $4M$ 严格小于 $w$。用 §3 的 (6)，$J=[X,4X)$ 和 $B=1$ 的 (9)，全部早段例外数为 $o(X)$。这里使用了按单侧缺额计价后仍能容许少量丢失，而非假设 $M_x\mid M_y$。

三段合并即证 (1)。对任何固定 $0<\epsilon\le1/2$，若用 $T=X^{1/2-\epsilon}$，则 $H\asymp_\epsilon\log X$。按 (9) 选足够小的固定容差即可得某个 $c>0$ 的 $O_\epsilon(X/(\log X)^c)$ 例外界，未优化指数。

## 7　每项对数缺额的精确典型下确界

下面的常数上下吻合。先给出还允许更大失配的中等长度结论，这是从密度为一的不相等推到最小值的关键一步。

### 7.1　长度在增长而且不超过固定次幂

**定理 C（纸笔）。** 固定 $0<\beta<1$。存在 $c_\beta>0$，使得对任意 $h(X)\to\infty$，除去 $o(X)$ 个 $z\in[X,2X)$，同时对 $z\in\{x,y\}$、$x+k\le y$ 和 $h(X)\le k\le X^\beta$ 有
$$
 \boxed{U>X^{c_\beta k}.} \tag{10}
$$
另一端没有高度限制。常数不取决于 $h$。

选 $(1+\beta)/2<\theta<1$，令 $Q=\lceil X^\theta\rceil$。依次固定整数 $M,D,M'$，要求
$$
 1/M<\log(1/\theta),\qquad D>16M,\qquad
 1/M'<\frac{\varphi(L_D)}{L_D}\log(1/\theta).
$$
令 $R=4(D+1)$，再取足够小的常数 $c>0$ 使
$$
 1+\beta+c<2\theta,\qquad 4M R c/\theta<1/4,\qquad 4M' c/\theta<1/2.
$$
所有常数均在选取 $X$ 前确定。可令 $h\le X^\beta$，取 $H=\lfloor h/R\rfloor$。设 $U\le X^{ck}$，则 §6 的高度论证取 $W=\lceil X^c\rceil$ 得 $y<4W(x+k)$，故 (2) 仍成立。令 $N_x,N_y$ 为早晚段各自有标记而没保留的位置数。由 (4) 及其逐项部分，
$$
 N_x/k\le \frac{\log4}{\theta\log X}+\frac c\theta,\qquad
 N_y/k\le c/\theta.
$$

早段作为指定起点时，取与 §6 相同的 $w$。有
$$
 \frac{4M}{w}\big(\lfloor w/D\rfloor+1+N_x\big)
 \le 4M/D+4MRc/\theta+o(1)<1.
$$
因此 (5)、(6)、(9) 给出例外数 $o(X)$。

晚段作为指定起点时，考虑两种标记。第一种是含某个素数 $p\ge Q$，第二种还要求该整数与 $L_D$ 互素。由[反向分母约束及失配计数](../LeanSmallProblems/Erdos677/HitMinimum.lean)，下面至少一件事发生。

1. 第一种标记至多 $\lfloor k/D\rfloor+1+N_y$ 个。
2. 第二种标记至多 $N_y$ 个。

确实，若第一条不成立，在保留位置中必有一对相距不超过 $D$。由 §2.1，第二种标记全都没有保留。两个上界分别严格低于 $k/(4M)$ 和 $k/(4M')$。对晚段本身取 $a=y,w=k$，分别用 (6) 与 (9)，只用两个固定的标记集合，例外数仍为 $o(X)$。这一步容许晚段丢失一部分最高层，§6 的 $U<Q$ 在这里不能假定。

### 7.2　下确界

对 $z\ge2$，分别固定早、晚起点，使用自然对数，定义
$$
 d_{\rm early}(z)=\inf_{\substack{k\ge2\\ y\ge z+k}}
 \frac{\log U(z,y,k)}{k},\qquad
 d_{\rm late}(z)=\min_{\substack{k\ge2\\0\le x\le z-k}}
 \frac{\log U(x,z,k)}{k}.
$$
第一个集合没有先验长度上界，不要求下确界被取到。

**定理 D（纸笔，使用素数定理及 §5、§6 的两个外部结果）。** 这两个函数同时依自然密度收敛到 $1$。即对任意 $\varepsilon>0$，使
$$
 \max\{|d_{\rm early}(z)-1|,\ |d_{\rm late}(z)-1|\}>\varepsilon
$$
的 $z\le X$ 只有 $o(X)$ 个。常数 $1$ 不能增大。

**下界。** 先做 $z\in[X,2X)$。取 $h=\lfloor\sqrt{\log X}\rfloor$。$k<h$ 时由定理 A 取 $g=X^{1/4}$，有 $\log U/k\ge(\log X)/(4h)$。$h\le k\le X^{2/3}$ 时由定理 C 有 $\log U/k>c_{2/3}\log X$。除去两批合计 $o(X)$ 的例外，这两段的下界均趋于无穷。

最后令 $k\ge X^{2/3}$。若 $U>3^k$ 则已经够用。否则由 [HitMinimum.height](../LeanSmallProblems/Erdos677/HitMinimum.lean) 有 $y<12(x+k)$。因此
$$
 X\le y,\quad k\le y,\quad y=O(X+k),\quad y^{3/5}=o(k)
$$
一致成立。将 $(y,y+k]$ 从左到右分成长度 $b=\lceil y^{3/5}\rceil$ 的整段，舍去不足 $b$ 的末段。所有整段的起点 $s\in[y,2y]$。由 §6 的 Guth–Maynard 推论，对固定 $0<\epsilon<1/30$，充分大时同时有 $s^{17/30+\epsilon}\le b\le s^{0.99}$，每段素数个数为 $(1+o(1))b/\log y$，相对误差对 $s$ 一致。每个素数的对数至少 $\log y$，故
$$
 \log U\ \ge\sum_{y<p\le y+k}\log p\ \ge(1-o(1))\,k .
$$
第一步用 [HitMinimum.primes](../LeanSmallProblems/Erdos677/HitMinimum.lean)，这些不同素数的乘积整除同一个晚段缺额。由于使用一致相对误差，整段的数目无须有界。这一范围没有再损失起点。

**上界。** 任意长度下 $L_k\mid\gcd(M_x,M_y)$，$M_y\mid L_{y+k}$，故
$$
 U L_k\le L_{y+k},\qquad U(0,k,k)L_k=L_{2k}.
$$
第二式因为 $(k,2k]$ 已覆盖 $L_k$，与前面 $k$ 个数合并不再增加最小公倍数。见 [HitMinimum.upper、sharp](../LeanSmallProblems/Erdos677/HitMinimum.lean)。固定晚起点时取 $x=0,k=z$，素数定理 $\log L_j=j+o(j)$ 给出上界 $1+o(1)$。若只采用严格正的起点，可改用 $x=1,k=z-1$，一般上界仍够用。固定早起点时取 $x=z,\ k=z^2,\ y=z+k$，有
$$
 \frac{\log U}{k}\le \frac{\log L_{z+2k}-\log L_k}{k}=1+o(1).
$$
事实上固定 $z$ 后令 $k\to\infty$ 可得 $d_{\rm early}(z)\le1$。上下界结合，再按 §1 求和，即得自然密度版本。

这个极值说明了为什么仅讨论典型素数构型有局限。典型起点的最小每项对数缺额由长区间决定，中短区间通常有大得多的下界。但原题只需一次 $U=V=1$ 就会失败，那会让相应的两个下确界同时为零。依密度收敛仍容许这样的孤立点。


## 8　回到支撑直线与分行分布

对 $k\ge1$，$G=M_x$。每行 $i=1,\ldots,k$ 给一个有限支撑的非负分布 $w_i(d)$，质量为一。它们无须由同一个晚段相位产生。取覆盖参数 $0\le\alpha\le1$，只要求

* 每一行在 $d\nmid G$ 上的质量至多为 $1-\alpha$。
* 对每个 $p\mid G$，若 $q=p^{v_p(G)}>k$，则 $\sum_i\sum_{q\mid d}w_i(d)\ge\alpha$。

定义 $L_j'=\sum_{i,d}w_i(d)(d-i)^j$，$E(u)=\sum_{i,d}w_i(d)(d-i-u)^2$。对任意 $u\ge0$，置 $r=\lfloor u+1/2\rfloor$。有

$$
 kE(u)=kL_2'-(L_1')^2+(ku-L_1')^2,\qquad
 kE(u)<\alpha(k-\alpha)\Longrightarrow M_r=G. \tag{11}
$$

**证明。** 令 $b$ 为所有 $d\ne r+i$ 的总质量，$\delta=|u-r|\le1/2$，则
$$
 E(u)\ge k\delta^2+(1-2\delta)b.
$$
若 $b\ge\alpha$，右端乘 $k$ 后至少为 $\alpha(k-\alpha)+(k\delta-\alpha)^2$。故 $b<\alpha$。每一行的 $r+i$ 必整除 $G$，否则该行对齐与失配的总质量小于一。每个所要求的最高幂也必在某个 $r+i$ 上出现，否则它的全部命中都来自失配处。$q\le k$ 时由连续性自动出现。这就恢复了两个方向的整除。

所以对于定理 A 覆盖的起点，**同时**对全部长度、全部上述分布和 $u\ge x+k$，(11) 左侧不小于 $\alpha(k-\alpha)$。只用两矩，且最优 $u=\max(x+k,L_1'/k)$。对全部起点都能证明这个下界，当 $\alpha=1$ 时等价于原题，反向用真实连续段的点质量，$k=1$ 直接处理。见 [RowRounding.recover、criterion、moments、separation](../LeanSmallProblems/Erdos677/RowRounding.lean)。这是有误差容许量的恢复定理。若无独立的下界证明，等价本身不能排除碰撞。

**门槛的边界。** 取 $k=2,x=19$，则
$$
 M_{19}=\operatorname{lcm}(20,21)=420=\operatorname{lcm}(28,30).
$$
第一行全部在 28，第二行给 29 权重 $1-\alpha$、给 30 权重 $\alpha$。取 $u=27+\alpha/2$。两行满足要求，且 $2E(u)=\alpha(2-\alpha)$。任何真实晚段都不可能同值，因为 $M_y=(y+1)(y+2)$ 严格递增。由此对每个 $\alpha$，统一恢复定理的严格条件都不能直接放宽到等号。见 [RowBoundary.boundary](../LeanSmallProblems/Erdos677/RowBoundary.lean)。这个构造源自负 Pell 方程，$(2x+3)^2-2(29)^2=-1$。这里没有声称每个固定 $k$ 的最佳常数都已确定。

## 9　复盘、文献与未解部分

* **同一种结构的两种用法。** §2 的行列式由共同整除给出大模数，大小约束迫使它为零。§4 的行列式在固定乘积比时严格递增，上界给出编码容量。两者分别读真实位置、整段中心。前者允许损失少量命中，后者容许无大素因子的区间。§3 解决了从单一短窗读数到所有长度的量词转换。
* **严格的停点。** (6) 是对有限集合的终止证明。定理 A、C、D 控制全部长度，但仍留有零密度的起点。一个孤立碰撞与所有这些结论相容。即使把依密度收敛换成普通极限，也还要独立处理剩下的有限起点。
* **不能直接去掉例外集。** 已有[同时光滑构造](erdos677-position.md)利用 Balog–Wooley 的思路，对任意预定有限长度和有限同余要求（取相容者），可以使两个高段中的所有完整最高素数幂都很小。该构造可保持给定余数类，不能由连续性推出每个早段都有所需的两个大标记。这里使用的是对每个固定长度可把高度任意升高，不能声称得到指定高度范围内的构造。它同时使对应格子的公因数有界，所以没有构造真实碰撞，也没有否定带有真实共同覆盖的加强命题。
* **具体缺口。** 在小标记分支，必须利用由多个较小素数幂共同拼成同一个 $x+i$ 的事实。若能把这些幂压成若干在对面单个位置联合出现的因子，就能再用 §2 的行列式。若只能分散出现，则需证明这类分散与 $U=V=1$ 冲突。可先检验一个必要的桥梁，研究每行分散到多列后，跨两行共享的列是否被迫提供足以超过面积界的乘积。这里没有假定每行的大合因子会自动落到同一列。
* **文献。** 复核了 [Kapre](https://hexagonmath.org/2612.05245) 的分离、素数幂与小有理斜率结果，另查了题号、区间最小公倍数及起点密度。已有[文献笔记](erdos677-literature.md)记录了固定长度曲线、显式分离等工作。本文用到的两个短区间定理分别在 §5、§6 给出原文位置和假设。查重范围有限，不据此主张结果首创。

## 10　核验记录

- 本轮新增八个文件，经 [All.lean](../LeanSmallProblems/Erdos677/All.lean) 统一导入。运行 `lake build LeanSmallProblems.Erdos677.All` 成功。按模块检查 [HitSlope](../LeanSmallProblems/Erdos677/HitSlope.lean)、[HitCount](../LeanSmallProblems/Erdos677/HitCount.lean)、[HitDefect](../LeanSmallProblems/Erdos677/HitDefect.lean)、[HitTransfer](../LeanSmallProblems/Erdos677/HitTransfer.lean)、[HitRatio](../LeanSmallProblems/Erdos677/HitRatio.lean)、[HitMinimum](../LeanSmallProblems/Erdos677/HitMinimum.lean)、[RowRounding](../LeanSmallProblems/Erdos677/RowRounding.lean)、[RowBoundary](../LeanSmallProblems/Erdos677/RowBoundary.lean) 及总入口。
- Lean MCP 的 `lean_diagnostic_messages` 分批返回完整、未超时、空诊断。批次结束后 Python 子进程的清理日志出现 `Event loop is closed`。另用 `#print axioms` 逐一检查全部 62 条新增定理及引理，61 条只依赖 `propext, Classical.choice, Quot.sound`，一条只依赖 `propext`。无 `sorryAx`。构建仍提示[原题文件](../LeanSmallProblems/Erdos677.lean)的开放声明含占位，原题保持未解。
- 未运行候选枚举。具体的两行分布按公式构造。定理 A 至 D 的分析数论输入及渐近推理尚需独立复核。
