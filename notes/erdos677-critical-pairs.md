# Erdős 677　任意非平凡比例只会匹配零密度的临界层

2026-12-30。以下为纸笔证明。它来自检查[任意精度读数](erdos677-power-window.md)在最简分数中还能约掉多少，亦可独立应用于[未共享临界值的归一化平方](erdos677-transfer-boundary.md)。原题的 $P_k(X)=\prod_{i=1}^k(X+i)$ 已固定，不限制比例必须来自碰撞。

## 1　同一比值的配对定理

记 $\mathcal T_k$ 为 $P_k'$ 的 $k-1$ 个根，$\mathcal V_k=P_k(\mathcal T_k)$。则
$$
 \boxed{\sup_{\rho>1}
 \#\{(\gamma,\eta)\in\mathcal T_k^2: |P_k(\eta)|=\rho\,|P_k(\gamma)|\}
 =o(k).}                                                         \tag{1}
$$
比例可为任意实数，可以随 $k$ 趋向 1，也可以无界。若 $0<\rho<1$ 交换两侧。$\rho=1$ 必须去掉，单是对角线上就有 $k-1$ 对。取绝对值后仍有 (1)，所以改为指定符号不会产生更多配对。

**右半边的等距层。** 令 $c=(k+1)/2$，$p(t)=P_k(t-c)$。其根关于零对称，相邻间隔一。反射只改整体符号。每个根间恰有一个临界点，取绝对值便是该间的最大值。把根间按关于零反射折叠，留下中点为非负的各间，自内向外以 $a=0,\ldots,n-1$ 编号，$n=\lfloor k/2\rfloor$。中点为 $a+\sigma$，偶长 $\sigma=0$，奇长 $\sigma=1/2$。记最大值为 $M_a$，其对数为 $F_a$。每一层至多代表两个临界点。

凡两相邻层都在表内，向外平移一步的比为
$$
 \left|\frac{p(t+1)}{p(t)}\right|=\frac{c+t}{c-1-t}.
$$
在前一层的极值点评估，给 $M_{a+1}/M_a$ 的下界。在后一层的极值点向内移一步，再取同一比，给上界。该有理式严格递增，极值点在开区间内。因此 $M_a$ 严格递增，相邻对数增量也严格递增。更重要的是，对每个固定 $0<\delta<1$，在 $0\le a\le(1-\delta)n$ 一致有
$$
 F_{a+1}-F_a=g(a/n)+O_\delta(1/n),\qquad
 g(t)=\log\frac{1+t}{1-t}.                                        \tag{2}
$$
这里只用两个代入点各自与 $a$ 相距有界，且 $c=n+O(1)$。令 $G(t)=\int_0^t g(s)\,ds$，则同一范围上一致有
$(F_a-F_0)/n=G(a/n)+O_\delta(1/n)$。

**联合保留位置与步长。** 反设有固定 $\epsilon>0$，沿某列 $n\to\infty$ 有至少 $\epsilon n$ 对层号 $(a,b)$ 满足 $F_b-F_a=\log\rho$。其中 $b>a$，按 $a$ 排序时 $b$ 也严格递增。去掉 $a<\delta n$ 及 $b>(1-\delta)n$ 的配对，选 $\delta<\epsilon/8$，仍有至少 $\epsilon n/2$ 对。若 $\rho$ 随输入变化，可再取子列使 $\log\rho/n\to\lambda$，因为剩下的匹配都在紧区间。

相邻配对的两个正步长 $(r,s)=(a'-a,b'-b)$ 必须满足 $r>s$。否则从较外层开始走至少同样多步，增量严格更大。所有步长总和至多 $2n$。取固定 $K>16/\epsilon$，舍去任一分量超过 $K$ 的步，仍有正比例的步。故可在一条子列上固定同一对整数 $1\le s<r\le K$，该步在每张表中至少出现 $c_\epsilon n$ 次。这没有固定原比例，也没有限制它的分母。

对这些步的起始配对，同时使用它们的总高度差与两次等长读数的差，
$$
 F_b-F_a=\log\rho,\qquad F_{a+r}-F_a=F_{b+s}-F_b .
$$
故每一个极限点 $(t,z)$，其中 $t=\lim a/n,\ z=\lim b/n$，都满足
$$
 G(z)-G(t)=\lambda,\qquad g(z)=(r/s)g(t).                          \tag{3}
$$
必须至少有三个横坐标不同的极限点。例如每次取这些步按起点排序的首、中、末三项，横坐标间距除以 $n$ 后有共同正下界，再同时取收敛子列。

**极限方程至多两解。** 置 $d=r/s>1$，$t=\tanh w$。第二式给 $z=\tanh(dw)$。第一式左边对 $w>0$ 的导数为
$$
 2w\left(\frac{d^2}{\cosh^2(dw)}-\frac1{\cosh^2 w}\right).
$$
$\cosh(dw)/\cosh w$ 从 1 严格增至无穷，因为对数导数为 $d\tanh(dw)-\tanh w>0$。故函数先严格增后严格减，每条水平线至多两个交点。这与三个极限点矛盾。层对数为 $o(k)$，每对至多贡献四对临界点，(1) 得证。

这个证明也适用于任意相邻对数增量严格递增、在每个内紧区间满足 (2)（误差只需一致 $o(1)$）的正数表。根间极值与折叠后的阶乘数表都满足同一条件。比如将 $i!(k-1-i)!$ 按关于中心的反射折叠，以右半边从中心向外计数（表长为 $\lceil k/2\rceil$）。相邻比 $(i+1)/(k-1-i)$ 直接给 (2)。故在 $|u|=|v|=1$ 的方向上，$uB P'_k(-i)=vA P'_k(-j)$ 的切线格总数也一致为 $o(k)$。对一般方向，若 $|u|B=|v|A$，所测绝对比会变回 1，此时不能使用这个推论。

## 2　对原题，去掉全部共同临界值后两侧仍各有一个大平方

设 $0\le x,\ x+k\le y$，$M_x=M_y=M$，令 $z=B P_k(x)=A P_k(y)$，$0<A<B$ 互素，$H=\log(y+1)$。由 $AB\mid L_k/k$ 得 $\log(AB)=O(k)$ 及 $x\asymp y$（在 $y/k\to\infty$ 时）。令 $F_B^*,F_A^*$ 分别为以
$$
 B\mathcal V_k\setminus A\mathcal V_k,\qquad
 A\mathcal V_k\setminus B\mathcal V_k
$$
为根集的本原无重整式。令 $D_B$ 是 $P_k'$ 中保留第一组临界点的本原因式，$D_A$ 类似。各根集在 Galois 作用下稳定，故可这样取。由 (1)，两侧都有
$$
 \deg D_B=k-1-o(k),\qquad \deg D_A=k-1-o(k).
$$
定义 $\operatorname{cont}$ 为整式内容，$N_F(z)=|F(z)|/\operatorname{cont} F(zT)$。用[导数平方的精确版本](erdos677-transfer-boundary.md)得
$$
 U_x=\frac{|D_B(x)|}{\operatorname{cont}D_B(x+MT)},\qquad
 U_y=\frac{|D_A(y)|}{\operatorname{cont}D_A(y+MT)},
$$
$$
 U_x\mid R_x,\quad U_y\mid R_y,\quad
 U_x^2\mid N_{F_B^*}(z),\quad U_y^2\mid N_{F_A^*}(z).
$$
由于 $D_B$ 的根均在 $(-k,-1)$，首项系数绝对值至少一，分母整除 $f_x\mid(k-1)!$，故
$$
 \log U_x\ge\deg D_B\log(x+1)-\log((k-1)!).
$$
另一侧相同。上界用 $R_x,R_y\le k(y+k)^k$ 即可。因此沿 $k\to\infty,\ H/\log(2k)\to\infty$ 的全范围，同时有
$$
 \boxed{\log U_x\sim kH,\qquad\log U_y\sim kH.}                      \tag{4}
$$
这里 $F_B^*(z),F_A^*(z)$ 最终非零，因两段都高于 $k$ 且根间临界值的绝对值至多 $k^k$。由内容乘法性还可写成
$$
 (U_x U_y)^2\mid N_{F_B^* F_A^*}(z).
$$
无需也没有假设 $U_x,U_y$ 互素。两根集不交也不推出两次整点取值互素。另一方面 $R_x/U_x$ 与 $R_y/U_y$ 的对数均为 $o(kH)$。所以即使只看两侧各自独有的临界值，也不会损失正比例的导数对数重量。此结论不依赖 abc 或移动式估计。

## 3　两侧之间实际能约掉多少

给出一个带长度依赖的统一上界。令 $s=k-1-\deg D_B=o(k)$。定义整式
$$
 K(X)=\operatorname{Res}_Y(P_k'(Y),A P_k(Y)-B P_k(X)).
$$
其根恰为 $B P_k(X)\in A\mathcal V_k$ 的点，故 $K,D_B$ 无公共根。$K$ 在 $x$ 处的值是 $P_k'(y)$ 的整数倍，因为 Sylvester 行列式的 Bézout 恒等式第二项消失。于是
$$
 \begin{split}
 \gcd(R_x,R_y)&\le\gcd(|P_k'(x)|,|P_k'(y)|)\\
 &\le |(P_k'/D_B)(x)|\,|\operatorname{Res}_X(D_B,K)|.
 \end{split}
$$
右边第一因子的次数为 $s$，首项绝对值至多 $k$，其根也在 $(-k,-1)$。第二因子的对数为 $O(k^3\log(2k))$。具体地，$P_k,P_k',D_B$ 系数一范数的对数均为 $O(k\log(2k))$。对 $K$ 展开阶数 $2k-1$ 的行列式，用一范数的次乘性，得 $\deg K\le k(k-1)$、$\log\|K\|_1=O(k^2\log(2k))$。再展开第二个行列式时至多有 $k$ 行取自 $K$，至多有 $k^2$ 行取自 $D_B$，排列数的对数为 $O(k^2\log(2k))$。故
$$
 \boxed{\log\gcd(R_x,R_y)\le s\log(y+k)+O(k^3\log(2k)).}            \tag{5}
$$
这和[精度定理](erdos677-power-window.md)的 $S=\gcd(Q,R_x-R_y)$ 是不同信息，$R_x,R_y$ 本身都与 $Q$ 互素。若 $H/(k^2\log(2k))\to\infty$，则 (5) 为 $o(kH)$。在较低范围没有相同的小量保证。

**第二阶即使整体约分。** 令 $N$ 为 $J_{x,2}-J_{y,2}$ 约成最简分数后的正分子。[实处下界](erdos677-power-window.md)给
$$
 D_2\ge \frac{(y-x)k^2 M^3}{(y+k)^2(x+k)^2}.
$$
从而 $\log D_2\ge(3-o(1))kH$。先分别约分，两边各除去的 $G_x,G_y$ 都整除 $L_k|\operatorname{Res}(P'_k,P''_k)|$，对数为 $O(k^2\log(2k))$。设约分后的两分母为 $b,d$，则 $b\mid R_x,d\mid R_y$。最简分数 $a/b,c/d$ 的交叉差 $ad-bc$ 与 $bd$ 的最大公因数至多为 $\gcd(b,d)^2$，因为分别与 $b,d$ 取最大公因数都等于 $\gcd(b,d)$。所以
$$
 N\ge D_2/(G_xG_y\gcd(R_x,R_y)^2).
$$
结合 (5)，当 $k\to\infty,\ H/(k^2\log(2k))\to\infty$ 时，即便整体约分仍有 $\log N\ge(3-o(1))kH>2\log M$。这项判断依赖额外高度条件，不能搬到所有高度。

## 4　闭合性

从旧的两个未共享极值到接近全部未共享临界点，有了无需猜测临界值是否全异的统一定理。但 (4) 仍是强制的下界。按[相邻区间反例](erdos677-transfer-boundary.md)，对单侧平方直接主张小于 $(1-\epsilon)kH$ 的对数上界已经失败。新问题应当保留两侧的同一点 $z$、两侧独有的临界值、真起点的间距三者。若能在不预设真同值的较大范围内，为满足上述导数约束和不交条件的两侧因子给出 $\log(U_xU_y)\le(2-\epsilon)kH$ 的独立界，就能排除长度增长的序列。还要给出有效的有限段处理才能推出原题。这里没有取得这种上界。


## 5　形式化分界

[CriticalProfile.lean](../LeanSmallProblems/Erdos677/CriticalProfile.lean) 取
$$
 P_0(w)=w\tanh w-\log\cosh w=G(\tanh w)/2 .
$$
右式可由求导和零点值相同得到。Lean 直接从左边定义出发，证明 $P_0$ 的导数、差 $P_0(dw)-P_0(w)$ 的导数及其唯一正临界点的至多性。等价方程为 $d\cosh w-\cosh(dw)=0$，左端导数在正半轴严格负。两次使用 Rolle 定理得到 **no_three**，即 $d>1$ 时任何 $0\le w_1<w_2<w_3$ 不可能令三个差相等。它不以 677 占位或外部数论定理为假设。§1 的有限层取样、趋近 (2)、极限传递、§§2–3 和 §6 的数论应用仍为纸笔。


## 6　实际接入移动式，怎样从二次规模降到一次规模

[此前的接法](erdos677-abc-center.md)把一侧的临界值多项式再和另一侧的 $A P_k$ 复合，在 $y$ 处用移动式，所需次数最高为 $k(k-1)$。现在直接在共同整数 $z$ 处用两侧。代价为需要同时传递两份平方，收益为所需次数至多 $2k-2$。

具体取 $F=F_B^*F_A^*$，令 $d=\deg F\le 2k-2$，$r=\deg D_B,\ s'=\deg D_A$。$F$ 无重。两个因式分别给出的整式整除来自重数及 Gauss 引理，故
$$
 (D_B(x)D_A(y))^2\mid F(z).
$$
这里可直接使用未归一化的因子。即使两个整数不互素，只要 $q^2\mid N\ne0$，就有 $\operatorname{rad}|N|\le |N|/q$（$q>0$）。所以
$$
 \log\operatorname{rad}|F(z)|\le d\log z+\log\|F\|_1
 -r\log(x+1)-s'\log(y+1).
$$
对[外部移动式定理](../formalizations/moving-binary-forms/MovingPolynomial.lean)取固定 $0<\eta<1$ 和整数点 $z$，若 $d\ge1,\ F(z)\ne0$，则
$$
 \boxed{r\log(x+1)+s'\log(y+1)-(1+\eta)\log z
 \le (1+C(d,\eta))(1+\log\|F\|_1).}                               \tag{6}
$$
这里把常数取为非负。上式对不要求最小公倍数相等、只要求 $z=B P_k(x)=A P_k(y)$ 的整数对一样成立。没有将 $d$ 当作全长度的固定常数。

在 $AB\mid L_k/k$ 下有 $\log\|F\|_1=O(k^2\log(2k))$。每个因子都整除对应的整式 $\operatorname{Res}_X(P_k'(X),Z-C P_k(X))$（$C=A$ 或 $B$）。后者首项绝对值为 $k^k$，所以本原因子首项至多 $k^k$。根绝对值至多 $4^k k^k$，按根分解即可。若 $H/\log(2k)\to\infty$，则 $\log z=kH+O(k)$，由 (1) 知 (6) 左侧为 $(1-\eta-o(1))kH$。因此一致有
$$
 H\ll_\eta (1+C(d,\eta))\,k\log(2k).
$$
此处“统一”仅指明示了次数常数以外的依赖。外部定理没有给这里所需的随 $d$ 增长的有效数值，且即使假设常数有界，这个高度界与已知下界之间仍有空隙。使用双侧比单侧多了一整份 $kH$ 的平方根对数，确实越过了 (6) 中的 $1+\eta$，但只得到高度界。

**信息检验。** 上述原始平方整除及其对数主项主要来自共用 $z$ 的两个逆像，不能单靠重复这个步骤辨别同值。要让剩余步骤真正用到同值，应连同实际 $M$ 对两侧导数的归一化条件或两组共同素数幂位置使用。更强的下一项检验是，在给定共用 $z$ 的两逆像后，能否对 $M_x,M_y$ 的不同素数幂部分建立严格正下界。单用 (6) 没有这样的下界。
