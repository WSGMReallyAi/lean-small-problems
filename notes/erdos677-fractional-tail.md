# Erdős 677 的分数次幂余项与起点上界

本页是纸笔推导，尚未用 Lean 核验。研究 [原题](https://www.erdosproblems.com/677) 的整次幂比值分支。沿用 [跨带相容性](erdos677-root-compatibility.md) 的起点和系数约定，取
$$
 k\ge2,\quad m>n\ge0,\qquad P(T)=\prod_{i=1}^k(T+i),\quad
 M_a=\operatorname{lcm}(a+1,\ldots,a+k),\quad L_j=\operatorname{lcm}(1,\ldots,j).
$$
原题另有 $m\ge n+k$，本页估计不依赖这一间距。将 $P(n)/M_n$ 与 $P(m)/M_m$ 之比约成互素正整数之比 $A:B$。碰撞 $M_m=M_n$ 等价于 $AP(m)=BP(n)$。

**结论。** 若碰撞且 $A=u^e,\ B=v^e$，其中 $e\ge2$ 整除 $k$，写
$$
 h=k/e,\quad r=\begin{cases}1& h\text{ 为奇数},\\2& h\text{ 为偶数},\end{cases}
 \qquad D=e^h\prod_{p\mid e,\ p\text{ 素}}p^{\nu_p(h!)},\qquad W=((k-1)!)^{1/e}.
$$
则
$$
 \boxed{\quad(n+1)^r<\frac{DvW(k-1)^r}{\pi},\qquad m+k\le4(n+k).\quad} \tag{1}
$$
特别地，在这一分支上一致有
$$
 \log(m+1)\le \frac{h}{r}\log k+O(h\log\log(3k)+\log k).
$$
[原有 Runge 推导](erdos677-gcd.md)给出 $\log m=O(k^6\log k)$。这里用实轴上的余项符号代替二元辅助多项式与结式，并保留一个跨模数相同的正整数。**未排除界内全部起点，也未排除不存在这种 $e$ 的分支。**

## 1. 一个与碰撞无关的余项定理

固定 $e\ge2$ 且 $e\mid k$。在 $T>-1$ 上取正实根 $Q(T)=P(T)^{1/e}$。写
$$
 \prod_{i=1}^k(1+iz)^{1/e}=\sum_{j\ge0}a_j z^j,\qquad
 F(T)=\sum_{j=0}^h a_j T^{h-j},\qquad E(T)=F(T)-Q(T).
$$
这里各因子在零点的值取 $1$。$F$ 是 $Q$ 在无穷远的多项式部分。取 $c=(k+1)/2$。则存在一列**严格正的有理数** $\mu_j$，使
$$
 E(T)=\sum_{j=0}^{\infty}\frac{\mu_j}{(T+c)^{r+2j}},\qquad
 0<\mu_j\le\frac{2W(c-1)^{r+2j}}{\pi(r+2j)}. \tag{2}
$$
级数在整个 $T>-1$ 收敛。特别地，$E>0$ 且严格递减，更一般地对所有整数 $a\ge0$ 有 $(-1)^aE^{(a)}>0$。

**割线积分。** 对复变量 $z$ 取 $\prod_{i=1}^k(z+i)^{1/e}$，各因子用主支。负实轴上 $z=-x,\ x>k$ 时，上下边界的相位都是 $(-1)^h$，因 $P$ 在该段没有零点，两边由相同边值选取同一局部解析 $e$ 次根，故可沿此段解析延拓。也可直接在整条负半轴的割线上计算，这段的跳跃为零。无穷远处 $Q(z)-F(z)=O(1/z)$。在 $1<x<k$ 且 $x$ 非整数处，令 $w(x)=|P(-x)|^{1/e}$，则上边界值减去下边界值是
$2\mathrm i\,w(x)\sin(\pi\lfloor x\rfloor/e)$。对 $(Q(z)-F(z))/(z-T)$ 用 Cauchy 积分公式，大圆贡献趋零，分支点处函数有界，小圆贡献也趋零。割线上边从 $-k$ 到 $-1$，分母为 $-x-T$，故
$$
 E(T)=\frac1\pi\int_1^k
 \frac{w(x)\sin(\pi\lfloor x\rfloor/e)}{T+x}\,dx. \tag{3}
$$

**反射与符号。** 代换 $x\mapsto 2c-x$ 保持 $w$，将正弦乘上 $(-1)^{h+1}$。在 $1<x<c$ 上，令 $Y=T+c$、$s=c-x$，配对后的核为
$$
 \frac1{Y-s}+\frac{(-1)^{h+1}}{Y+s}
 =2\sum_{j=0}^{\infty}\frac{s^{r+2j-1}}{Y^{r+2j}}.
$$
因 $0\le s\le c-1<Y$，可一致展开后积分。于是
$$
 \mu_j=\frac2\pi\int_1^c w(x)\sin(\pi\lfloor x\rfloor/e)(c-x)^{r+2j-1}\,dx. \tag{4}
$$
这些系数也是 $Q(Y-c)$ 在无穷远展开的相应负次项系数取负。由二项级数，$\mu_j$ 都是有理数。

对每个固定 $0<t<1$，将左半段按 $x=l+t$ 分组，$l$ 取满足 $1\le l$、$l+t<c$ 的连续整数。当下一项仍在左半段时，
$$
 \frac{w(l+1+t)}{w(l+t)}
 =\left(\frac{l+t}{k-l-t}\right)^{1/e}<1.
$$
因此 $w(l+t)(c-l-t)^{r+2j-1}$ 为严格递减的正权。令 $\theta=\pi/e$，则对所有 $b\ge1$，
$$
 \sum_{l=1}^b\sin(l\theta)=
 \frac{\sin(b\theta/2)\sin((b+1)\theta/2)}{\sin(\theta/2)}\ge0.
$$
因为 $\sin(l\theta/2)$ 的零点在整数 $2e$ 的倍数处，相邻整数取值不会异号。第一项严格为正。分部求和可知，只要这一组非空，加权和便严格为正。非空的 $t$ 构成正测度集合，故 (4) 严格为正。

对 $x=l+t$，$1\le l<k$，各边乘积估计给出
$$
 |P(-x)|\le l!(k-l)!\le(k-1)!.
$$
代入 (4) 得到 (2) 的上界。由局部一致收敛可逐项求导，得到各阶导数的符号。另由 (3) 在 $r=1$ 时直接取绝对值，在 $r=2$ 时先配对再用
$$
 0\le \frac1{T+x}-\frac1{T+2c-x}
 \le\frac{k-1}{(T+1)^2}\qquad(1\le x\le c)
$$
可得统一界
$$
 0<E(T)\le \frac{W(k-1)^r}{\pi(T+1)^r}. \tag{5}
$$

## 2. 清分母与高度

令 $f=DF$。证明 $f\in\mathbb Z[T]$。将 $\prod(1+iz)$ 写成 $1+U(z)$，其中 $U(0)=0$ 且系数为整数。只需处理 $0\le l\le h$ 的
$$
 \binom{1/e}{l}=\frac{\prod_{j=0}^{l-1}(1-ej)}{e^l l!}.
$$
若素数 $p\nmid e$，每个 $p^b$ 在分子各项中至少命中 $\lfloor l/p^b\rfloor$ 次，所以分母中的 $p$ 被完全约去。对 $p\mid e$ 直接用 $h\nu_p(e)+\nu_p(h!)$ 即可。又 $\nu_p(h!)\le h/(p-1)\le h$，故 $D\le e^{2h}$。

只要 $P(m)/P(n)=(v/u)^e$，其中 $v>u>0$ 为整数，就有 $uQ(m)=vQ(n)$。用 (2) 和 (5)，得到正整数
$$
 J=vf(n)-uf(m)=D\big(vE(n)-uE(m)\big),\qquad
 1\le J<\frac{DvW(k-1)^r}{\pi(n+1)^r}. \tag{6}
$$
这一步不要求最小公倍数相等。由 (6) 立得 (1) 的首式。

回到碰撞，已知 [重复层整除界](erdos677-exclusive.md) $AB\mid L_{k-1}$。也可逐层看出这一点。长度 $k$ 的区间中 $q=p^b$ 的倍数个数为 $N_q$ 时，$P/M$ 在这一层贡献 $\max(N_q-1,0)$。两段的个数差至多一，且 $q\ge k$ 时均无贡献。于是 $|v_p(A)-v_p(B)|\le\nu_p(L_{k-1})$，互素性给出所需整除。因 $(uv)^e=AB$，可逐素数开出
$$
 uv\mid L_{\lfloor(k-1)^{1/e}\rfloor}.
$$
特别地 $2^e\le k-1$，且 $k^{1-1/e}\ge2^{e-1}\ge e$，故 $(k-1)^{1/e}\le h$。由 $L_j\le4^j$ 得 $v\le4^h$。又
$$
 \left(\frac{m+k}{n+k}\right)^k\le\frac{P(m)}{P(n)}=(v/u)^e\le4^k.
$$
这证明 (1) 的次式。将 $D\le e^{2h},\ W\le k^h,\ e\le\log_2(k-1)$ 代入并用 $m+1\le4k(n+1)$，得到开头的对数界。

## 3. 不同模数与有符号根共用的整数

利用 $Q(Y-c)$ 在无穷远的展开只含次数 $h,h-2,h-4,\ldots$，得到
$$
 f(-T-k-1)=(-1)^h f(T).
$$
确实，$P(Y-c)$ 的各个根关于零成对，奇数长度时另有根零，所以 $Y^{-k}P(Y-c)$ 是 $Y^{-2}$ 的多项式。记 $d=m-n,\ X=m+n+k+1$。对任意观测的剩余类 $m\equiv a,\ n\equiv b\pmod q$，同一个 $J$ 满足
$$
 \begin{aligned}
 J&\equiv vf(b)-uf(a) &&\pmod q,\\
 J&\equiv(v-u)f(n) &&\pmod d,\\
 J&\equiv(v-(-1)^h u)f(n) &&\pmod X.
 \end{aligned} \tag{7}
$$
若 $h$ 为奇数，$f$ 有根 $-c$，由 Gauss 引理，整数多项式 $(2T+k+1)/\gcd(2,k+1)$ 整除 $f$。于是
$$
 \frac{\gcd(2m+k+1,2n+k+1)}{\gcd(2,k+1)}\mid J.
$$
若 $h$ 为偶数，$2^h f((Y-k-1)/2)$ 是整系数偶多项式，所以
$$
 2^h J\equiv (v-u)2^h f(-c)\pmod{\gcd(2m+k+1,2n+k+1)^2}.
$$
最后一个同余中不能随意约去 $2^h$。以上各式代入 [有符号根解码](erdos677-root-compatibility.md) 的 $m,n$ 即可检验，不要求不同观测的根本身相同。

若只据一族有限同余预筛，取所有相容条件的公共最小正解 $J_*$。非互素模数用广义中国剩余定理，线性同余先按最大公因数约化。由 (6) 可把 (1) 首式的右端再除以 $J_*$。如已知全部起点，则可直接用 $J$。相容性只给下界，不能假定 $J_*$ 一定大。

还可给任意截断精度。取整数 $s\ge0$，令 $\rho=(c-1)/(n+c)<1$，置
$$
 J_s=D\sum_{j=0}^{s-1}\mu_j
 \left(\frac{v}{(n+c)^{r+2j}}-\frac{u}{(m+c)^{r+2j}}\right).
$$
由 (2) 每一项严格为正，且碰撞必有
$$
 J_s<J<J_s+\frac{2DvW}{\pi}\,
 \frac{\rho^{r+2s}}{(r+2s)(1-\rho^2)}. \tag{8}
$$
若开区间内没有满足这些同余的整数，即可排除该点。反向，固定 $m,n,u,v$，若实际算出的 $J=vf(n)-uf(m)$ 对所有 $s$ 满足 (8)，令 $s\to\infty$ 即得 $uQ(m)=vQ(n)$。这给出等价判据，单独不能推出所有候选均失败。

## 4. 另一条只用实变量的数量级复核

若只需 $\log(m+1)=O(h\log k)$，可以避开割线积分。由 $[z^j]U\le k^{2j}$ 和正整数组合数可得 $|a_j|\le (2k^2)^j$，因为 $|\binom{1/e}{l}|\le1$ 且 $[z^j]U^l\le\binom{j-1}{l-1}k^{2j}$ 对 $1\le l\le j$ 成立。因此 $T\ge4k^2$ 时 $F(T)>0$ 且
$$
 |F(T)-Q(T)|\le \frac{2(2k^2)^{h+1}}{T}.
$$
若 $n>2D(u+v)(2k^2)^{h+1}$，由 $uQ(m)=vQ(n)$ 知整数 $vf(n)-uf(m)$ 绝对值小于一，只能为零。

为排除零，写 $f_1(T)=f(T+1)$，取相邻项的商
$$
 R(T)=\frac{f_1(T)^e/P(T+1)}{f(T)^e/P(T)}
 =\left(\frac{f_1(T)}{f(T)}\right)^e\frac{T+1}{T+k+1}.
$$
它趋于 $1$，且不恒为 $1$，因为 $(T+k+1)/(T+1)$ 在 $-1$ 有一阶极点，不可能是有理函数的 $e$ 次幂。将 $R'/R$ 乘以 $(T+1)(T+k+1)f_1f$，得到非零整数多项式
$$
 N=e(T+1)(T+k+1)(f_1'f-f_1 f')+kf_1 f.
$$
取 $C=D(8k^2)^h$，由系数估计及平移一格后范数至多乘以 $2^h$，有 $\|f\|_1,\|f_1\|_1\le C$。从而 $\|N\|_1\le(4k(k+2)+k)C^2$。当 $T$ 大于这个数，首项绝对值压过其余各项，故 $R$ 严格单调趋于 $1$，恒在 $1$ 的同一侧。于是 $f(T)^e/P(T)$ 在该范围的整数点上严格单调，不能在 $m,n$ 取同值。这与 $vf(n)=uf(m)$ 及 $u^eP(m)=v^eP(n)$ 矛盾。取两项阈值的最大值即可。两项阈值的对数在碰撞时都是 $O(h\log k)$。

这一复核用到连续积平移后只剩两个端点。第 1 节更强的符号论证还用到等距根与正弦前缀和。主要限制在第 2 节，若 $B/A$ 没有给定的有理 $e$ 次根，余项定理依然成立，但式 (6) 的正整数下界没有由此得到。未做候选枚举或优先权认定。
