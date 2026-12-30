# Erdős 677　归一化导数平方与不交条件

2026-12-30。接续[逐项公因数与任意幂整除](erdos677-normalized-power.md)。本次检验上次拟用的单侧估计，并追踪它漏掉的共同变量。下文中 $\operatorname{sq}(n)$ 表示满足 $s^2\mid n$ 的最大正整数 $s$，$n$ 为正整数。

## 先区分三种问题

写
$$
P(T)=\prod_{i=1}^{k}(T+i),\quad M_x=\operatorname{lcm}_{1\le i\le k}(x+i),
\quad L_k=M_0,\quad f_x=P(x)/M_x.
$$
[原题](https://www.erdosproblems.com/677)要对所有 $k\ge1$ 排除 $0\le x,\ y\ge x+k$ 的同值 $M_x=M_y$。暂时只要求 $0\le x<y$。若有同值，令
$$
\frac BA=\frac{P(y)}{P(x)}=\frac{f_y}{f_x},\qquad
(A,B)=1,\quad z=A P(y)=B P(x),\quad H=\log(y+1).
$$
素数幂 $q$ 在长 $k$ 里命中 $n_q$ 次，对损耗的该层贡献为 $(n_q-1)_+$。两个窗口的次数差至多一，$q\mid k$ 时差零，$q>k$ 时无损耗。于是 $kAB\mid L_k$，另有 $f_x\mid(k-1)!$。后者因为多出的次数至多为 $\lfloor(k-1)/q\rfloor$。连续 $k$ 个正整数总覆盖 $q\le k$ 的至少一个倍数，故 $L_k\mid M_x$。

以下三个问题的输入不同。

1. 在给定整数上，去掉逐项公因数后，能否保留原来由临界点产生的平方？可以，且能精确读出归一化导数。
2. 只知道 $k,A,B,y$ 满足预算和单边整除时，能否证明这个平方必然很小？下文给出无穷反例，连真实同值、满次数和全部相位也同时成立。
3. 另要求两个实际窗口不交，导数平方还受什么约束？高层同余会强迫非零距离多带一段素数幂。本文给出这个约束的等式及乘积后果，尚未推出矛盾。

## 同一个多项式的系数怎样记录素数幂命中

对非零整式 $J$，以 $\operatorname{cont}$ 表示所有系数的非负最大公因数，$\operatorname{pp}$ 表示除去它后的本原部分。给定素数 $p$ 和整数 $a\ge0$，定义
$$
E_{p,J}(x,a)=v_p\operatorname{cont}J(x+p^a T)
=\min_{j\ge0}\{v_p([T^j]J(x+T))+ja\}.
$$
取 $v_p(0)=+\infty$。这是递增或持平的凹折线在整数点的值。若 $J(x)\ne0$，最终等于 $v_p J(x)$。Gauss 引理给
$$
E_{p,P}(x,a)=\sum_i\min(a,v_p(x+i)),\qquad
E_{p,P}(x,a)-E_{p,P}(x,a-1)=n_{p^a}(x)\quad(a\ge1).
$$
最后一次正增量的层数为 $v_pM_x$，无正增量时取零。所有增量的和减去此层数就是 $v_p f_x$。同一批读数分别给出共同层、重复层和乘积。

**复合律。** 对任意非常数整式 $J$ 和非零整式 $F$，设
$$
b=v_p\operatorname{cont}(J(x+p^aT)-J(x)).
$$
则
$$
E_{p,F\circ J}(x,a)=E_{p,F}(J(x),b).
$$
证明是将括号内的差除以 $p^b$。所得整式常数项为零且模 $p$ 后非常数。在 $\mathbb F_p[T]$ 中向非零多项式代入非常数多项式不会得零。应用于 $F(J(x)+p^bT)$ 除去系数的最大公共 $p$ 幂后的结果即得。此处读形式多项式，不能只看有限域上的值函数。

**全素数版本。** 对整式 $U$，下列条件等价。

- 对每个整式 $G$ 有 $\operatorname{cont}(G\circ U)=\operatorname{cont}G$。
- $U$ 模每个素数后都非常数。
- $\operatorname{cont}(U-U(0))=1$。

充分性如上，必要性只需测试一次 $G(T)=T-U(0)$。特别地，在 $G\ne0$ 时有 $\operatorname{pp}(G\circ U)=(\operatorname{pp}G)\circ U$。这给出对任意次数和任意整式的判别。

### 在区间最小公倍数处读取导数

取
$$
r_i=\frac{M_x}{x+i},\quad U_x(T)=\prod_i(1+r_iT)=\frac{P(x+M_xT)}{P(x)},\quad
R_x=U'_x(0)=\sum_i r_i=M_x\sum_i\frac1{x+i}.
$$
每个 $p$ 至少有一个 $r_i$ 为单位，故 $\gcd_i r_i=1$。更强地，$\deg(U_x\bmod p)$ 等于达到 $a=v_p M_x$ 的位置数。这个数在 $1$ 到 $p-1$ 之间。若有至少 $p$ 个 $p^a$ 的倍数，连续区间会含有一个 $p^{a+1}$ 的倍数，矛盾。$a=0$ 时同理。于是 $U'_x$ 在每个素数处都非零，即 $U'_x$ 本原。只用 $\gcd_i r_i=1$ 得不到最后一句，例如 $U=(1+T)^p$。连续性在这里有单独作用。

在刚才的复合律取 $J=P,\ a=v_p M_x$，把步长 $p^a$ 改为 $M_x$ 不改变任何系数的赋值。由于 $U_x-1$ 本原，恰有 $b=v_pP(x)$。此外
$$
P'(x+M_x T)=f_x U'_x(T),\qquad
\operatorname{cont}(P'(x+M_x T))=f_x.
$$
若 $M_x$ 相同，则 $R_x$ 随 $x$ 严格下降。故改变起点而保持最高层时，这个整数仍可分开起点。它本身并不保证两个区间不交。

### 全临界值与未共享部分要分开

设 $k\ge2$，$V$ 为 $P$ 的全部临界值，$F_B$ 为根集 $BV$ 的本原无重整式，$F_B^*$ 只取 $BV\setminus AV$。两个集合各自共轭封闭。记
$$
d_F(z)=\operatorname{cont}F(zT),\qquad
N_F(z)=|F(z)|/d_F(z).
$$
下文只在 $F(z)\ne0$ 时使用。令 $z=B P(x)$，$G(T)=F(zT)$。由保内容定理，
$$
N_F(z)=|\operatorname{pp}(G\circ U_x)(0)|.
$$
若 $G\circ U_x=D_0^e J_0$ 为整式分解，则右边恰为
$|\operatorname{pp}(D_0)(0)|^e|\operatorname{pp}(J_0)(0)|$。

**全临界值结论**为
$$
\boxed{\quad R_x^2\mid N_{F_B}(B P(x)).\quad}
$$
$P$ 的 $k$ 个不同实根强迫 $P'$ 的 $k-1$ 个根全部简单且在相邻根之间。$F_B(BP)$ 在这些点处都有至少二重零。换元后 $(U'_x)^2$ 在有理多项式环中整除 $G\circ U_x$。已证 $U'_x$ 本原，Gauss 引理将整除提升到整系数环。应用上式即得。这里没有假定 $P'$ 本原。

对 $F_B^*$，令 $D$ 是只含所选临界点的本原导数因式，取 $c_D=\operatorname{cont}D(x+M_xT)$。同理
$$
\left(\frac{|D(x)|}{c_D}\right)^2\mid N_{F_B^*}(B P(x)),\quad
c_D\mid f_x,\quad |D(x)|/c_D\mid R_x.
$$
后两式由 $D\mid P'$ 和内容的乘法性得到。因而全临界值可用完整 $R_x$。只留一侧时，若未排除临界值重合，须同时缩小导数因式。


## 上一轮的单侧平方界有无穷多个反例

给定 $0<A<B$ 互素、$AB\mid L_k/k$、$y\ge8k$、$B\mid P(y)$ 和 $A P(y)>B\max_{v\in V}|v|$。上轮希望证明
$$
\log\operatorname{sq}N_{F_B^*}(A P(y))\le c kH+Ck\log k
$$
对 $c=1/3$ 和某个绝对常数 $C$ 一致成立。**对每个固定 $c<1$ 和每个固定 $C$，都有无穷多组满足上述前件但违反该式的输入。** 甚至可取真实同值且 $[\mathbb Q((B/A)^{1/k}):\mathbb Q]=k$。构造中 $y-x=1<k$，因此只反驳放宽后的估计。

### 一步移动的充要条件

任意 $k\ge1$ 时，
$$
M_x=M_{x+1}\quad\Longleftrightarrow\quad
x+1\mid L_k\ \text{且}\ x+k+1\mid L_k .
$$
若同值，每个端点的每个素数幂都在另一段出现，两次命中的差在 $1$ 到 $k$ 之间。反向由每段都含 $L_k$ 的全部素数幂、内部 $k-1$ 项相同可知。

取 $x=kN-1,\ y=kN$，$N\ge1$。两个端点的最小公倍数为 $kN(N+1)$，故
$$
M_x=M_y\ \Longleftrightarrow\ N(N+1)\mid L_k/k,\qquad
N P(y)=(N+1)P(x).
$$
这里约掉了所有共同的内部项。通常的乘积比例与整张真实同值表由同一对整数生成。

### 使高度超出任意固定倍的对数长度

令 $w$ 趋于无穷，$n=\prod_{p\le w}p$ 为素数连乘积，$N=n^n-1$。由 Bertrand 定理选素数
$$
T<k\le2T,\qquad T=\max\{w^n,(n+1)^{\varphi(n)}\},
$$
可令 $w$ 沿素数取值。则 $N+1=\prod_{p\mid n}p^n$ 每个完整素数幂均小于 $k$。另一侧有
$$
N=\prod_{e\mid n}\Phi_e(n),\qquad
1\le\Phi_e(n)\le(n+1)^{\varphi(e)}\le(n+1)^{\varphi(n)}<k.
$$
这里用了单位根的乘积公式。不同因子两两互素。若素数 $l$ 同时整除两个，必有 $l\nmid n$，则 $T_1^n-1$ 在特征 $l$ 下可分，两个分圆因子不可能有公共根 $n\bmod l$。因此 $N$ 的每个完整素数幂也都小于 $k$。因 $k$ 是素数且两邻数互素，$N(N+1)\mid L_k/k$。

取 $A=N,\ B=N+1$。由一步判据，真实同值和比例同时成立。又 $B\mid y+k$，大参数下 $N\ge8$，$P(x)$ 大于所有临界值绝对值（根间每个因子绝对值至多 $k$）。比例次数确为 $k$。例如 $v_2(B/A)=n$ 且 $0<n<k$，若正根 $\alpha$ 次数为 $h$，对 $\alpha^k=B/A$ 取域范数得到 $k\mid nh$，故 $k\mid h$，又 $h\le k$。

由 $\log n\sim w$ 和 $\varphi(n)/n=\prod_{p\le w}(1-1/p)\to0$，
$$
\log k=o(n\log n),\qquad H\sim n\log n,\qquad H/\log k\longrightarrow\infty.
$$
这里只需 Chebyshev 的双边量级及 Euler 乘积趋零。若取素数定理和 Mertens 乘积定理，可更精确地写成 $H/\log k\asymp\log w\asymp\log\log\log k$。这族低于 $(\log k)^{3/2}/\sqrt{\log\log k}$ 的量级。它没有否定只在更高处提出的类似估计。

### 为什么归一化后仍有这么大的平方

素数 $k$ 时 $P(T)\equiv T^k-T\bmod k$，所以 $P'$ 的常数项模 $k$ 为 $-1$，其余项均被 $k$ 整除，最高次系数恰为 $k$。倒数多项式满足 Eisenstein 判别，故 $P'$ 在 $\mathbb Q$ 上不可约。于是 $V$ 是一个共轭轨道，即使暂不检查临界值是否逐个不同也够用。两组 $AV,BV$ 若相交就相等，比较最大绝对值与 $A<B$ 矛盾，因为 $0\notin V$。从而 $F_B^*=F_B$，相差符号无关。

由导数平方，有
$$
\operatorname{sq}N_{F_B^*}(A P(y))\ \ge R_x
\ge\frac{k M_x}{x+k}\ge\frac{k(y+1)^k}{(x+k)(k-1)!}.
$$
取对数得到至少 $(k-1)H-O(k\log k)$。因 $H/\log k\to\infty$，前述 $c<1$ 的上界均失败。特别地，给单侧估计再加满次数、实际损耗、真实周期相位和临界值不共享，依然不够。若预先加上不交所必需的 $B/A\ge P(y)/P(y-k)$，这族已被排除。未证明加上此条件后的估计为真或为假。

### 文献对应

[Eggleton 与 Selfridge，1976 年，§2](https://doi.org/10.1017/S1446788700013318) 的相邻光滑数构造使用分圆因子。[Balog 与 Wooley，1998 年](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf) 研究更长的连续光滑串。只限制最大素因子不能直接推出整除 $L_k$。上面的无平方因子底数、分圆值互素性与素数长度保证完整素数幂的预算，并把它接到连续窗口及本原导数上。本节给出所需独立证明，不主张分圆方法的优先权。


## 把不交条件放回同一个平方因子

任取 $0\le x<y$，令 $d=y-x$。两段公共的每个素数幂或者在公共区间内出现，或者整除某个非零差。因此
$$
\gcd(M_x,M_y)\mid \operatorname{lcm}\big(\operatorname{lcm}((y,x+k]\cap\mathbb Z),L_{d+k-1}\big),
$$
其中空区间的最小公倍数取一。下面把这个分解提升到共同最高层以上，保留真实导数。

### 逐素数的精确等式

设 $M_x=M_y=M$，$Q=M/L_k$。取 $p\mid Q$，令 $a=v_p M,\ l=v_p L_k,\ t=a-l>0$。因 $p^{l+1}>k$，每段只有一处被 $p^{l+1}$ 整除，设为 $x+i,y+j$，两处的赋值均恰为 $a$。令
$$
c=(x+i)/p^a,\quad e=(y+j)/p^a,\quad m=M/p^a.
$$
这三个数均为单位。其余项在各自倒数和中都被 $p^t$ 整除，故
$$
cR_x\equiv m\equiv eR_y\pmod{p^t},\qquad
\gcd(Q,R_x R_y)=1.
$$
于是对任意整数 $u,v$，
$$
\boxed{
\min(t,v_p(uR_x-vR_y))
=\min(t,v_p(u(y+j)-v(x+i))-a).
}
$$
这是因为对每个 $g\mid p^t$，$g\mid uR_x-vR_y$ 当且仅当 $g\mid ue-vc$。出现零差时右边按 $+\infty$ 截断即可。全体方向共享同一对单位，因此令 $S_{u,v}=\gcd(Q,uR_x-vR_y)$，有
$$
\gcd(S_{u,v},S_{u',v'})\mid uv'-vu'.
$$
这两式对任意多个方向同时成立。若所有 $u(y+j)-v(x+i)$ 都非零，则
$$
M S_{u,v}\mid
\operatorname{lcm}\big(L_k,\{|u(y+j)-v(x+i)|:1\le i,j\le k\}\big).
$$
对 $p\mid Q$ 用框内等式，对其余素数用 $L_k$。这只给必要条件，不能反过来任意指定每个方向的最大公因数。

### 在方向 $(1,1)$ 上，交叠和不交分开

记 $S=S_{1,1}$。若 $d=1$ 且同值，两端都整除 $L_k$。每个 $p\mid Q$ 的最高命中都在内部，故 $x+i=y+j$，必有 $S=Q$。单侧反例的所有额外整除都来自这个零差。

若 $d\ge k$，所有差都为正，且
$$
W_d=\operatorname{lcm}(d-k+1,\ldots,d+k-1),\qquad
\boxed{M S\mid W_d}.
$$
这里 $L_k\mid W_d$，不必另乘。普通公共层论证只能直接给 $M\mid W_d$。多出的一份 $S$ 衡量高层单位在两段有多接近。

所以给定晚段、候选比例和间距时，设 $M=M_y$。若有不交同值和实际乘积比，**同一个**正整数 $u=R_x$ 必须同时满足
$$
\begin{gathered}
u\mid\operatorname{sq}N_{F_B}(A P(y)),\quad
\frac{kM}{x+k}\le u\le\frac{kM}{x+1},\quad (u,Q)=1,\\
M\gcd(Q,u-R_y)\mid W_d,\qquad x=y-d .
\end{gathered}
$$
还有上面的全部方向式。不能直接拿最大平方根代替 $u$，也不能给不同方向另选不同的平方因子。

### 可证的分离幅度及缺口

对任意正整数 $b\ge n$，
$$
\operatorname{lcm}(b-n+1,\ldots,b)\mid L_n\binom bn.
$$
逐素数看，$p^j\le n$ 时区间命中数至少 $\lfloor n/p^j\rfloor$。超过 $n$ 的各层每次命中都给二项式至少一层。故在不交情形
$$
\frac QS\ge\frac{M^2}{L_kW_d}
\ge\frac{(y+1)^{2k}(2k-1)!}
{(k-1)!^2 L_kL_{2k-1}(d+k-1)^{2k-1}}.
$$
固定 $k$ 时右端至少为 $c_k(y+1)$，常数 $c_k>0$ 可从原式读取。这里 $d\le y$。若 $k\to\infty$，$y/k\to\infty$ 且 $d\le\delta y$，$0<\delta<1$ 固定，由 $\log L_n=n+o(n)$ 和 Stirling 公式得到
$$
\log(Q/S)\ge H+(2\log(2/\delta)-3+o(1))k .
$$
当 $\delta<2e^{-3/2}$ 时，必须丢掉至少指数级的一部分一致性。这个方向的计数无法推出矛盾，因为仍缺一个独立理由迫使同一 $u$ 与 $R_y$ 在足够多的高层一致。尤其不能把 $S\le Q$ 用反。

### 哪一种收缩已有终止证明

若有不交同值对，可限制在两段之间，取同一 $M$ 下间距最小的不交对 $(a,b)$。由已证明的相邻不交情形 $b>a+k$。向内任一步都改变最小公倍数，否则间距还能严格减小。因此
$$
\neg(a+1\mid L_k\ \land\ a+1+k\mid L_k),\qquad
\neg(b\mid L_k\ \land\ b+k\mid L_k).
$$
这等于从每段相邻同值窗口中选最靠内的端点。选取必停，却可能停在两个不同的同值区段。要靠这一步解决原题，仍须排除同一个 $M$ 在隔开至少 $k$ 步后再次出现。没有证明所有这样的端点对均不可行。

## 代码核验与下一步

五个新模块共 31 条定理，均接入 [All](../LeanSmallProblems/Erdos677/All.lean)。

- [ScaleContent](../LeanSmallProblems/Erdos677/ScaleContent.lean) 证明全素数判别、乘积代换和任意幂的精确分解。
- [ScaleDerivative](../LeanSmallProblems/Erdos677/ScaleDerivative.lean) 在给定约化次数和分解后证明导数本原与平方整除。
- [PowerNeighbors](../LeanSmallProblems/Erdos677/PowerNeighbors.lean) 证明分圆值的乘积、互素、大小界以及所需的相邻整数整除。
- [IntervalTransfer](../LeanSmallProblems/Erdos677/IntervalTransfer.lean) 证明公共层分解、一步判据、乘积比、分圆构造到真实同值的合成定理和最小间距端点结论。
- [TransferResidue](../LeanSmallProblems/Erdos677/TransferResidue.lean) 证明任意子模数的方向传递等价及行列式限制。

Lean MCP 的 lean_diagnostic_messages 对上述五个模块和入口完整返回空诊断，客户端随后清理事件循环时有提示。独立 lake build LeanSmallProblems.Erdos677.All 通过。逐条检查公理，均在 propext、Classical.choice、Quot.sound 以内，不依赖原题占位。原始猜想的 sorry 未动。

素数幂计数到导数次数的专门化、临界值及其不可约性应用、无穷族的渐近比较、各素数拼合成 $MS\mid W_d$ 及其量化后果为纸笔。未调用外部 ABC 包，未枚举候选。后续若要沿平方路线闭合，须在同一因子上给出与距离上界冲突的独立下界，或严格证明其可能的全部剩余类在允许区间内无代表。只给固定参数下的有限列表仍不够。
