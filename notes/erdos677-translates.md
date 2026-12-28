# Erdős 677 的多区间平均间距、命中恢复与重复次数

2026-12-28。记 $P(a)=\prod_{j=1}^k(a+j)$，$M(a)=\operatorname{lcm}(a+1,\ldots,a+k)$，$L=L_k=M(0)$，$F=(k-1)!$。所有对数均为自然对数。

## 1. 任意有限族的结论

取 $m\ge k\ge1$，$S\subset[0,m]\cap\mathbb Z$，$r=|S|\ge2$，不同起点间距至少为 $k$。取任意正整数 $N$，只要求 $N\mid M(a)$ 对每个 $a\in S$ 成立。置
$$
 \lambda=\log(m/k),\quad \ell=\log N/k,\quad
 \eta_{ab}=\log(|a-b|/k),\quad
 \bar\eta=\frac{1}{r(r-1)}\sum_{a\ne b}\eta_{ab},\quad
 x_r=\sqrt{\frac{2(r+1)}{r}}.
$$

**共同整数定理，Lean 已核验。** 对任意实数 $\delta\ge\lambda-\ell$，
$$
 \boxed{\lambda\le x_r\bar\eta+19+\frac{3r^2}{2(r^2-1)}\delta.}       \tag{1}
$$
$\delta$ 可以取负值。对 $0\le T\le\ell-2$，另有
$$
 \boxed{\frac{T^3}{2}\sum_{a\ne b}\frac1{(\eta_{ab}+2)^2}+3\ell
       \le r^2(\lambda+14)+2(\lambda+2)+6r.}                        \tag{2}
$$
当 $\ell<2$ 时只用 (1) 和下文的任意半径不等式。没有把 $r$ 当成绝对常数。

若 $M(m)\mid M(a)$ 对每个 $a\in S$ 成立，可取 $N=M(m)$，由 $M(m)\ge (m/k)^k$ 得 $\delta=0$。特别地可取同值族和它的最大起点。将 (1) 指数化得
$$
 \left(\prod_{a<b,\ a,b\in S}(b-a)\right)^{1/\binom r2}
 \ge k\,e^{-19/x_r}(m/k)^{\sqrt{r/(2(r+1))}}.                     \tag{3}
$$
任意一对满足和两段同样强的必要条件。额外收益来自同一批素数同时在所有区间命中。

**不等间距。** 当 $\lambda\to\infty$、$\ell\ge\lambda-o(\lambda)$ 时，取 $T=\min(\ell,\lambda)-2$。对固定 $r$，把起点排序并取各 $\eta_{ab}/\lambda$ 有极限 $\theta_{ab}$ 的子列。(2) 排除零极限并给出
$$
 \sum_{a<b}\theta_{ab}^{-2}\le r^2-1.                              \tag{4}
$$
三段时，若某一对趋于 $1/\sqrt3$，另两对中较远的一对至少趋于 $\sqrt{2/5}$ 的下界。由于 $1/\sqrt3<\sqrt{2/5}$，三角不等式迫使两条更长边的比值趋于 1，故二者下极限都至少为 $\sqrt{2/5}$。这也说明临界的两段间距不能在三段中出现两次。若 $r$ 随长度增长，在 (2) 中先除以 $r^2\lambda$ 即可使用，不要求逐对极限。

以上 (3)、(4) 是由已核验不等式得到的纸笔推论。它们不保证两段碰撞必然产生第三段。原题仍要求对每个 $k$ 直接排除 $r=2$。

## 2. 与已发表和已公开工作的关系

[题目页](https://www.erdosproblems.com/677)给出原始量词。[问题索引](https://erdosproblemaday.com/problem/677)仍列为未解决。[近期核验记录](https://erdosproblemaday.com/submission/9jbhte)指向 Adrián González Mesa 的 [UniformHalf.lean](https://github.com/adriangmweb/erdos-677-lcm-separation/blob/f8b656ead0796e699afe9d69f544e149a03e5e3c/proof/UniformHalf.lean#L53-L84) 和[证明说明](https://github.com/adriangmweb/erdos-677-lcm-separation/blob/f8b656ead0796e699afe9d69f544e149a03e5e3c/PROOF.md)。其 FourProj.half_equal 已得
$$
 m-n>\tfrac12 k(m/k)^{1/\sqrt3}
$$
对所有等值的两段成立。FourProj.half_separation 对任意两段还允许在左端乘
$R^{2/(3k)}$，$R=M(m)M(n)/\gcd(M(m),M(n))^2$。若 $M(m)\mid M(n)$，由[尺度引理](../LeanSmallProblems/Erdos677/Gcd.lean)得 $R=M(n)/M(m)\le 4^k$，故此处也可直接用其更强常数 $1/(2\cdot4^{2/3})$。四方向的二次权重和两段指数已在该工作出现。这里的两段证明给出一个不需要长度分段的较弱版本。

本次读了该提交的题面和推导，未在本地重跑外库。上述严格常数与任意两段的比值修正按外部结果引用。本地证明只复用本库的整除引理和 Mathlib。主要变化是将两段的正反窗口统一为所有差和一个总和，允许任意共同整数，再为每对独立选半径。经 alphaXiv 和 Firecrawl 以题号、多段同值、分离界和几何平均间距检索，未从查到的材料确认 (1)、(2) 已有同样表述。检索有覆盖限制，不作首创性判断。早期分离结果及 Kapre 的对齐论证见[文献记录](erdos677-literature.md)。

## 3. 共同整数如何约束全部投影

对每个 $p\mid N$ 记 $q_p=p^{v_p(N)}$，$w_p=\log q_p$。在每段各选一个 $y_a(p)\in(a,a+k]$ 使 $q_p\mid y_a(p)$，位置有多个时任选一次并固定。定义
$$
 z_a(p)=y_a(p)-a-(k+1)/2,\qquad
 V(f)=12\sum_{p\mid N} f(p)^2 w_p .
$$
$N=1$ 时按空和处理。对任意正整数标号 $Y(p)$，只要 $q_p\mid Y(p)$，就有如下同时适用于所有连续线束的估计。若 $0\le u\le v\le D B$，$B\ge k$，$h=v-u$，则
$$
 \prod_{u<Y(p)\le v}q_p\mid M(u,h)\mid L_h\binom vh,\qquad
 \sum_{u<Y(p)\le v}w_p\le h(\log(B/k)+2)+Dk.                        \tag{5}
$$
这里 $M(u,h)$ 表示长度为 $h$。第一步利用不同素数互素。第二步复用 [interval_dvd](../LeanSmallProblems/Erdos677/DirectionSieve.lean)。最后由 $L_h\le4^h$ 和 $\binom vh(k/B)^h\le(1+k/B)^v\le e^{Dk}$。对非负权重 $f$，若每个正上水平集都是一个区间，逐层加 (5) 可得
$$
 \sum_p f(Y(p))w_p\le(\log(B/k)+2)\sum_i f(i)+Dk\max_i f(i).       \tag{6}
$$
求和区间包含全部标号。Lean 用有限集上逐次减掉最小值的归纳处理任意实权重。

写 $\mathcal L=\lambda+2$，$W=\log N$。在原区间上把 $z_a^2$ 拆成两侧正部的平方，用 (6) 和 $D=2,B=m$ 得
$$
 V(z_a)\le(k^3-k)\mathcal L+12k^3.
$$
对标号 $Y(p)\in(u,v]$，取 $f(i)=(R^2-(i-c)^2)_+$。支撑在区间内的非负部分若有 $j$ 项，则由连续整数平方和公式，
$$
 \sum f(i)\le jR^2-j(j^2-1)/12\le4R^3/3+(v-u)/12.
$$
最后一步的余项为 $(j-2R)^2(j+4R)/12+(v-u-j)/12$。令 $R=xk/2$，$x\ge0$，得
$$
 V(Y-c)\ge 3x^2 k^2 W-(2x^3 k^3+v-u)(\log(B/k)+2)-3Dx^2k^3.       \tag{7}
$$

对每一对用较大段命中项减较小段命中项。标号为正，取 $B=|a-b|,\ D=2,\ v-u=2k$。对全部命中项的和取 $B=m,\ D=2r,\ v-u=rk,\ x=1$。平移中心后分别得到 $z_b-z_a$ 和 $\sum z_a$。它们之间有精确恒等式
$$
 \sum_{a<b} V(z_b-z_a)+V\left(\sum_a z_a\right)=r\sum_a V(z_a).     \tag{8}
$$
对两段，这正是行、列、差、和的平行四边形恒等式。对更多段，逐对使用两段界不能恢复 (8) 中总和要承担的质量。

所有差使用 $x=x_r$，有 $r(r-1)x^2=2(r^2-1)$。由 $\bar\eta\le\lambda$，(7) 中宽度带来的线性误差至多为 $r^2 k\mathcal L$，恰由行上界中的负项抵消。代入 $W\ge k(\lambda-\delta)$ 后得
$$
 4(r^2-1)\big(\mathcal L-x_r(\bar\eta+2)\big)
 \le 48r^2+12r-12+6r^2\delta.
$$
用 $(r-2)(20r+28)\ge0$ 和 $x_r\le2$ 得 (1)。逐对取 $x=T/(\eta_{ab}+2)$，则单对下界为
$k^3 T^3/(\eta_{ab}+2)^2-2k(\eta_{ab}+2)$。代入 (8) 即 (2)。

**更强的纸笔版本。** 总和的半径也可以调整。把 (7) 的 $x$ 换为 $(\ell-2r)_+/(\lambda+2)$，总和贡献的主项变为 $k^3(\ell-2r)_+^3/(\lambda+2)^2$。故
$$
 \sum_{a<b}\frac{(\ell-2)_+^3}{(\eta_{ab}+2)^2}
 +\frac{(\ell-2r)_+^3}{(\lambda+2)^2}\le r^2(\lambda+14).           \tag{9}
$$
这保留了不同投影在同一个 $N$ 下的限制。在 $\ell$ 接近 $\lambda$ 的情形，(9) 与 (2) 有相同的极限常数。


## 4. 为什么只增加方向可能无效

以下是对连续松弛问题的纸笔反例。把每个命中位置除以 $k$，将总质量归一为 1，假设每个坐标边缘在 $[-1/2,1/2]$ 上均匀。给所有非零整数方向 $c\in\mathbb Z^r$ 加入两种一维密度上界。若 $\sum c_i=0$，上界为 $\theta$，否则上界为 1。这模拟所有起点在直径 $m^{\theta+o(1)}$ 内且 $\log k=o(\log m)$ 时，(5) 对每个固定方向给出的一般高度上界。对有额外消去、标号为零或更短的方向，应分别处理。模型没有要求出现素数或精确同余。

对 $r=2,3$，取 $\mathbb R^3$ 中的 $r$ 个单位向量 $v_i$，两两内积 $-1/r$。可取正则单形的 $r$ 个顶点向量，也可由 Gram 矩阵的正定性构造。令 $U$ 在单位球面上均匀，取 $Z_i=\langle U,v_i\rangle/2$。球面带面积正比于高度，故 $c\cdot Z$ 在长为 $\|\sum c_i v_i\|$ 的中心区间均匀。添上 $c_{r+1}=0$，有
$$
 \left\|\sum c_i v_i\right\|^2
 =(1+1/r)\sum c_i^2-(\sum c_i)^2/r
 =\frac1r\sum_{i<j\le r+1}(c_i-c_j)^2.
$$
非恒定整数向量至少有 $r$ 对不同值，故长度至少为 1。若 $\sum c_i=0$，则 $\sum c_i^2\ge2$，长度至少为 $x_r$。所以所有限制同时成立，且任意差方向的密度正好是 $1/x_r$。该例还使坐标和方向的长度恰为 1。

因此即使在这个模型里一次加入所有整数方向，也不能提高两段的 $1/\sqrt3$ 或三段的 $\sqrt{3/8}$。这既不是整数反例，也没有声称四段以上存在同类模型。真正的整数问题还要求每个素数所选位置能共同恢复起点。

## 5. 给定周期系数，恢复同一素数的全部高位

以下在同值 $M(a)=M$ 的族中工作。由 [Cross.scale](../LeanSmallProblems/Erdos677/Gcd.lean) 有 $\tau_a\mid L$，$\tau_a P(a)=FM$。若 $q=p^e\parallel M$ 且 $q>k$，写 $b=v_p(L)$，$g=p^{e-b}$。第 $a$ 段有唯一的 $t_a\in[1,k]$ 使 $q\mid a+t_a$，且 $X_a=(a+t_a)/q$ 为 $p$ 进单位。对位置 $t$ 置
$$
 T_t=\prod_{j\ne t}(j-t),\quad c_{tj}=p^b/(j-t),\quad
 K_t(X)=\prod_{j\ne t}(1+g c_{tj}X).
$$
$c_{tj}\in\mathbb Z_{(p)}$，因为 $|j-t|<k$。代入真实乘积给出
$$
 X_a K_{t_a}(X_a)=A_a,\qquad A_a=\frac{FM}{\tau_a T_{t_a}q}.          \tag{10}
$$
先在有理数中约分再取剩余类。每个 $K_t(X)$ 对整数输入都模 $p$ 等于 1，所以 (10) 保证 $A_a$ 是单位。给定假想的 $M,\tau_a,t_a$，若右侧不是单位，立刻排除。

**有限恢复定理。** 对任意交换环，令 $K(X)$ 为上述有限乘积，若 $g^n=0$，则对任意 $A$，
$$
 u_0=0,\qquad u_{s+1}=u_s+A-u_sK(u_s)
$$
在第 $n$ 步给出 $XK(X)=A$ 的唯一解。事实上 $XK(X)-YK(Y)=(X-Y)(1+gD)$，故一步使误差多一因子 $g$，残差亦然。对 $\mathbb Z/p^h$ 取 $n=\lceil h/(e-b)\rceil$ 即可。由此恢复 $a\pmod{p^{e+h}}$。对有限个素数的结果用中国剩余定理合并，同一素数不同阶由唯一性自动相容。$g^2=0$ 时 $K(X)=1+gX\sum c_{tj}$。这个公式只需一个位置和一阶系数，不限于一次出现的大素数。

对两段 $a\ne a'$，定义
$$
 \mu_{aa'p}=v_p(X_a-X_{a'})=v_p\big(X_a K_{t_{a'}}(X_a)-A_{a'}\big).
$$
相等是因为差商模 $p$ 为 1。两个命中项不同，赋值有限。若 $t_a=t_{a'}$，则 $\mu_{aa'p}=v_p(A_a-A_{a'})$，也等于两个周期系数同时约去公因数后差的赋值。若比较反向窗口，将其中一个起点改为 $-a-k-1$，命中位置改为 $k+1-t_a$，乘积右侧改乘 $(-1)^k$。上面的差商推导对有符号输入不变。这与[位置估计](erdos677-position.md)的局部等距性相通。新用途是只给定 $M,\tau,t$ 即可在每个有限精度恢复命中项，并且对同一族的所有对使用同一次恢复。

## 6. 把重复次数与提升量放入同一个不等式

这一节的实数估计是纸笔证明。思路与 Gallagher 的 [A larger sieve](https://eudml.org/doc/205009)，Acta Arithmetica 18 (1971), 77–81 的差积计数有关。以下证明自足，保留素数幂、连续平移和提升量。

设 $r\ge2$ 个互不相交的等长区间具有同一 $M$，$D=\max S-\min S$，定义
$$
 X=(FM)^{1/k},\quad \Lambda=\log(M/L)/k,\quad Y=\Lambda+\log4,\qquad U=\log(X/D).
$$
$L\mid M$。由 $P(a)^{1/k}=X/\tau_a^{1/k}$，这些值在 $[X/4,X]$ 内。函数 $P(a)^{1/k}$ 的导数至少是 1，这是对 $(a+j)^{-1}$ 使用算术几何平均不等式。于是
$$
 (r-1)k\le D\le3X/4,\qquad \log(4/3)\le U\le Y.
$$
上界用 $X\le4k e^\Lambda$。以下结论对任意子族单独成立。
$$
 \boxed{r\le\min\left\{\frac{kY+\log32}{U},
                 4(Y/U)^2+2\log(32)/U\right\}.}                     \tag{11}
$$
因此同一 $M$ 的两两不交区间数至多 $O((1+\log(M/L)/k)^2)$，常数不依赖长度。另有 $r\le\#\{t:t\mid L\}$，因为 $\tau_a$ 严格递减。可以取两个界的较小者。只使用第一项且放弃不交条件时，仍有 $D\ge r-1$，下文 $h=1$ 的证明给出同样的第一项。

固定 $1\le h\le k$，把每个起点换成 $a+u,\ 0\le u<h$ 得 $rh$ 个不同整数，记为 $\mathcal B$。对每个 $p^j\mid M,\ j\ge1$，起点模 $p^j$ 形如 $-t$，$1\le t\le k$，故平移族至多占用 $w_{p^j}=\min(p^j,k+h-1)$ 类。补零后令 $E_{p^j}$ 为各类占用数减去 $rh/w_{p^j}$ 的平方和。令
$$
 S_h=\sum_{p^j\mid M}\frac{\log p}{w_{p^j}},\quad
 \mathcal E_h=\sum_{p^j\mid M} E_{p^j}\log p,\quad
 \mathcal T_h=\sum_{a\ne a'}\sum_{p^e\parallel M,\ p^e>k}
    (h-|t_a-t_{a'}|)_+\,\mu_{aa'p}\log p ,
$$
其中 $t_a$ 在内和中按该素数读取。对有限不同整数集 $B$，以 $V_0(B)=\sum_{u\ne v\in B}\log|u-v|$ 表示有序差积的对数。逐层计数得到
$$
 (rh)^2 S_h-rh\log M+\mathcal E_h+\mathcal T_h\le V_0(\mathcal B).
$$
每层的有序不同点重合数正好为 $(rh)^2/w_{p^j}-rh+E_{p^j}$。最高幂以上的贡献来自 $u-v=t_a-t_{a'}$ 的平移对，每对差正好是两个命中项之差，因而只加额外的 $\mu$ 层，避免重复。

两段之间按 $u,v$ 交换配对，利用 $(d+u-v)(d+v-u)\le d^2$，得到
$$
 V_0(\mathcal B)\le h^2 V_0(S)+r h^2\log h.
$$
另有
$$
 V_0(S)\le r(r-1)\log(D/4)+r\log(4r).
$$
把 Vandermonde 矩阵的第 $s$ 次幂列换成同次首一 Chebyshev 列。$s\ge1$ 时由 $T_s$ 的首项 $2^{s-1}$ 和区间线性伸缩，每项绝对值至多 $2(D/4)^s$，零次列为 1。用 Hadamard 并对行列式平方取对数即得所示上界。

所有 $p^j\le k$ 已在 $M$ 中，且 $\log F=\sum_{p^j\le k}\lfloor(k-1)/p^j\rfloor\log p$。因此
$$
 S_h\ge \frac{\log F}k+\frac{\log(M/L)}{k+h-1}
 \ge\log X-\log4-\frac{h-1}{k+h-1}\Lambda.
$$
合并可得带提升量的判据
$$
 \boxed{r\left(U-\frac{h-1}{k+h-1}\Lambda\right)
     +\frac{\mathcal E_h+\mathcal T_h}{rh^2}
 \le \frac{\log M}{h}+\log(16rh/D)\le kY/h+\log32.}                \tag{12}
$$
取 $h=1$ 得 (11) 首项。再取 $h=\lfloor kU/(2Y)\rfloor+1\le k$。左端至少为 $rU/2$，右端至多为 $2Y^2/U+\log32$，得到第二项。这一步对 $U$ 接近 $Y$ 或平移只有一个点的情况也成立。

## 7. 核验和下一处缺口

| 模块 | 本地 Lean 已核验范围 |
| --- | --- |
| [ProjectionCap](../LeanSmallProblems/Erdos677/ProjectionCap.lean) | 素数最高幂、命中、(5) 和有限层求和 (6) |
| [ParabolicWindow](../LeanSmallProblems/Erdos677/ParabolicWindow.lean) | 平方和、抛物线权重、行界 |
| [JointMoments](../LeanSmallProblems/Erdos677/JointMoments.lean) | 同一素数全族位置、(7)、(8)、任意对和总和方向 |
| [MomentGap](../LeanSmallProblems/Erdos677/MomentGap.lean) | 带缺额 (1)、均值、单向整除、逐对变半径和 (2) |
| [HitRecovery](../LeanSmallProblems/Erdos677/HitRecovery.lean) | 交换环内的差商、迭代误差、存在唯一性、比较及二阶式 |
| [TranslateSieve](../LeanSmallProblems/Erdos677/TranslateSieve.lean) | 分层精确方差、带额外项联合计数、平移差配对、最优取整的充分估计 |

六个模块共 45 条公开定理均只依赖 propext、Classical.choice、Quot.sound。没有调用原题占位。第 4 节球面模型、第 5 节从整数乘积到局部环的具体代入、第 6 节数论和行列式应用及完整 (11)、(12) 尚为纸笔证明。没有使用外部雅可比估计。

**复盘。** 逐对间距直接对应原题，但两段的指数已见于 González Mesa，且其显式常数更好。新的多段结果限制同一共同整数能同时出现在何处，无法把一对候选自动变成三段。单靠连续投影也遇到了第 4 节模型。下一步应直接对 $r=2$ 的真实周期系数检验局部恢复。具体问题是把 (10) 对每个位置恢复的余数与 $\tau_a P(a)=FM$ 给出的起点短区间交叉，证明至少一个素数、一个精度的可用位置集合为空，或证明各素数都不为空仍无法选出同一起点。由于真实解自动满足有限恢复，必须利用高度或位置之间的独立约束才能完成这一步。
