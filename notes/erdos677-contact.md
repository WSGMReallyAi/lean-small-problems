# Erdős 677 从两个承载位置到任意真子集

2026-12-28。以下是原题的**部分结果**。全称命题仍然开放。这里对每个长度给出同一个证明和对该长度所有真实周期通用的界。没有得到与长度无关的绝对上界，也没有排除有限范围内的全部候选。

## 1. 直接作用于原题的结论

记 $m=n+d$，$k\ge1$，$n\ge0$，$d\ge k$，
$P(X)=\prod_{i=1}^k(X+i)$，$M_n=\operatorname{lcm}(n+1,\ldots,n+k)$，
$L=\operatorname{lcm}(1,\ldots,k)$，$h=1+k(k-1)/2$。设 $M_m=M_n$。
记 $\omega(u)$ 为不同素因子数。以下常数均先于起点和因子选择。

* [ContactTotal.locations](../LeanSmallProblems/Erdos677/ContactTotal.lean) 证明，对任意真子集 $S\subsetneq[k]$，取 $Q_S=\operatorname{lcm}_{i\in S}\gcd(d,n+i)$。若 $d\le Q_S r$，则 $d\le C_k r^h$。所有位置集共用一个常数，不要求素因子预先着色。空集的最小公倍数取一。
* 同文件的 factors、stop、failure、finite 证明，存在 $C'_k,H_k$，对每种分解 $d=ur$ 都有
$$
 \omega(u)<k\quad\Longrightarrow\quad d\le C'_k r^h,\qquad
 \omega(u)<k,\quad r^{2h}\le d\quad\Longrightarrow\quad m\le H_k .
$$
  不要求 $\gcd(u,r)=1$。超出该高度时对应分支至少有一行未通过[三项判据](erdos677-quotient.md)。取 $u=d$，得到每个固定 $k$ 下，$\omega(d)<k$ 的碰撞起点对构成有限集。
* [ContactMass.weighted](../LeanSmallProblems/Erdos677/ContactMass.lean) 对任意 $S\subseteq[k]^2$，任意非负整数权重和总次数 $D$，令
$$
 g_{ij}=\gcd(m+i,n+j),\qquad
 U_{ij}=g_{ij}/\gcd(g_{ij},L),\qquad N(k,D)=\sum_{b=0}^{k-1}\max(D+1-b,0).
$$
  则
$$
 \sum_{z\in S} e_z < N(k,D)
 \quad\Longrightarrow\quad
 \prod_{z\in S} U_z^{e_z} \le C(k,S,e,D)\,m^D .
$$
  常数可依赖于权重和次数。不能把它当成跨全部次数的同一常数。
* [ContactDense.uniform、dense](../LeanSmallProblems/Erdos677/ContactDense.lean) 证明，存在 $B_k$ 对所有格子同时有
$$
             m\le B_k\,U_{ij}^{h}.
$$
  超过门槛后全表 $U_{ij}>1$，且 $\omega(M_m)\ge k^2$。这是两两互素的约化因子，不能将其误读成每个格子都必须有大于 $k$ 的素数。小素数的高次幂也可能留下非平凡部分。

这几项均有 Lean 证明，没有引入曲线不可约性或外部高度定理。常数是存在性结果。[上一轮的两行界](erdos677-two-carriers.md)仍有独立用途，它对两个素数幂给出更直接的显式常数。

## 2. 把真实乘积方程的高阶信息用进同一组线性条件

设 $f_n=P(n)/M_n$，取 $A=f_n/\gcd(f_n,f_m)$、$B=f_m/\gcd(f_n,f_m)$。
由 [Period](../LeanSmallProblems/Erdos677/Period.lean) 和 [QuotientGap](../LeanSmallProblems/Erdos677/QuotientGap.lean) 知
$$
    A P(m)=B P(n),\qquad 0<A<B,\quad (A,B)=1,\quad B\mid L .
$$
上轮只保留位置处的模平方信息时，三个独立位置已能阻止小系数二次合并。本次把完整方程保留到每一步消去。

在任一格令 $a=-i,b=-j$，$P_i(X)=P(X)/(X+i)$，$V=B P_j(y)$，$U=A P_i(x)$。这里的 $U,V$ 是局部乘子，和 $U_{ij}$ 分开使用。曲线方程成为 $(x-a)U=(y-b)V$。任一整数多项式函数 $f$ 都能分解为
$$
 f=f(a,b)+(x-a)p+(y-b)q,\qquad
 V(f-f(a,b))=(x-a)(Vp+Uq).
$$
对每个基单项式分别取余式 $Vp+Uq$，反复进行。每阶记录一次基点取值，对最终主系数只需一条齐次整数线性方程。使前 $s$ 条全为零即有
$$
 (m+i)^s\mid V^sG(m,n).
$$
乘以 $U^s$ 并用曲线方程消去非零的 $V^s$，同一组方程还给出 $(n+j)^s\mid U^sG(m,n)$。

若 $q^s\mid v^s z$，除去 $q,v$ 的最大公因数后得到 $q^s\mid\gcd(q,v)^s z$。这里 $q=g_{ij}$，由 $n\equiv-j\bmod q$ 可把乘子换成固定权重 $B|P_j(-j)|$，另一侧同理。无需单位性假设。对角线上 $g_{ii}=\gcd(d,n+i)$，两方向再以 $\gcd(A,B)=1$ 合并，剩下 $|P_i(-i)|$。令 $W$ 为所有这些整数的最小公倍数。统一阶数时直接得到 $Q_S^h\mid W^h G(m,n)$。

[Contact](../LeanSmallProblems/Erdos677/Contact.lean) 的 step、rows 和 [ContactCell](../LeanSmallProblems/Erdos677/ContactCell.lean) 的 strip、both 给出了上述推导。[ContactMatrix](../LeanSmallProblems/Erdos677/ContactMatrix.lean) 的 simultaneous、diagonal 复用 [Kernel.integer_kernel](../LeanSmallProblems/Erdos677/Kernel.lean)，从 $x^a y^b$、$b<w$、$a+b\le D$ 这 $N(w,D)$ 个单项式构造同一个非零 $G$。起点在选定多项式之后才量化。

当 $w=k,D=h-1$ 时 $N(k,D)>(k-1)h$。所以可以一次覆盖全部真子集中的任一个。[ContactCover](../LeanSmallProblems/Erdos677/ContactCover.lean) 把该计数和最小公倍数合并。[ContactStop](../LeanSmallProblems/Erdos677/ContactStop.lean) 的 alternative、uniform 还给出独立的结式判据。其 uniform 显式要求不可约性，以下证明绕过了这条依赖。

## 3. 非零多项式在候选点取零时怎么办

### 3.1 方向次数足够

用 $u=1/m,t=n/m$，在 $[0,1]^2$ 上考察闭集。令 $D'$ 为 $G$ 的实际总次数，$u^{D'}G(1/u,t/u)$ 是多项式，在 $u=0$ 给出非零的 $Q(t)$，$\deg Q\le\deg_y G$。同样处理乘积方程，在边界得到 $A=B t^k$。

若 $Q(t)=0$，令 $e=[\mathbb Q(t):\mathbb Q]$。对 $t$ 及其逆取范数和素数赋值，由 [PeakPower.orders](../LeanSmallProblems/Erdos677/PeakPower.lean) 得
$$
        k\mid e\,(v_p(B)-v_p(A)) \qquad(\text{所有素数 }p).
$$
如果每个 $1\le e<w$ 都被某个素数否决，称这对系数通过宽度 $w$ 的次数检验。此时 $\deg_y G<w$ 排除闭集与 $u=0$ 相交，紧性给出全部公共零点的统一高度界。见 [ContactTop](../LeanSmallProblems/Erdos677/ContactTop.lean) 与 [ContactInfinity](../LeanSmallProblems/Erdos677/ContactInfinity.lean)。用到紧性的是倒数坐标中的实闭集，没有让 $k$ 随极限变化。

[ContactWidth](../LeanSmallProblems/Erdos677/ContactWidth.lean) 与 [ContactFactors](../LeanSmallProblems/Erdos677/ContactFactors.lean) 还给出只看指数大小的快速版本。只需 $(w-1)\lfloor\log_2 k\rfloor<k$，或 $k$ 为素数且 $w=k$。最终定理无需这些限制。

### 3.2 宽度 k 的检验失败时，整个周期比的高度有界

若有 $1\le e<k$ 通过全部整除，取 $s=k/\gcd(k,e)>1$。互素性给出
$A=a^s,B=b^s,k=\ell s$，其中 $0<a<b$。

[RootApprox](../LeanSmallProblems/Erdos677/RootApprox.lean) 用整数运算构造次数 $\ell$ 的多项式 $Q$。记 $c=\operatorname{lc}(Q)$，则
$$
  R=c^sP-Q^s\ne0,\quad r=\deg R<\ell(s-1)=N.
$$
从 $Q=X^\ell$ 开始，初始余式次数小于 $k$。若 $r\ge N$，置 $v=s c^{s-1}$，把 $Q$ 换成
$$
           vQ+\operatorname{lc}(R) X^{r-N}.
$$
新余式中 $v^sR$ 的首项被幂差精确抵消，次数严格下降。又因 $P$ 在 $-1$ 处有单根，余式不可能恒为零。这个递降只负责辅助多项式的构造。

为说明为什么小余式足够，令 $z=aQ(m)-bQ(n)\in\mathbb Z$。设
$Q^*(u,t)=u^\ell Q(t/u)$，$R^*(u,t)=u^rR(t/u)$，
$x=a Q^*(u,1)$，$y=b Q^*(u,t)$，并令
$$
 F=\sum_{i=0}^{s-1} x^i y^{s-1-i},\qquad
 S=b^sR^*(u,t)-a^sR^*(u,1).
$$
因 $a^sP(m)=b^sP(n)$，得 $m^N F z=m^r S$。$z=0$ 时 $S=0$，$z\ne0$ 时 $|F|\le |u^{N-r} S|$。两种可能同时被一个闭条件覆盖，
$$
                S\max\{|F|-|u^{N-r}S|,0\}=0.
$$
在 $u=0$ 的非负方向，$t^k=(a/b)^s$ 给出 $0<t<1$，$a=bt^\ell$，故 $x=y=ac\ne0$，
$F=s(ac)^{s-1}\ne0$。同时
$S=\operatorname{lc}(R)b^s(t^r-t^k)\ne0$，矛盾。因此该分支所有整数解高度有界，无需对 $d$ 的素因子数加任何限制。

见 [RootChart](../LeanSmallProblems/Erdos677/RootChart.lean)、[RootRunge.bounded](../LeanSmallProblems/Erdos677/RootRunge.lean) 和 [RootSplit.beyond](../LeanSmallProblems/Erdos677/RootSplit.lean)。对 $k$ 固定时，仅有有限多个 $0<A<B\le L$，所以能先统一取界。证明没有枚举周期或高度。

## 4. 合并回间距与全表

对于对角线覆盖，若 $G(m,n)\ne0$，有
$$
 Q_S^h\le W^h |G(m,n)|\le W^h\|G\|_1 m^{h-1}.
$$
[Recurrence.height_gap](../LeanSmallProblems/Erdos677/Strip.lean) 给出 $m+n+k+1\le2Lkd$。代入 $d\le Q_S r$ 后约去正数 $d^{h-1}$，即得第一节的位置结论。$G(m,n)=0$ 时用第三节的高度界，并用 $r\ge1$。这些界只需在固定 $k$ 的有限个系数和位置集上取最大值。

任给 $u\mid d$，对 $x=\gcd(u,M_n)$ 用 [Factors.pack](../LeanSmallProblems/Erdos677/Capacity.lean)，把每一个完整素数幂集中到某个位置，得 $x\mid Q_S$ 且 $|S|\le\omega(u)$。写 $D_0=\gcd(d,M_n)$，由 [Diagonal.compare](../LeanSmallProblems/Erdos677/Diagonal.lean) 有 $d/D_0\mid B-A$。又 $u\mid D_0(d/D_0)$ 推出 $u\mid\gcd(u,D_0)(d/D_0)$，故
$$
            u\mid Q_S(B-A),\qquad d=ur\le Q_S Lr .
$$
这解释了不必假设 $u,r$ 互素的原因。若 $r^{2h}\le d$，平方后直接有 $d\le (C'_k)^2$。再用 height_gap 即得 $m$ 的统一上界。

对于任意格族，取 $w=k$。各格固定乘子都可整除 $BW$，所以一个公共整数 $(BW)^{\max e_z}G(m,n)$ 同时被 $g_z^{e_z}$ 整除。约化后 $U_z$ 两两互素，直接合并为加权乘积整除。有限高度分支以 $U_{ij}\le m+k$ 处理，得到第一节的加权幂界。

指定格 $(i,j)$，令 $S=\{(i,b): b\ne j\}$，全取 $e_z=h,D=h-1$。由 [Height.edges](../LeanSmallProblems/Erdos677/Leading.lean) 有精确等式
$$
 m+i=\ell_i\prod_{b=1}^kU_{ib},\qquad \ell_i=\gcd(m+i,L).
$$
于是 $m^h\le L^h U_{ij}^h C m^{h-1}$。约去 $m^{h-1}$ 并对有限个格子取最大值即得统一结论。用 [Ray.split_card_le](../LeanSmallProblems/Erdos677/RaySplitMass.lean) 给每个非平凡格子选不同的素因子。

## 5. 收缩在哪里停下

### 全部 k 个位置的等阶要求

[ContactBarrier.lift、rigidity](../LeanSmallProblems/Erdos677/ContactBarrier.lean) 给出比方程数比较更强的障碍。任取整环 $K$，有限集 $S\subset K$，以及任意截断弧 $t_a(X)\in K[X]$ 满足 $t_a(0)=a$。若 $G\in K[X][Y]$ 的 $Y$ 次数小于 $|S|$，且
$$
          X^h\mid G(X,t_a(X))\quad(a\in S),
$$
则 $X^h$ 整除 $G$ 的每个系数。若这些系数的 $X$ 次数都小于 $h$，只能有 $G=0$。证明将 $X$ 置零后用根数上界，再除一次 $X$，归纳到 $h$。

**纸笔接回原题。** 对 $A P(Y+X)-B P(Y)$，在 $X=0,Y=-i$ 的 $Y$ 偏导为 $(A-B)P'(-i)\ne0$，故可在 $\mathbb Q$ 上逐阶唯一求出这些弧的截断。用曲线方程约去 $Y^k$ 不会增加总次数。要求低于 $h$ 次的辅助式在所有 $k$ 条弧上同时达到 $h$ 阶，只能得到曲线方程的倍数。固定一整行时也可取 $X=m+i$、$Y=n$，这时用 $-BP'(-j)\ne0$。这里讨论的是在各条弧上恒成立的消失条件，单个真实整数点上的偶然整除没有被排除。截断弧的存在与上述代入说明没有另行形式化。

### 让所有权重和次数同时变化

[ContactModel](../LeanSmallProblems/Erdos677/ContactModel.lean) 实际构造了一个检验信息损失的族。任意有限指标数 $N$，令 $J=\operatorname{lcm}(1,\ldots,N)$，$H$ 任意，
$$
        u_i=1+J(H+i)\ (0\le i<N),\qquad T=1+J(H+N).
$$
这些整数两两互素，因为公因子既与 $J$ 互素又整除 $J(j-i)$，而 $j-i\mid J$。全部落在 $[T-JN,T]$，且均大于 $H$。取 $N=k^2$，任意摆成一张表，令模型高度 $m_*=T^k$。由
$$
       \sum e_z<N(k,D)\le kD+1
$$
可知**同一张表**对全部允许的 $D,S,e$ 同时满足 $\prod u_z^{e_z}\le m_*^D$，甚至常数都取一。因而仅把上界不断叠加，再加上两两互素性，也不足以排除高处模型。这个族没有给出原题反例。

### 真实的连续两行已经能否定这个模型

[ContactSpread](../LeanSmallProblems/Erdos677/ContactSpread.lean) 的 adjacent、spread、width 量化了刚才丢掉的信息。若 $k\ge2$ 且真实碰撞的所有 $U_{ij}\in[T,V]$，则
$$
             T^k\le L(V^k-T^k)+1 .
$$
第一、第二行的 $\ell_1,\ell_2$ 中恰有一个为偶数。把较大的记为 $b$、较小的记为 $a$。由两行积补回 $\ell_i$ 后相差一，得 $(a+1)T^k\le bT^k\le a V^k+1$。若 $V=T+D$，还有
$$
             T\le L kD(1+D)^k+1 .
$$
因此模型的固定加法宽度 $D=JN$ 在足够高处不可能对应真实区间。这里精确用到的联合约束是小因子与整数行积之间的匹配。一般反例仍可让各格相差一个固定倍数。对数尺度趋于均分也允许这种差异。

**后续优先问题。** 不宜继续沿全表加权上界或全位置等阶插值重复加阶。可检验是否能利用行列间同一组单位与余因子，从 $m+i=\ell_i\prod_b U_{ib}$ 和 $n+j=\ell'_j\prod_a U_{aj}$ 同时推出足够窄的实际比例区间，或由两侧不同的小因子推出互相冲突的比例。在高处，若能对最大最小比给出严格小于 $(1+1/L)^{1/k}$ 的固定上界，就能结合 spread 排除此分支。现有加权估计没有给出这个上界，且有限高度也还要另行排除。不能据此判断已经接近完整解。

## 6. 复用、比较与核验范围

* [既有查重记录 §2](erdos677-literature.md) 核对过 Kapre [命题 5](https://hexagonmath.org/2612.05245) 在满次数条件下的逐格幂界，指数也是 $1+k(k-1)/2$。原文完整素数幂分配与这里的 $U_{ij}$ 之间可由 [Transport](../LeanSmallProblems/Erdos677/Transport.lean) 比较。此次用两条内部证明覆盖全部实际周期，未把文献的次数假设直接删除。原文有效常数另有价值。
* [任意因子笔记](erdos677-factors.md) 和 [能量估计](erdos677-energy.md) 已经有真子集思路和纸笔的渐近分布结果。本次解决的是联合整数构造、低次方向及真实候选的 Lean 对接。取根多项式部分是经典 Runge 型方法，不据此主张首创。通过 alphaXiv 另查题号、等比例连续乘积、Runge 和加权消失阶，返回的固定长度结果与上述本库对照有重合，未用检索摘要充当定理或最新状态证明。
* [ContactStop.uniform](../LeanSmallProblems/Erdos677/ContactStop.lean) 保留了条件性结式路线，主结果没有调用它。主链用到了同文件的基础不等式 cancel。此前 [Grid](../LeanSmallProblems/Erdos677/Grid.lean) 尚缺的完整不可约性形式化不再是这里的依赖。
* 本轮新增 19 个模块、92 项定理及引理。由 Lake 编译 [All](../LeanSmallProblems/Erdos677/All.lean)，逐项查看公理，并用 Lean MCP 的 lean_diagnostic_messages 检查全部新增模块和汇总入口。新增证明只用标准公理范围，原题 [erdos_677](../LeanSmallProblems/Erdos677.lean) 的占位仍在。诊断返回后 MCP 进程清理时报告过事件循环关闭。没有枚举候选，没有运行独立代理复核。
