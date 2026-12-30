# Erdős 677　双侧平方能否给出统一矛盾

2026-12-30。承接[临界层配对](erdos677-critical-pairs.md)。[原题](https://www.erdosproblems.com/677)仍开放。记
$$
 P(T)=\prod_{i=1}^k(T+i),\quad M_x=\operatorname{lcm}_{1\le i\le k}(x+i),
 \quad f_x=P(x)/M_x,\quad L=M_0 .
$$
目标为排除 $0\le x,\ x+k\le y,\ k\ge1$ 的 $M_x=M_y$。本轮检验共用整数、最高素数幂的共同位置与两侧独有临界值平方，能否共同给出严格上界。先分清四类结论。

| 试验 | 保留的输入 | 结论与边界 |
|---|---|---|
| [真实窗口归一化与移动式](erdos677-critical-cost.md) | 保留原题全部假设，改变外部估计的坐标及临界值分组 | 省掉一个 $\log k$，但在 $H\le c k^2$ 的增长范围内，已用的数值约束有一套共同可行解。没有证明那里有真碰撞 |
| [有限精度](erdos677-joint-test.md) | 真连续、不交、任意有限最高位置与精度、两份完整平方 | 可由一个整数实现，但该整数过高，指定位置之外未覆盖全部素数 |
| 本页 §2 | 实际等差列、严格分离、共同最小公倍数、自然高度、两份完整平方 | 放宽两侧步长相同。得到任意固定素数幂步长比的无穷族，除回步长后重叠 |
| [分散的高层表](erdos677-dispersed.md) | 同值、真实损耗、同一自然高度、互素导数、全部高层的近均匀分配 | 放宽精确连续性。另一个版本保留全表同一个最短间距与双侧平方。两个版本的独有结论不能混用 |

## 1　先算这两份平方真正读出了什么

取任意真实窗口，甚至不要求同值。设 $P'=D_x E_x$ 是整式分解，$s_x=\deg E_x$，
$$
 R_x=\sum_i\frac{M_x}{x+i},\qquad
 U_x=\frac{|D_x(x)|}{\operatorname{cont}D_x(x+M_x T)}.
$$
这里 $U_x$ 是上轮导数因子，和带两个下标的格因子 $U_{ij}$ 有别。由[导数本原性](erdos677-transfer-boundary.md)及内容乘法性，
$$
 1\le R_x/U_x=\frac{|E_x(x)|}{\operatorname{cont}E_x(x+M_x T)}
 \le k(x+k)^{s_x}.
$$
最后一步因全部根位于 $(-k,-1)$，首项系数绝对值至多 $k$。另一侧任选分解。令
$$
 G=\gcd(M_x,M_y),\quad J=(M_x/G)(M_y/G).
$$
逐项夹住倒数便得
$$
 \boxed{\frac{G^2J}{(x+k)^{s_x+1}(y+k)^{s_y+1}}\le U_xU_y
 \le\frac{k^2G^2J}{(x+1)(y+1)}.}                                  \tag{1}
$$
两侧完整导数还有恒等式 $R_x R_y=G^2 J(\sum_i1/(x+i))(\sum_j1/(y+j))$。由此可见两边平方根的对数主项为什么与共同覆盖一起变大。固定 $M_xM_y$ 后仅在 $G,J$ 之间重分配没有作用。

**实际比例与损耗比例。** 分别取既约
$$
 B/A=P(y)/P(x),\qquad B_0/A_0=f_y/f_x.
$$
即使不同值，也恒有 $kA_0B_0\mid L$。由 $M_y/M_x=BA_0/(AB_0)$ 得
$$
 J=\frac{ABA_0B_0}{\gcd(A,A_0)^2\gcd(B,B_0)^2}.
$$
逐素数就是两比值赋值差的绝对值。若额外要求 $kAB\mid L$，则 $J\mid (L/k)^2$。因而所有 $p>k$ 的最高层自动相同，只剩 $p\le k$ 可能见证差别。不能由此忽略真实位置，尤其不能在 $p\le k$ 时把乘积比与损耗比混同。

**对严格上界的判定。** 当 $k\to\infty,\ H=\log(y+1),\ H/\log(2k)\to\infty$，在 $kAB\mid L$ 下 $x\asymp y$，两边 $\log M_i=kH+O(k\log(2k))$。对两侧独有临界点因子，[上轮配对定理](erdos677-critical-pairs.md)给 $s_x+s_y=o(k)$。于是仅这些输入就已经强迫
$$
 \log G\sim kH,\qquad \log(U_xU_y)\sim2kH .
$$
这对任何满足这些输入的序列成立，连 $J=1$ 都没用。故在此范围证明 $\log(U_xU_y)\le(2-\epsilon)kH$ 就已经排掉整个所用范围的高点序列，必须另有排空依据。仅凭上下两式不能逻辑上断言这一范围有点或无点。

## 2　保留实际等差结构的边界，任意固定素数幂步长比

固定 $c=p^a$，$p$ 素数、$a\ge1$。下述构造有无穷多个素数长度 $k$。相邻移动时对任意正整数 $r$ 有
$$
 M_{x+1}\mid M_xr\quad\Longleftrightarrow\quad x+k+1\mid Lr.           \tag{2}
$$
因为只新增一个端点，且 $\gcd(x+k+1,M_x)=\gcd(x+k+1,L)$，后者由各素数幂转到距离 $1,\ldots,k$ 得到。若旧端点 $x+1\mid L$，还有 $M_x\mid M_{x+1}$，故最小的 $r$ 正是倍率。

**选参。** 令 $w\to\infty,\ n_0=\prod_{q\le w,\ q\text{ 素}}q,\ u=\varphi(n_0)/n_0$。取
$$
 b=\left\lceil \sqrt{(\log n_0)(1+\log w+u\log n_0)}\right\rceil,\qquad
 n=p^{b-1}n_0,\quad N=n^n-1.
$$
由 Chebyshev 估计和 Euler 乘积，$u\to0,\ \log w=o(\log n_0)$，故 $b=o(\log n_0)$ 而 $1+\log w+u\log n_0=o(b)$。用 Bertrand 定理取素数
$$
 p^{bn-a}<k<2p^{bn-a}\le p^{bn-a+1}.
$$
因 $\varphi(n)/n=u$，充分大时 $(n+1)^{\varphi(n)}<k$，每个 $q\mid n,\ q\ne p$ 也有 $q^n<k$。由[分圆因子证明](../LeanSmallProblems/Erdos677/PowerNeighbors.lean)，$N\mid L/k$。这里 $n$ 无须无平方因子，旧证明只在处理 $n^n$ 时用了这个条件。现在 $n^n$ 仅在 $p$ 上超出 $L/k$ 恰好 $a$ 层。于是 $k(N+1)\mid Lr\Longleftrightarrow c\mid r$。

取 $y=kN,\ x=y-1$。由 (2) 得 $M_y=c M_x$，同时 $N P(y)=(N+1)P(x)$。两列
$$
 (y+1,\ldots,y+k),\qquad (c(x+1),\ldots,c(x+k))
$$
严格分离，因为 $y+k<c(x+1)$。最小公倍数相等，且 $H=\log(y+1)\sim n\log n$，$H/\log k\to\infty$。这个构造不保证超过[六频筛](erdos677-sums.md)对真问题已有的排除带。

**平方与分母。** 对放大侧用实际多项式 $P_c(T)=c^kP(T/c)$，在 $cx$ 取值。其余因子逐项不变，且
$$
 \frac{P_c(cx+cM_xT)}{P_c(cx)}=\frac{P(x+M_xT)}{P(x)}.
$$
两侧共同整数可取最简交叉乘积
$$
 z'=\frac{N+1}{g} P_c(cx)=\frac{c^kN}{g}P(y),\qquad
 g=\gcd(N+1,c^k).
$$
故 $\log z'\sim kH$。令 $V$ 为 $P$ 的临界值集。两组缩放后的临界值分别为 $(c^k/g)(N+1)V$ 和 $(c^k/g)NV$，因素数长度的倒数导数满足 Eisenstein 判据而不交，详见[单侧证明](erdos677-transfer-boundary.md)。按实际共同最小公倍数归一化后，$R_x,R_y$ 全部保留，平方乘积整除两组本原读数乘积且 $\log(R_xR_y)\sim2kH$。另由倒数和相减，
$$
 cR_x-R_y=\frac{cM_x}{kN(N+1)},\qquad \gcd(R_x,R_y)\mid cL.
$$
后式因为左边的公因数整除 $cM_x$，且 $R_x$ 与 $M_x/L$ 互素。

这是一对不同步长的实列。除回步长后有 $k-1$ 个原位重合，位置表高度集中。未放大时的乘积比预算也多用了 $p$ 的 $a$ 层，放大后的最简比例则含 $c^k/g$，不能冒充原题 $kAB\mid L$。为保留该预算和分散而改变精确步长，另见[分散构造 §4–6](erdos677-dispersed.md)。


## 3　回到同一张表，精确加法关系还有多少自由

给定各格两两互素的正整数 $U_{ij}$，$Q=\prod U_{ij}$。假定 $U_{ij}\mid d+j-i$。对满足 $U_{ij}\mid X_i,Y_j$ 的正整数列，取
$$
 e_i=X_i-i,\qquad e'_j=Y_j-d-j .
$$
则 $U_{ij}\mid e_i-e'_j$。这些是整数图上的广义样条条件。真正的起点要求全部 $2k$ 个标号相等。以下量化为什么只使用样条条件会遗漏信息。

对任意满足差整除的标号，若共有 $b\ge2$ 个不同值 $t_1<\cdots<t_b$，则
$$
 \prod_{e_i\ne e'_j}U_{ij}\mid \prod_{a<c}(t_c-t_a),\qquad
 t_b-t_1\ge \left(\prod_{e_i\ne e'_j}U_{ij}\right)^{1/\binom b2}.
$$
将每条边放到它的端点值对应的差上，用格间互素即得。两值时最小振幅恰为最小非平凡割上的边模数乘积，取割的一侧为零、另一侧为该乘积即可。

放开值的种类，则**每一张表**都有振幅至多 $2\lfloor Q^{1/(2k-1)}\rfloor$ 的非常值标号。固定第一个顶点为零，其余标号独立取 $0,\dots,\lfloor Q^{1/(2k-1)}\rfloor$。全体边差的剩余向量至多 $Q$ 种，两个不同输入同像，相减即得。若要求全部标号同一模 $L$ 剩余类，振幅上界只须再乘 $L$。因而只凭割很大就期待所有振幅远小于成员高度的标号皆常值，缺乏依据。这个鸽巢构造没有满足各端点的指定剩余类。

**差与绝对位置的分界。** 对每个标号向量有唯一 $\tau\bmod Q$，使 $\tau\equiv e_i\equiv e'_j\bmod U_{ij}$。它对标号是加法映射，由常值标号知满射。其核正好是各行列独立取相应行积、列积的倍数。取 $w=(i,d+j)$，真实位置关系强迫 $\tau(e)=-\tau(w)$。故样条保留整张表的差，丢掉了在指定的一个剩余类里取**常值短代表**的条件。即便已给 $d$，上面的鸽巢证明仍无法控制 $\tau$。

这也给出一个与原题精确相接的下一步。先按实际低层相位与行列因子给定候选成员 $X_i=h_i\prod_j U_{ij},\ Y_j=g_j\prod_i U_{ij}$，其中 $h_i,g_j$ 为与 $L$ 的公因数。给定 $d\ge k$，若能从这些数的独立约束证明
$$
 \max(e_i,e'_j)-\min(e_i,e'_j)\ge1
 \quad\text{（两次极值均跨全体顶点）},
$$
便得到不依赖筛选轮数的矛盾。此式本身仍是缺口。值得尝试的具体方法是用 $\tau(w)$ 的多个行列子积代表给出一个**严格的**起点下界，超过由 $f_x,M=LQ$ 给出的 $(f_xM)^{1/k}-1$，或者证明一个子代表根本不在
$$
 [(f_x M)^{1/k}-k,\ (f_x M)^{1/k}-1]
$$
内。实际碰撞的 $x$ 必在这里。不能只说区间很短。[整行拼接](erdos677-quota.md)已经表明逐行存在也可能恢复一个真点，缺的是某一行必然失败的独立理由。[最短间距模型](erdos677-dispersed.md)对使用太少格的版本给出障碍。此处没有把等价改写算作排除。

## 4　闭合性、外部输入与验证

* **已证明的方法边界。** [全部分组的相容证书 (8)](erdos677-critical-cost.md)表明，即使在所有分组上都扣除全部已知平方，通用移动式经文中直接换元及根基转移后的下界仍可满足。取 $k\to\infty,\ H/\log k\to\infty,\ H=o(k^2)$，差额至少为 $(1-o(1))\log M$。这是一组对数约束的可行性证书。其结论不适用于所有可能的数论方法。放宽连续性或放宽共同整数高度时则有上述实际整数模型。
* **使用外部结果。** [六频筛](erdos677-sums.md)利用解析数论输入排除低处，特别是增长反例必有 $H/\log k\to\infty$。外部[移动式](../formalizations/moving-binary-forms/MovingPolynomial.lean)结合双侧平方，在这类序列上给 $H\ll_\eta(1+C(d_F,\eta))k$，$d_F\le 2k-2$ 是所选全部独有临界值数，和间距 $d$ 不同。它并未给出低高度排除与高高度排除的交叠。按题面所述 Thue–Siegel 给固定长度的有限性，也没有给所有长度无解。
* **本轮未取得。** 没有新的真实反例排除区，没有统一严格上界、全局递降量或有效有限终点。若未来找到排除一切增长序列的定理，也还要处理遗留有限段。本轮降低直接换坐标和继续拆分临界值的优先级，保留真实单位步长、同一短起点与所有行积的联合问题。
* **复用与检索。** 对照[原题](https://www.erdosproblems.com/677)、本库[文献核对](erdos677-literature.md)、[Danesh–Bianchetti 的素数幂传递](https://doi.org/10.14445/22315373/IJMTT-V72I9P101)及 [Julsgaard 长度五、六的预印本](https://aixiv.online/pdf/2612.03214)。后者链接是 aiXiv，不能把相同编号移到 arXiv。Exa 本轮还检索了移动多项式、根基及判别式。[Entin 的多项式序列结果](https://arxiv.org/abs/2401.05184)处理给定不可约式一整段取值的最小公倍数及其根基，无法直接用于这里随长度变化、在一个点上同时求值的问题。未找到可直接填补上述缺口的定理，不作首创性断言。
* **形式化范围。** OpenAI Codex 自写 [DerivativeMass](../LeanSmallProblems/Erdos677/DerivativeMass.lean) 的 8 条声明核验 (1) 的自然数部分（以删去因子的界为输入）及整体缩放。[Stride](../LeanSmallProblems/Erdos677/Stride.lean) 的 4 条核验 (2)、倍率、单素数超额和给定有限参数条件时的分圆构造、分离及乘积等式。[PeakDerivative](../LeanSmallProblems/Erdos677/PeakDerivative.lean) 的 6 条和 [CriticalSeparation](../LeanSmallProblems/Erdos677/CriticalSeparation.lean) 的 6 条分别核验导数与四点交比的有限步骤。四模块及 [All](../LeanSmallProblems/Erdos677/All.lean) 的 MCP 均返回完整空诊断，客户端退出时另有事件循环关闭提示。独立 Lake 构建通过，24 条声明仅依赖标准公理。未改原题占位，未重新编译外部 ABC 包，未枚举候选。无穷族、实处和有限处判别式估计、分组相容性、跨位置联合构造及 §3 的样条论证为纸笔。
