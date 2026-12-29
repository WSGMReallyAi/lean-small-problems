# 677 的最小传递模数、共同整数的取值和真实覆盖

2026-12-29。接[多层消去](erdos677-fold.md)、[固定整张公因数表](erdos677-pascal.md)和[带权平方](erdos677-square-weights.md)。用户转来《给677研究者_权重平方与传递精度》。第 7 份给出大奇素数的逐行传递门槛。沿着它可以对所有素数求出整张表的最小模数，也能精确算出真实起点上最大公因数的取值范围。有限名单上的精度问题到此有终止证明。**[原始 677](https://www.erdosproblems.com/677) 仍未解决。**

## 1. 两份反馈的重合范围

* 第 6 份与先前单发的《06 给 677 研究者　带权平方先排哪一支》逐段比对，数学推导和反向构造沿用旧文。新增的是第 4 节内两段复算说明。来稿报告在 $4\le k\le16,\ b\le400$ 的样本中，保留原有覆盖与正差的 4,428 对，由尾部三块排除 3 对，移动二项和四项后共排除 11 对。移动块时仍用旧的末四项判定覆盖与正差。两个新例的补集都是两端，分别有 $(44\cdot49/24)/(50\cdot55/60)=49/25$ 和 $(76\cdot81/24)/(95\cdot100/120)=81/25$。未重跑样本统计。[原笔记第 4 节](erdos677-square-weights.md)已给出长六、任意高、真实前缀覆盖和正差成立却所有补集权重均非平方的族，故移动检验有实例收益，无法单独闭合。
* 第 7 份新提出从失配位置计算必需精度、比较名单大小与模数大小。旧工作有低位提升和联合实现。来稿的第一处失配门槛补上了大奇素数的高位部分。例中 $k=6,d=12,x=25143$，$x=87\cdot17^2$，$x+17=1480\cdot17$ 且 $17\nmid1480$。原来只传 $17$ 不够。$36091-x=4\cdot2737$，这个新代表在 $7,17,23$ 都匹配。若名单可改，$13\mid x+12$ 而早段没有 13 的倍数，故 $2737\cdot13<2737\cdot17$。这里仅核对给定例子的算术，前缀全局最优值和周期表未重算。

记 $k\ge1,\ a\ge0,\ b=a+d,\ d\ge k$。来稿首项 $x=a+1$，代码的起点是 $a$，平移一位不影响同余关系。写
$$
 A=M(a,k)=\operatorname{lcm}(a+1,\ldots,a+k),\quad B=M(b,k),\quad
 G=\gcd(A,B),\qquad C=M(d-k,2k-1)=\operatorname{lcm}_{|t|<k}(d+t).
$$
另记 $L_k=M(0,k)$，$P(a)=\prod_{i=1}^k(a+i)$，$f_a=P(a)/A$，$f_b=P(b)/B$。$C$ 只用到间距和长度。每个整除 $G$ 的素数幂同时整除两项，必整除这两项的正差。因此
$$
 L_k\mid G\mid C. \tag{1}
$$
下文的 $A,B$ 表示两段的最小公倍数，与早期笔记中同字母的周期系数分开。

## 2. 单行精度和整张表精度

给定有限素数集 $\Sigma$ 和正整数 $M$。甲可留任意起点集 $T$，乙只要求在 $\Sigma$ 上两段最高指数相等，允许任意高度下界 $H$，没有高度上界。记
$$
 \mathcal P_M(a)\ \Longleftrightarrow\
 \exists y\ge H,\quad y\equiv a\pmod M,\quad
 v_p(M(y,k))=v_p(M(y+d,k))\quad(p\in\Sigma).
$$
乙使用同一个 $y$。两张余数表不交恰当每个 $a\in T$ 都不满足 $\mathcal P_M(a)$。为避免混淆，记 $h=v_p(A), h'=v_p(B), E=\lfloor\log_p k\rfloor, e=v_p(M), Q=p^{E+1}$。

### 2.1 一个素数能否延伸

在 $p^e$ 同余类中能找到一个匹配起点，当且仅当下表的相应条件成立。

| 位置 | 条件 |
| --- | --- |
| $e>E$ | $\min(h,e+\mathbf1_{p=2})=\min(h',e+\mathbf1_{p=2})$ |
| $e\le E$，奇素数 | 令 $q=p^e$。两段的 $q$ 倍数个数相等，或 $2\lfloor\min(k,d\bmod Q,Q-k,Q-(d\bmod Q))/q\rfloor+1\ne Q/q$ |
| $e\le E$，$p=2$ | 取 $s=\operatorname{dist}(d,2Q\mathbb Z)$。若 $d\equiv s\bmod 2Q$，令 $z=a$，否则 $z=b$。要求 $\lfloor(z+k)/p^e\rfloor\ne\lfloor(z+s)/p^e\rfloor$ |

低位证明见[多层消去第 2 节](erdos677-fold.md)。高位时每段至多一个命中。若两边都命中，奇素数只需让下一位避开两个禁用值。对二进制，改变下一位将两边的继续命中指示量同时取反。若原来只有一边继续，则永远失配。若两边都继续，改变下一位便同时停止。已有 $e$ 位因此可以判定第 $e+1$ 层的指示量是否相等。例 $k=1,d=2,a=1$ 的两项为 2、4，传 2 即能判定失配。低位也不能随意套用大素数规则，$k=d=4,a=2,p=3$ 的两段为 $3,\ldots,6$ 与 $7,\ldots,10$，只传 3 就已不能延伸，按第一处失配会要求 9。

对每个允许的局部代表，保留至共同指数的下一位并保留已传的位。连同名单外 $M$ 的分量，用中国剩余定理一次得到任意高的 $y$。因此 $\mathcal P_M(a)$ 恰等于所有局部可延伸性的合取。若 $p>k$ 为奇素数，$e=0$ 时总有延伸，统一恢复来稿的单行排除条件
$$
 h\ne h',\qquad p^{1+\min(h,h')}\mid M.
$$
Lean 见 [RelayHigh.local_iff](../LeanSmallProblems/Erdos677/RelayHigh.lean) 和 [RelayMod.joint、universal、separate](../LeanSmallProblems/Erdos677/RelayMod.lean)。乙另有跨素数条件或高度上界时不能直接使用充分性。

### 2.2 精确的整表最小模数

令 $v=v_p(C)$。由 (1)，任何失配在 $e=v+1$ 时必被查出。可延伸性随 $e$ 增大而单调收缩，故失配有最早的失败层，允许为零。对任何 $T$，甚至无限 $T$，把 $M$ 换为
$$
 \gcd\Big(M,\prod_{p\in\Sigma}p^{v_p(C)+1}\Big)
$$
不改变结果。见 [RelayDepth.threshold、finite_precision](../LeanSmallProblems/Erdos677/RelayDepth.lean)。

**整表定理。** 若某个素数根本没有匹配起点，则所有模数都精确，最小为 1。否则，所有起点 $a$ 都满足“$\mathcal P_M(a)$ 等价于 $a$ 自身在名单上全部匹配”的充要条件是
$$
 M_*=\prod_{p\in\Sigma}p^{\,v_p(C)+1-\mathbf1_{p=2}}\ \mid\ M . \tag{2}
$$
这是整表恒等所需的最小模数。若只想排除某个 $T$，各行可以使用不同的素数，所需模数可能更小。存在匹配的假设对奇素数自动满足。含 2 时，令 $Q=2^{\lfloor\log_2 k\rfloor+1}$，唯一障碍是 $d\equiv\pm k\bmod 2Q$，见 [ShiftChoice.iff_good](../LeanSmallProblems/Erdos677/ShiftChoice.lean)。

**证明。** 先求真实匹配起点的最高共同指数 $h_*$。 奇素数有 $h_*\le v$。二进制若恰在 $h$ 层同时停止，把两段一起加上 $2^h$，两边都有 $2^{h+1}$ 的倍数，故 $h<v$。相同事实也可从两个奇单位的差看出。

设目标 $j=v-\mathbf1_{p=2}$。若 $p^j\le k$，任何匹配都已达到上界。否则对奇素数，找一个被 $p^j$ 整除的跨段距离，把相应两项同时移到 $p^j$ 的倍数，再避开下一位。对 2，先让相应两项同时被 $2^{j+1}$ 整除，再加 $2^j$。因 $2^j>k$，两段都恰在 $j$ 停下。故 $h_*=j$。不同素数的这些最大值可由同一对区间同时实现，起点可任意高。

知道 $h_*+1$ 层时，任一匹配代表的两指数都由同余类固定。反方向，取一个共同指数恰为 $h_*$ 的起点 $m$，早段有一项 $u=m+i$ 被 $p^{h_*}$ 整除。把起点改为 $m+(p-1)u$，该项变为 $pu$，超过一切匹配能达到的高度。这两个起点到 $h_*$ 层都同余。保持新起点到 $h_*+1$ 层的同余，同时在其他素数选匹配类，即得到任意高的失配起点，仍能投影至一个匹配代表。缺少 (2) 中任何一位都会有这种误判。

见 [RelayPeak.binary、attain、exceed](../LeanSmallProblems/Erdos677/RelayPeak.lean) 与 [RelayExact.maxima、false_hit、least](../LeanSmallProblems/Erdos677/RelayExact.lean)。这里的通用原则是用匹配解中每个坐标能达到的最大值决定所需精度，再证明在其最后一层同余类内可严格升高一个坐标。仅有坐标上界不能推出最优性。

## 3. 指定共同整数和任意有限匹配名单

**取值定理（Lean）。** 固定 $k,d$，给定正整数 $g$、有限素数集 $\Sigma$ 和任意下界 $H$。存在 $a\ge H$ 使 $G=g$ 且 $v_p(A)=v_p(B)$ 对每个 $p\in\Sigma$ 成立，当且仅当

1. $L_k\mid g\mid C$。
2. 若 $2\in\Sigma$，则 $v_2(g)<v_2(C)$。
3. 每个 $p\in\Sigma$，当 $v_p(g)=E=\lfloor\log_p k\rfloor$ 时，令 $Q=p^{E+1}$，必须有
$$
 (d\bmod Q)+k<Q\qquad\text{或}\qquad k<d\bmod Q . \tag{3}
$$

任意可行的 $g$ 还可以同时做到 $\gcd(A,C)=g$。特别地，$\Sigma=\varnothing$ 时 **$G$ 取遍整除区间 $[L_k,C]$**，端点之间按整除排列。若在 $C$ 的所有素因子处匹配且另要求 2 匹配，只要可行，最大值就是 $C/2$。取下端点时，必须把每个受检且不满足 (3) 的 $p$ 在 $L_k$ 上多乘一次。过了上端点则无解。这里描述的是可选 $G$，没有要求 $A=B=G$。

**证明。** 对 $p$ 记 $j=v_p(g)$。当 $j=E$ 时，两段均命中 $p^E$。若要匹配，二者都要避开 $Q$，即 $a\bmod Q,(a+d)\bmod Q$ 都在 $[0,Q-k)$ 中。两个空隙相交恰为 (3)。充分时可取 $a=0$ 或 $Q-(d\bmod Q)$。若不要求匹配，只需第一段避开 $Q$，取 $a=0$ 即可。

当 $j>E$ 时，奇素数用 §2 的对齐和避位方法，二进制匹配则用条件 2 让两边先同时命中 $2^{j+1}$ 再同时降一层。不要求二进制匹配时，只用 $2^j\mid C$ 对齐，若早段继续命中，平移 $2^j$ 使早段停止，晚段仍至少命中 $2^j$。以上每种构造都使早段指数恰为 $j$，晚段不低于 $j$。

在 $\Sigma\cup\{p:p\mid C\}$ 上保持各自到第 $j+1$ 层的结果，联合实现。名单外的新共同素数已被 (1) 排除。因此确有 $G=\gcd(A,C)=g$。见 [RelaySpectrum.gaps、need、place](../LeanSmallProblems/Erdos677/RelaySpectrum.lean) 和 [RelayRange.realize、spectrum、interval](../LeanSmallProblems/Erdos677/RelayRange.lean)。

这说明固定 $d$ 时，单靠共同整数本身和任意有限个指数匹配，不会迫使起点有上界。即使每次加大名单都得到解，起点也可能随名单逃向无穷。不能把这个结论的量词换成存在同一对有限起点通过所有素数。

## 4. 从投影回到同一对真实区间

以下均为 Lean 结论。沿用[一步乘积检验](erdos677-square-weights.md)的精确形式
$$
 f_a P(b)\le f_b P(a)<f_a P(b+1)
 \quad\Longleftrightarrow\quad B\le A,\quad (b+1)A<(b+1+k)B. \tag{4}
$$
固定 $M>0$。当 $\Sigma$ 含 $M$ 所有素因子时，$\mathcal P_M(a)$ 推出
$$
 \gcd(A,M)=\gcd(B,M)=D.
$$
这是把每个指数截到 $v_p(M)$ 后的等式，允许代表 $y$ 与 $a$ 不同。在 (4) 下，若
$$
 kA\le (b+1+k)D\qquad\text{或}\qquad kB\le(b+1)D, \tag{5}
$$
就必有 $A=B$。否则 $B+D\le A$，代入 (4) 使 (5) 两项都严格失败。

现取 $M=C,\ D=\gcd(A,C)$。只看早段和间距就能计算 $D$。对任意 $H$ 有两个精确判据
$$
\begin{aligned}
 A=B \ \Longleftrightarrow\ &
 \text{(4)},\quad kA\le(b+1+k)D,\quad
 \mathcal P_C(a)\ \text{在 }\Sigma=\{p:p\mid C\}\text{ 上成立},\\
 A=B \ \Longleftrightarrow\ &
 \text{(4)},\quad kA\le(b+1+k)D,\quad
 \forall\,0\le j\le k-2,\quad
 \begin{cases}
 \gcd(D,b-j)\mid L_{k+j},\\
 \gcd(D,b+k+1+j)\mid L_{k+j}.
 \end{cases} \tag{6}
\end{aligned}
$$
若 $k=1$，末尾条件为空。两个判据的正向由 $A=B$ 时 $D=A$ 及 §2 的延伸得到。

第二个判据的关键是，任意 $D\mid A,C$ 时，外侧两组条件恰好等价于 $D\mid B$。必要性来自外侧点与任一晚段项的距离至多为 $k+j$。反过来，令素数幂 $q\mid D$。有 $q\mid a+i$ 和 $q\mid d+t$，其中 $1\le i\le k,\ |t|<k$。相加得到 $q$ 在 $[b+2-k,b+2k-1]$ 有倍数。若 $q\le k$ 或倍数已在晚段，立即成立。若它在第 $j$ 个外侧点，条件给出 $k<q\le k+j$，沿内侧走一步 $q$ 就进入晚段。见 [RelayBridge.recover、cross_iff](../LeanSmallProblems/Erdos677/RelayBridge.lean) 和 [RelayFlank.transfer、test](../LeanSmallProblems/Erdos677/RelayFlank.lean)。

**精度和大小是两件事。** (2) 对给定名单恢复每个素数的真实匹配。式 (6) 允许只传 $C$，在大小条件帮助下就能恢复整段相等。若只证实 $C$ 的素因子全部匹配，无法推出 (5)。下一节给出满足严格一步检验的反向构造。

## 5. 哪些随区间变化的素数名单仍然不够

本节是**纸笔定理**。有限多项式避根和独有素数对全部权重的作用已分别在 Lean 验证。无穷构造、近似和它们与有限引理的连接尚未形式化。此处间距随起点变化。§5.1–5.4 说明仅检查整批素数仍然可能漏掉什么，§5.5 则说明保留全表后还能把乘积误差压到什么尺度。

### 5.1 声明与边界

对每个固定 $k\ge4$，预先任取有限族非零整系数多项式 $H(X,Y)$，满足
$$
 H(-i,Y)\ne0,\qquad H(X,-i)\ne0\qquad (1\le i\le k) \tag{7}
$$
这里每个限制多项式都**不是零多项式**，允许在某些点取零。等价地，$H$ 没有 $X+i$ 或 $Y+i$ 作因子。可以乘入非零常数，也可以包含所有 $Y-X+t,\ |t|<k$、任意正反中心线性式（满足 (7) 时），也允许 $rP(X)-P(Y)$（下文 $r$ 为素数）。检验方式为取出这些值的素因子，然后查两段最高指数是否相等。没有允许从多项式值作任意运算后再任取素数。

取素数 $k/2<r<k$，存在性见 [PascalTwo.large_prime](../LeanSmallProblems/Erdos677/PascalTwo.lean)。固定任意 $L_k\mid g$，任意 $0\le\eta<1$。存在任意高的真实不交区间，同时满足以下五项。

1. $f_b=r f_a$，$G=\gcd(A,C)=\gcd(B,C)=g$。
2. $1<A/B<1+k/(b+1)$，且沿这列区间有 $(b+1)(A/B-1)/k\to\eta$。
3. 对每个 $p\le\log(b+k)/8$，以及每个整除任一 $H(a,b)$ 或 $C$ 的素数，都有 $v_p(A)=v_p(B)=v_p(g)$。所有 $H(a,b)$ 非零。对数为自然对数。
4. 每段每个位置各有一枚不同的素数，在该项中恰出现一次，在其余 $2k-1$ 项中都不出现。任意非空位置子集的对应乘积比非平方。任意删项的补集权重比均非平方，含空补集。
5. §4 的两组外侧条件全部成立。任取传递精度、任意乙方起点下界，在第 3 项的整个有限名单上，投影都通过。但 (5) 两种大小门槛都失败。

这里第 3 项只规定名单上应等于 $v_p(g)$，并不要求名单外的两指数相等。第 4 项使所有逐项覆盖都失败，三块权重的联合平方类也能识别整段不等。这些样本不会通过以前的真实前缀覆盖要求。第 4 项与之前有覆盖但没有一步逼近的长六族不能拼成一份证据。

### 5.2 给定小素数和独有素数

记 $F$ 为全部 $H$ 及所有 $Y-X+t$ 的乘积。由 (7)，
$$
 U_i(Y)=F(-i,Y),\qquad V_i(X)=F(X,-i)
$$
非零。令 $m\ge1$ 为它们次数的共同上界，$R=2km$。记 $\lambda=r^{1/k},\ \mu=(k+1)/2,\ c=(\lambda-1)\mu$。$\lambda$ 无理，取互素正整数 $P,Q$，$Q\to\infty$，满足 $|\lambda-P/Q|<1/Q^2$。这里 $P$ 无自变量时指有理逼近的分子。令 $T=\lfloor(\log Q)/4\rfloor$，只取充分大的 $Q$。

对 $p\le T$ 令 $E=\lfloor\log_p k\rfloor,\ e=v_p(g)\ge E$。当 $p\ne r$ 时，指定
$$
 a\equiv b\equiv p^e-p^E\pmod{p^{e+1}} .
$$
在这个代表处，区间含 $p^e$，末项严格小于 $p^{e+1}$。这是因为 $e=E$ 时 $k<p^{E+1}$，$e>E$ 时 $k<p^e$。特别地 $p>k$ 且 $p\nmid g$ 时，两段都避开 $p$。当 $p=r$ 时，$E=1$，指定
$$
 a\equiv r^e-r,\qquad b\equiv r^e-1\pmod{r^{e+1}} .
$$
早段有一项 $r$ 的倍数，晚段有两项，对应于 $r^e$ 和 $r^e+r$。后一项在 $r$ 处指数恰为 1，因为 $r$ 为奇素数。两段最高指数均为 $e$，晚段损耗在该素数多出一层。其他素数的损耗相同，超过 $k$ 的素数不产生损耗。因此 $f_b=r f_a$。当 $p\le T$ 时实际采用模数 $p^{\max(e+1,\lfloor\log_p T\rfloor)}$ 并任选提升。

另取 $2k$ 枚不同素数 $\ell>T$，各为 $O_k(T)$，反复用 Bertrand 定理即可。给早段位置 $i$ 指定 $a+i\equiv\ell\bmod\ell^2$。另选 $b\bmod\ell$，避开 $-1,\ldots,-k$ 和 $U_i$ 的根。因 $\ell$ 足够大，$U_i$ 模 $\ell$ 非零，至多排除 $k+m$ 个值。于是 $\ell$ 恰属于该项，且不整除 $F(a,b)$。晚段位置同理，用 $V_i$。由中国剩余定理得
$$
 (a,b)\equiv(a_*,b_*)\pmod W,\qquad
 W\le O_g(1)L_T\prod_\ell\ell^2\le O_{g,k}(1)4^T T^{4k}.
$$
最后用仓库已有的 $L_T\le4^T$。特别地 $WT/Q\to0$。独有素数只用于排除平方和确保多项式不在所选点消失。对任意非空补集，取其中一个早段位置的独有素数即得到奇指数，空补集的权重比为 $r$。见 [RelayMask.unit、mask、rational](../LeanSmallProblems/Erdos677/RelayMask.lean)。

### 5.3 使实数逼近和所有素数检验在同一点成立

在
$$
 \Delta\equiv Qb_*-Pa_*\pmod W,\qquad
 Q(c-\eta)-5WT\le\Delta\le Q(c-\eta)-4WT
$$
中选择一个整数，要求下列整数非零，其中 $u_i=\deg U_i,\ v_i=\deg V_i$。
$$
 N=\left|\prod_{i=1}^k
 Q^{u_i}U_i\left(\frac{\Delta-Pi}{Q}\right)
 P^{v_i}V_i\left(\frac{-\Delta-Qi}{P}\right)\right|.
$$
至少有 $T$ 个可选值，仅有有界多个根。所有分子、分母为 $O(Q)$，所以 $1\le N\ll Q^{\sum_i(u_i+v_i)}$。

直线 $Qb-Pa=\Delta$ 上满足指定两同余的解存在，步长为 $(WQ,WP)$。取 $TWQ\le a<2TWQ$ 的连续 $T$ 个解。每个解都满足 $b/a\to\lambda>1$，最终不交，且
$$
 \theta=\lambda(a+\mu)-(b+\mu)
 =(\lambda-P/Q)a+c-\Delta/Q,\qquad
 \eta+2WT/Q\le\theta\le\eta+7WT/Q .
$$
幂差分解给出 $P(a)^{1/k}=a+\mu+O_k(1/a)$。因 $aWT/Q\ge(WT)^2\to\infty$，即使 $\eta=0$ 也有
$$
 0<\lambda P(a)^{1/k}-P(b)^{1/k}
 < P(b+1)^{1/k}-P(b)^{1/k}=1+o(1).
$$
左右严格性来自 $\eta<1$ 和上述下界。取 $k$ 次幂得严格的 (4)。再用幂差分解得第 2 项的极限。由 $b+k=O(QWT)$ 和 $W$ 的上界，有 $\log(b+k)\le(4+\log4+o(1))T<8T$。

只剩下检查 $p>T,\ p\nmid W$。若 $p\mid F(a,b)$ 且 $p\mid a+i$，则 $p\mid U_i(b)$，并且 $Qb\equiv\Delta-Pi\bmod p$，故 $p\mid N$。这是齐次化后的整数恒等式，即使 $p\mid Q$ 也成立。若 $p\mid b+i$ 则用 $V_i$。

沿直线以下标 $j=0,\ldots,T-1$ 参数化。对每个 $p>T,\ p\mid N,\ p\nmid W$，每个早段位置的坏下标都落在模 $p$ 的一个非零多项式的根中。

* $p\nmid Q$ 时，用斜率为 $WQ$ 的 $a(j)+i$。
* $p\mid Q$ 时，$p\nmid P$，用 $U_i(b(j))$，它是非零多项式与斜率非零的一次式复合。

晚段交换 $P,Q$ 和两段的角色即可。将这些多项式相乘，次数至多 $R$，模 $p$ 非零。对 $p\mid W,\ p>T$ 用常数 1 即可，因为已避开。由于 $\log N=O(\log Q)$，最终 $N^R<(T+1)^T$。故大于 $T$ 的不同素因子数乘 $R$ 严格小于 $T$，每个至多删去 $R$ 个下标，至少一项留下。这一步的有限形式见 [RelaySieve.avoid、roots、polynomial](../LeanSmallProblems/Erdos677/RelaySieve.lean)。

取留下的一点。所有 $p>T$ 且 $p\mid F(a,b)$ 都不整除 $AB$，而 $p\le T$ 已按 $g$ 指定。又 $C\mid |F(a,b)|$，故 (1) 排除所有新增共同素数。$g\mid G$ 已由小素数保证，故 $G=\gcd(A,C)=\gcd(B,C)=g$。第 5 项由 §2、§4 推出。这一做法允许素数名单根据该点的多项式值变化。若乙方换代表时也要按新代表重算名单，则已改变投影的定义。这里任意高乙方代表的断言只针对在原起点算好并固定的名单。

### 5.4 共同整数也可随高度增长

固定 $k,\eta,F$。仍用上面的证明，改取
$$
 T=\left\lfloor\frac{\log Q}{\sqrt{\log\log Q}}\right\rfloor,\qquad
 g=L_k2^u .
$$
这时 $T\log(T+1)/\log Q\to\infty$，有限避根仍成立。$W\le O_k(1)2^u4^T T^{4k}$，且 $2^u\mid W$。若 $0\le\gamma<1$，可取 $2^u\asymp Q^\gamma$。若 $\gamma=1$，取
$$
 2^u\asymp Q\exp\left(-\frac{\log Q}{(\log\log Q)^{1/3}}\right).
$$
只需向下取最近的二次幂。两种情形都有 $WT/Q\to0$，$\log W/\log Q\to\gamma$，故
$$
 \frac{\log G}{\log a}\longrightarrow\frac{\gamma}{1+\gamma}.
$$
这样覆盖 $[0,1/2]$ 的全部增长指数。第 3 项的小素数范围改为 $p\le T$，保留所有多项式值和跨段距离的素因子。这里没有证明 $1/2$ 是最优上限。对固定 $k$，有 $A\asymp_k a^k$ 和 $b\asymp_k a$。当 $D=G$ 时，第一个大小条件需要 $G$ 至少为常数乘 $a^{k-1}$。两者相距很远。

### 5.5 从任意固定样本保留全表

还可改用[原先的双重计数](erdos677-pascal.md)保持更小的逼近误差。给定实际样本 $(a_0,b_0)$，令 $r=f_{b_0}/f_{a_0}>1$，这里 $r$ 可为有理数。$\lambda=r^{1/k}$ 仍无理，因为约分后的分子整除 $L_k$，不可能有素因子含 $k$ 次幂。给定额外正模数及满足 (7) 的任意固定有限族。存在任意高的不交样本，保留指定同余、两个损耗、整张跨段公因数表，及每个 $H$ 的
$$
 \gcd(A,|H(a,b)|),\qquad \gcd(B,|H(a,b)|).
$$
这里允许原样本的某个多项式值为零，约定 $\gcd(n,0)=n$。实际会保留原来在 $p\mid H(a_0,b_0)$ 处发生失配的素数集合，且不增加任何新失配素数到 $H$ 的名单。这里仅指名单中的失配素数，未要求两个名单相同。还能使
$$
 0<\lambda P(a)^{1/k}-P(b)^{1/k}
 \ll \frac1a\left(\frac{\log a}{\log\log a}\right)^2 . \tag{8}
$$
从而满足严格 (4)。**此版本没有要求通过逐渐增长的全部小素数。**

证明沿用 §5.3 的 $F,U_i,V_i$。取固定大整数 $B_0$，超过原样本的所有项、$32R$ 和所有限制多项式模素数变零的例外素数。选固定 $W$ 含指定模数和 $L_k$，含全部 $p\le B_0$，在其全部素因子处保留原始起点到高于原来所有项指数的精度。这样在 $p\mid W$ 处各项指数及上述截断公因数全部固定。若要使每个非空补集带独有素数，还可另外选 $2k$ 枚充分大的固定素数，避开旧 $W$，按 §5.2 添加同余，不使其整除 $F$。空补集的权重比是固定的 $r$，可能是平方。

令 $T=\lceil K\log Q/\log\log Q\rceil$，$K$ 为足够大的固定常数。使用 §5.3 中 $\eta=0$ 的区间，取同一模 $W$ 类的连续 $T$ 个 $\Delta$，每条线取 $T$ 个点。使 $N=0$ 的线共 $O(1)$ 条，直接丢弃。对 $p>T$，仍有 $N\ll Q^{\sum_i(u_i+v_i)}$，取 $K$ 足够大，每线至多删 $T/4$ 个点。

还要处理 $p\le T,\ p\nmid W$。模 $p$ 时若 $a=-i$ 且 $F=0$，则 $b$ 是 $U_i$ 的根。晚段同理。故坏的有序剩余对至多 $R$ 个。每一对指定 $\Delta\bmod p$，至多落在 $T/p+1$ 条线，每线至多再选 $T/p+1$ 个下标，因为 $P,Q$ 至少一个是单位。总损失至多
$$
 4RT^2\sum_{j>B_0}j^{-2}\le T^2/8.
$$
因此仍有点留下。新增大素数不能同时整除某项和 $F$，特别不能成为两段的共同素因子。原有小素数被精确保护，故上述所有保留量不变。由 $a\asymp QT$ 和 §5.3 的误差界得到 (8)。即使原样本真的满足 $M(a_0,k)=M(b_0,k)$，新样本也可以满足这些保留量和严格的一步逼近却使 $A>B$。这是条件推论，没有假定或断言存在真实碰撞。

## 6. 比较两种多项式名单有无重复

本节的限制多项式判据为纸笔推导；用于失配传递的整数引理和下面的乘积差结论已在 [RelayCompare.transfer、difference](../LeanSmallProblems/Erdos677/RelayCompare.lean) 核验。

固定 $k\ge4$。令旧名单由满足 (7) 的多项式乘积 $F$ 给出，已包含所有跨段距离，即 $\prod_{|t|<k}(Y-X+t)\mid F$。新名单由另一非零多项式 $J$ 给出。只在多项式值非零处取其素因子。考虑下列性质。

> 存在仅依赖 $F,J,k$ 的有限例外素数集，使所有真实不交区间上的任一非例外失配素数 $p\mid J(a,b)$ 都已经整除 $F(a,b)$。

**定理。** 上述性质成立，恰当每条坐标线 $X=-i$ 或 $Y=-i$ 上，$J$ 的限制非零，且它在 $\mathbb Q[t]$ 上的每个非常数不可约因子都整除 $F$ 的同线限制。重数可忽略。即使把考察对象缩到满足严格 (4)、且旧名单上全部匹配的区间，判据依然必要。后一说法允许在旧名单上另加任意预先给定的有限素数集。

**充分性。** 以 $X=-i$ 为例，条件给出正整数 $c,m$ 和整系数多项式 $U,V$ 使
$$
 cF(X,Y)^m=J(X,Y)U(Y)+(X+i)V(X,Y).
$$
先在限制线上取足够高的幂并清分母，再用代入余式即可。故 $\gcd(|J(a,b)|,a+i)\mid c |F(a,b)|^m$。各线取一次，例外素数只需取所有 $c$ 的素因子。失配素数必整除某一项，故得到所求。

**必要性。** 若 $J(-i,Y)$ 有一个不整除 $F(-i,Y)$ 的非常数不可约因子 $U(Y)$，取其整系数本原代表。它与 $F(-i,Y)$ 互素，清分母的 Bézout 恒等式表明，只有有限个素数可能使两者有共同根。存在任意大的素数 $p$ 以及 $u$ 使 $U(u)\equiv0\bmod p$。为自足，若只有有限个这样的素数，取其乘积 $D$ 和 $v$ 使 $s=U(v)\ne0$，则 $U(v+sDt)/s$ 是整系数非常数多项式且恒为 $1\bmod D$，某个绝对值大于一的值会带来新素数。取 $p$ 避开前述例外及预定名单，便有 $J(-i,u)=0,\ F(-i,u)\ne0$ 模 $p$。若 $J(-i,Y)$ 整体为零，直接取充分大的 $p$ 并避开 $F(-i,Y)$ 的有限个根。同理处理 $Y=-i$。

强制 $a+i\equiv p\bmod p^2,\ b\equiv u\bmod p$。因 $F$ 包含跨段距离，晚段不可能有 $p$ 的倍数，故这是新增的失配素数。为了保证 $J(a,b)\ne0$，可在另一枚充分大的固定素数处同时避开 $FJ$ 和全部坐标线，靠次数界即可。其余小素数按 §5.2 取 $g=L_k$ 实现，$p$ 在这一步按刚才指定的剩余类处理，**不要求它也匹配**。用 §5.3 的构造，避根只对旧的 $F$ 进行。因为 $p\nmid F(a,b)$，这不会冲突。取 $Q$ 充分大时旧名单和指定的固定有限名单完全匹配，严格 (4) 仍成立，$p$ 可超过任意预设上界。这证明了必要性。

**两个用法。**

* 对 $F=\prod_{|t|<k}(Y-X+t)$，在 $X=-i$ 上允许的因子恰为 $Y+i+t$（$|t|<k$），另一侧对称。取 $J=rP(X)-P(Y)$ 就没有额外非常数因子。实际一步差额更强。若
$$
 p\mid f_bP(a)-f_aP(b)=f_af_b(A-B),\qquad v_p(A)\ne v_p(B),
$$
则必有 $p\mid C$，连固定例外也不用。$p\le k$ 时直接整除 $C$。$p>k$ 时不整除损耗，必同时整除两段的最小公倍数。这里指从差额中挑素数再检验指数。直接检验差额的值或其符号仍保留别的信息。
* 新增 $X+Y$ 时，在 $X=-i$ 上得到 $Y-i$。取 $i=k$ 时该因子不可能是 $Y+k+t$。因此有严格一步样本能通过全部跨段距离而被这个附加检验排除。但把 $X+Y$ 加入 §5 的固定有限族即可得到仍通过的任意高样本。**有独立增量和足以闭合是不同的结论。**

## 7. 下一步和验证范围

### 路线复盘

这轮找到了精度过程的终点、共同整数的完整取值条件和一类筛选不能闭合的证明。它们没有排空 (6) 三项合取。§3 固定 $d$，未控制一步乘积。§5 控制一步乘积，允许 $d$ 变化。把两处存在量词合并会丢失最重要的高度限制。任意可数族的检验可以取前缀逐次应用 §5，得到每个固定检验最终通过的变动样本。这不说明有一个共同样本通过全部检验。例如常数多项式已包含每个固定素数。

对原题更有用的分界在坐标因子。若坚持只从满足 (7) 的固定有限族取素数，§5 即给出反向构造。若允许取早段中除唯一 $k$ 倍数以外的各项，乘上 $L_k$ 作为模数，则其余位置的整除可在投影后恢复。[已有省略一项定理](erdos677-square-weights.md)表明在 (4) 下这已经足够。并未证明任意加入一项就足够。

值得直接检验的命题是，在 (4) 且 $kA\le(b+1+k)\gcd(A,C)$ 下，两组外侧点中必有一个带有超过 $k+j$ 且整除 $D$ 的素数幂。可把需移入晚段的幂按跨差和外侧位置分组，检查由同一早段项提供的所有幂能否同时移入，以及移入时剩下的早段乘积能否达到大小门槛。由 (6) 可知这仍与原题等价，**尚无证明，也没有证明这种分组必能递降**。单独把 $G$ 做大或反复增加旧名单的精度可以停止作为主要路线。

### 核验与查重

* 本地参考包括 [ShiftBack](../LeanSmallProblems/Erdos677/ShiftBack.lean)、[ShiftEven](../LeanSmallProblems/Erdos677/ShiftEven.lean)、[ShiftGlue](../LeanSmallProblems/Erdos677/ShiftGlue.lean)、[FoldClass](../LeanSmallProblems/Erdos677/FoldClass.lean)、[平方权重](erdos677-square-weights.md)和[共同整数](erdos677-pascal.md)。§5 的有理逼近使用初等 Dirichlet 定理，Mathlib 已有 Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational。素数选取用 Bertrand 定理。没有使用未证外部猜想。
* 对照[多项式值的公因数笔记](erdos677-layers.md)所引 [Bodin–Dèbes](https://arxiv.org/abs/2105.13883)。普通整数取值上的互素实现并不直接给出这里同时指定剩余类、逼近区间、独有素数和全表的结论。用 alphaXiv 查等长连续整数最小公倍数、无理斜率下的多项式公因数，返回的相关主题有固定长度六、间距分离和多项式的互素值。没有以检索摘要为证明依据，不作首创判断。
* 新增 12 个 Relay 模块，统一入口已纳入。独立执行 lake build LeanSmallProblems.Erdos677.All 通过。逐条检查新增 66 个定理及引理，依赖只有 propext、Classical.choice、Quot.sound。Lean MCP 的 lean_diagnostic_messages 对各新文件及统一入口均返回完整、成功、无诊断。两次批处理在输出结果后的 Python 子进程清理阶段均打印 Event loop is closed。原题文件仍有第 66 行占位，新增结果没有依赖它。未执行枚举，未重算反馈中的前缀搜索或样本总表。
