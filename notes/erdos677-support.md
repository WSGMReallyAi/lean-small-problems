# 677 · 给学案的回信 · 同一平移量、首次代表和两种平均

2026-12-29。接用户转交的《反射与首次覆盖》第 14C、19 份和仓库的[首次覆盖](erdos677-return.md)、[第四位排除](erdos677-ternary.md)、[跨间距传递的边界](erdos677-gap-pell.md)。原题见 [Erdős #677](https://www.erdosproblems.com/677)。**仍未证明原猜想。** 本轮按用户提出的变量充分性、同步实现和闭合性检验方向，给出两个等价归约和反向构造，并定位连续性在哪一步起作用。

## 1. 为何优先看两个总量

记 $M_x=\operatorname{lcm}(x+1,\ldots,x+k)$，$P(v)=\prod_{i=1}^k(v+i)$，$G=M_x$，$L_j=\operatorname{lcm}(1,\ldots,j)$，$f_y=P(y)/M_y$，$H_y=(k-1)!/f_y$，标号上限为 $B_k=L_k/k$。始终 $k\ge1$，起点为非负整数。称 $y\ge x+k$ 且 $G\mid M_y$ 为不相交覆盖。

对**任意**相位 $y$，定义
$$
 g_i=\gcd(G,y+i),\qquad \ell_i=G/g_i,\qquad
 D=\sum_i\ell_i,\qquad E=\sum_i i\ell_i.
$$
这里 $D,E$ 是本页局部记号，区别于此前的周期系数差和行余量。用一个标号固定 $f=f_y$，解正实区间上的方程
$$
 P(u)=Gf,\quad u\ge x+k.
$$
这样的根至多一个。若 $Gf<P(x+k)$，该标号不可能产生反例。若有根，对该标号下**所有相位**有同一条支撑直线
$$
 \boxed{\qquad uD+E\ \ge\ kG.\qquad} \tag{1}
$$

**等号恢复全部缺失条件。** 一旦等号成立，就有 $G\mid M_y$，$u=y\bmod G$ 是整数，且每项 $g_i=u+i$，从而 $M_u=G$。反过来，若 $M_z=G$ 且 $z\ge x+k$，取 $u=y=z$ 即达等。因此原始 677 **等价于** (1) 在上述范围总为严格不等式。这里无须预先找首次覆盖，甚至无须假定 $G\mid M_y$。$y$ 可以在远处，也可以小于 $x$。必须保留 $u\ge x+k$，重叠区间的真等号确实存在。

**证明。** 同一段中出现两次的素数幂整除两处距离，故整除 $L_k\mid G$。从而
$$
 \prod_i g_i=f_y\gcd(M_y,G),\qquad
 \operatorname{lcm}_i g_i=\gcd(G,M_y).
$$
第一式也由仓库的逐项缺额乘积公式直接相消。令 $v_i=(u+i)/g_i>0$，有
$$
 \prod_i v_i=G/\gcd(M_y,G)\ge1,\qquad
 \sum_i v_i=(uD+E)/G.
$$
由 $\log v_i\le v_i-1$，等号只在 $v_i=1$ 取得，得到 (1)。总和为 $k$ 时全部 $v_i=1$，故 $u=g_1-1$，$0\le u<G$，并且每个 $g_i\mid y-u$，于是 $G\mid y-u$。实际取等的起点由此唯一恢复。

[CoverSupport.clipped、support、contact、sharp、strict_iff](../LeanSmallProblems/Erdos677/CoverSupport.lean) 均经 Lean 核验。根至多一个还可直接由正因子的严格递增性看出。

**可以怎样压缩。** 固定 $G,k,f$ 后，判断同一条直线能否接触，只需 $(D,E)$。在给定 $u$ 后也可只读 $C=(kG-E)/D$，即 $g_i-i$ 按 $\ell_i$ 的加权平均。按相位保存 $(D,E)$ 的所有凸组合，不会凭空造出接触。有限加权平均达到等号时，正权重所对应的每一个真实相位都达到等号。故在二维平面用一条直线比较整个凸包是精确的。这是 (1) 的直接推论，**尚无独立办法证明对所有参数都留有严格间隔**。如果先列出所有相位再做优化，仍只解决固定输入。

## 2. 对数平均会丢掉什么

即使保留全部 $k$ 个位置，先对 $\log g_i$ 作凸组合，也可能伪造目标 $(\log(u+i))_i$。下面的 $k$ 个向量来自真实、同时合法、处于 $[x+k,G)$ 的覆盖。所有位置共用同一组权重。

**量词。** 对每个 $k\ge3$ 和下界 $N$，能取同一个 $x\ge N$，使 $H_x=B_k$，所有不相交覆盖均有 $M_z>2^kG$。对每个 $H_y<B_k$ 的相位 $y$，都存在 $u\ge x+k$ 满足 $P(u)=Gf_y$，以及 $k$ 个不相交于早段的覆盖 $z_j$，使得
$$
 z_j\equiv y\pmod {L_k},\quad
 \lambda_j>0,\quad\sum_j\lambda_j=1,\qquad
 \sum_j\lambda_j\log\gcd(G,z_j+i)=\log(u+i)\quad(1\le i\le k).
$$
同一实例中，(1) 对具有同一损耗的所有相位均严格成立。$k\ge3$ 保证较低标号非空。没有声称不同 $z_j$ 互不相交，也没有要求每个 $z_j$ 都是整个标号的首次覆盖。

**构造。** 记 $L=L_k$。用 [ReturnFirst.initial](../LeanSmallProblems/Erdos677/ReturnFirst.lean) 在 $x\equiv0\bmod L^2$ 内选足够高的早段，确保上述严格增长。由 $\gcd(M_x,L^2)=\gcd(M_0,L^2)=L$，写成 $G=LB$，$\gcd(L,B)=1$。因 $(x+k)(x+k-1)\mid G$，$x\ge2L$ 时 $B\ge x+2k$。

令 $d=L+(y\bmod L)$。则 $k\le d\le2L$，$f_{x+d}=f_y>f_x$。取 $x>k!(1+2L+k)^k$，[RelayGrowth.reverse](../LeanSmallProblems/Erdos677/RelayGrowth.lean) 给 $M_{x+d}<G$。于是 $P(x+d)<Gf_y$，由连续性得到实根 $u\ge x+d$。这只保证实根。

令 $c_i=\gcd(L,y+i)$。用中国剩余定理在 $[0,G)$ 取 $z_j\equiv y\bmod L$、$z_j\equiv-j\bmod B$。由 $z_j+j\ge B$ 得 $z_j\ge x+k$。因 $B$ 与每个 $1,\ldots,k$ 互素，
$$
 \gcd(G,z_j+i)=c_i B^{[i=j]},\qquad\prod_i c_i=Lf_y.
$$
取 $\lambda_i=\log((u+i)/c_i)/\log B$。由 $u+i>c_i$ 知严格为正，乘积等式给出权重和为一，再代入即得每个位置的目标。故只依靠对数向量及其仿射不等式，无法把目标与所有合法覆盖分开。结论不排除使用对数的非线性关系或使用整数性。

[LogMix.vertex、realizes](../LeanSmallProblems/Erdos677/LogMix.lean) 和 [LogFamily.family、nonempty、clash](../LeanSmallProblems/Erdos677/LogFamily.lean) 已用 Lean 核验。这个现象解释了保留 $k$ 个坐标仍会出错，而保留倒数的两个特定总量却能精确识别等号。

## 3. 首次覆盖确实落在最小非负代表内

对 $h\mid B_k$，记 $\beta_h(x)$ 为 $H_y=h$ 的首次不相交覆盖，存在性见 [ReturnFirst.label](../LeanSmallProblems/Erdos677/ReturnFirst.lean)。对 $k\ge2,\ x+k\ge4$，
$$
 \boxed{x+k\le\beta_h(x)<G.} \tag{2}
$$
取任一同标号覆盖，其最小非负余数 $a\bmod G$ 仍有 $G\mid M_a$ 且标号不变。如果 $a\ge x+k$ 即可。否则令 $b=G-k-1-a$。由
$G\ge(x+k)(x+k-1)\ge2x+3k$，得 $x+k\le b<G$。反射把 $a+i$ 送到 $G-(a+i)$，各项与 $G$ 的公因数倒序不变，故仍覆盖。各个可能重复出现的素数幂整除 $G$，重数在反射下保持，损耗相同。于是首次覆盖至多为 $b$。

见 [FirstRepresentative.inside](../LeanSmallProblems/Erdos677/FirstRepresentative.lean)。这里的反射可能换掉模 $G$ 的起点类，保留的是损耗标号。不能把 (2) 用于额外固定了起点类的任意首次覆盖。

## 4. 两个单项都能任意命中，能否用同一个平移量

设 $G\mid M_y$，令
$$
 b_i=(y+i)/g_i-1,\quad V_i(t)=1+b_i+t\ell_i,\quad
 U(t)=M_{y+Gt}/G,\quad S(t)=\sum_i(V_i(t)-1).
$$
$t\ge0$ 为整数。沿这个类逐项公因数不变，覆盖、标号不变，[CoverFactors.product](../LeanSmallProblems/Erdos677/CoverFactors.lean) 和 [CoverSimultaneous.preserve](../LeanSmallProblems/Erdos677/CoverSimultaneous.lean) 给出
$$
 U(t)=\prod_i V_i(t),\qquad S(t)=S(0)+Dt.
$$
这里用了 $G\mid M_y$。一般的逐项商乘积只等于 $M_y/\gcd(M_y,G)$，不可以未经检查就把分母换成 $G$。

**沿用学案的关键观察。** 第 14C 份给出单类的局部命中数判据、单位提升和有限素数合并。若 $p\mid G$ 且 $p^{v_p(G)}\ge k$，每个覆盖里恰好有一个位置的 $\ell_i$ 不被 $p$ 整除。其余位置 $V_j(t)$ 为单位，斜率为 $p$ 的倍数。若 $t\equiv t'\bmod p^n$，它们自动再多保留一位。归纳消去其余因子，得到
$$
 U(t)\equiv U(t')\pmod{p^n}\iff t\equiv t'\pmod{p^n}.
$$
同样的等价式适用于 $S$，因为 $D$ 是单位。见 [CoverLift.product_power、sum_power、unique_class](../LeanSmallProblems/Erdos677/CoverLift.lean)。本轮 Lean 只需要单命中的充分方向。来稿中多重命中时非满射的反向论证不计入本轮形式化。

**本轮的统一量词。** 给定任意 $k\ge2$、高度下界及有限素数集，存在同一个 $x$ 高于下界，$H_x=B_k$，$G$ 包含预设的所有素数，并且对**全部** $p\mid G$ 有 $p^{v_p(G)}>k$。同一早段的一切不相交覆盖都满足 $M_y>2^kG$。此后对每个 $h\mid B_k$，固定 $y=\beta_h(x)$，再选任意支撑在 $G$ 的素因子上的 $Q>0$，包括依赖于已经选好的 $x,y$ 的模数和任意高次幂。$U,S$ **分别**诱导模 $Q$ 的置换。任一余数的逆像恰为一个类，均有任意高的真实代表。

令 $P_0$ 是预设素数的乘积。对每个 $p\mid P_0 L_k$，取 $e=\lfloor\log_p k\rfloor$，安排 $x\equiv-p^e\bmod p^{e+1}$。第 $p^e$ 项比基础层多命中一层。所有条件在模 $(P_0L_k)^2$ 的同一类中保持，可以同时应用推迟覆盖定理。其余 $p\mid G$ 自动大于 $k$。这是 [CoverSimultaneous.progression、all_labels](../LeanSmallProblems/Erdos677/CoverSimultaneous.lean) 的证明。它与 §2 是两种不同的早段构造，并未要求它们在同一 $x$ 上实现。

**不能交换量词。** $U(a)\equiv1$ 和 $S(b)\equiv0$ 分别可行不意味着存在同一个 $t$。可以随精度选 $a,b$，也没有保持首次性或近处上限。把商的所有有限精度单独加在一起，仍可能得不到真实等号。

## 5. 与支撑直线相同的消元量

记 $S=S(0)$，设
$$
 w_i=D(1+b_i)-S\ell_i,\qquad R=D^k-\prod_i w_i .
$$
平移后的一次项完全抵消，
$$
 w_i=DV_i(t)-S(t)\ell_i,\qquad \sum_i w_i=kD.
$$
因此 $Q\mid S(t)$ 时
$$
 Q\mid R\quad\Longleftrightarrow\quad
 D^k U(t)\equiv D^k\pmod Q.
$$
若 $\gcd(D,Q)=1$，则存在任意高的共同解当且仅当 $Q\mid R$。若 $U,S$ 都满足 §4 的双向同余关系，单项的逆像代表 $a,b$ 满足
$$
 a\equiv b\pmod Q\quad\Longleftrightarrow\quad Q\mid R.
$$
在单命中素数处，$R\ne0$ 时共同解恰好能提升到 $v_p(R)$ 位。$R=0$ 时没有有限的失败位。总斜率不可逆时没有擅自取消 $D^k$。见 [CoverTrace.eliminated](../LeanSmallProblems/Erdos677/CoverTrace.lean)、[FirstJoint.depth、distance](../LeanSmallProblems/Erdos677/FirstJoint.lean)。

**两个表示的桥梁（纸笔恒等式）。** 由于 $GS=yD+E-kG$，有
$$
 C=y-GS/D=(kG-E)/D,\qquad
 w_i g_i=D(C+i),\qquad
 R=D^k\left(1-\frac{P(C)}{Gf_y}\right).
$$
最后一式用了完整覆盖。故实数支撑直线与同余消元实际读取同一个 $C$。第三式的有理函数记法未单独形式化，Lean 直接使用不含分母的逐项恒等式。

**为何 $R=0$ 精确。** 此时 $P(C)=Gf_y$，$C$ 是首一整系数多项式的有理根，必为整数。若 $-k\le C<0$，连续位置上有零项。若 $C<-k$，则所有 $w_i<0$，与总和 $kD$ 冲突。于是各 $w_i/D>0$，积为一，和为 $k$，均为一。因此 $D b_i=S\ell_i$ 对所有 $i$ 成立，$y+i-g_i$ 是同一个非负整数，被各 $g_i$ 整除，也被它们的最小公倍数 $G$ 整除。若 $y<G$，由第一项这个共同整数小于 $G$，故为零。反向在 $M_y=G$ 时直接成立。[IntervalMean.integral、rigid](../LeanSmallProblems/Erdos677/IntervalMean.lean)、[CoverTrace.zero_iff](../LeanSmallProblems/Erdos677/CoverTrace.lean) 已核验。

**统一有限精度。** 对 $k\le G,\ y<G$，$|R|\le2(2kG^2)^k$。令 $Q$ 严格大于该界。若某个 $t$ 同时通过 $U(t)\equiv1$ 和 $S(t)\equiv0$，不要求 $D$ 可逆，就有 $R=0$。若 $M_y=G$，取任意大的 $Q$ 的倍数作 $t$ 即可同时通过。

## 6. 另一条路线用一次和与二次和

改用 $T(t)=\sum_i(b_i+t\ell_i)^2$，定义
$$
 K=\sum_i(D b_i-S\ell_i)^2
  =\sum_i\bigl(D(b_i+t\ell_i)-S(t)\ell_i\bigr)^2.
$$
若同一个 $t$ 使 $Q\mid S(t)$ 和 $Q\mid T(t)$，展开右边知 $Q\mid K$。若原始截距与斜率不超过 $B$，则 $K\le k^3B^4$。这条消元在任意有限指标集上成立，不依赖连续性。见 [AffineMoments.invariant、parallel_of_pass](../LeanSmallProblems/Erdos677/AffineMoments.lean)。

对于真实连续区间，允许任意高的覆盖 $y$，先取 $a=y\bmod G$，于是 $b_i(a)<2G$。若 $G\ge k,\ G\mid M_y$ 且 $Q>k^3(2G)^4$，对任意下界 $H$ 有
$$
 \exists t\ge H,\quad S(t)\equiv T(t)\equiv0\pmod Q
 \quad\Longleftrightarrow\quad M_a=G.
$$
正向用 $K=0$ 后的共同偏移。反向取 $t+\lfloor y/G\rfloor$ 为 $Q$ 的倍数。见 [CoverMoments.canonical](../LeanSmallProblems/Erdos677/CoverMoments.lean)。若 $a$ 与早段重叠，不能直接认作原题反例。

对 (2) 中任意首次覆盖，取 $Q_*=G^{4k+4}$ 同时超过两界。[FirstJoint.same_time、reduction、separate](../LeanSmallProblems/Erdos677/FirstJoint.lean) 给出
$$
 M_{\beta_h(x)}=G
 \iff \exists t\ge H,\ (U(t),S(t))\equiv(1,0)\pmod{Q_*}
 \iff \exists t'\ge H,\ (S(t'),T(t'))\equiv(0,0)\pmod{Q_*}.
$$
两个存在式各自在内部共用平移量。第一次归约还用仓库已有的长度一和小起点定理补齐 (2) 以外的参数。这里没有做新枚举。对 §4 的早段族可以同时令 $x\ge4$，于是所有标号都能分别命中两个单项目标，却在 $Q_*$ 及更大的支持模数上没有任何共同解。

## 7. 缺项后，两种联合读数不再等效

两侧使用完全相同的下标 $\{1,5,38\}$，起点为 4 与 305。早段 $\{5,9,42\}$ 的最小公倍数是 630，晚段 $\{306,310,343\}$ 的最小公倍数是 $630\cdot25823$。晚段的三项公因数为 $(18,10,7)$，其最小公倍数确为 630。平移 $630t$ 后
$$
 V(t)=(17+35t,\ 31+63t,\ 49+90t).
$$
取任意奇数 $Q>27$ 和任意下界 $H$。可取任意高的偶数 $t\ge H$ 使 $2t+1$ 被 $407Q$ 整除，例如 $2t+1=(407Q)^2(4H+1)$。用 $407=11\cdot37$ 控制两处额外公因数，三项两两最大公因数依次为 $2,1,1$。故此时真正的覆盖商恰好是三项的乘积。令 $S,T$ 分别为三项减一后的一次和、二次和，则
$$
\begin{aligned}
 U(t)-1&=(2t+1)(99225t^2+101430t+25822),\\
 S(t)&=94(2t+1),\\
 2T(t)&=27+(2t+1)(13294t+6893).
\end{aligned}
$$
前两个目标同一次命中，$Q\nmid T(t)$。消去一次和后的有理参数是 $-1/2$，对应三项 $(-1/2,-1/2,4)$，和为三、积为一。此时原坐标的平移起点为 $305-315=-10$，负项到正项之间没有被选中的零项。连续性正是 §5 排除这种符号变化的原因。见 [SparseJoint.original、actual、family](../LeanSmallProblems/Erdos677/SparseJoint.lean)。此例只涉及同一缺项形状与奇模数，未要求通过偶模数，也未要求首次性。

初稿中 $\{3,5,10\}$ 与 $\{12,14,19\}$ 的例子已经撤回。后一组最小公倍数是 $1596$，漏掉了 5。逐项商乘积并不保证完整覆盖。上面的替代构造在 Lean 中单独核验了整除与最小公倍数。

## 8. 闭合性判断与后续方向

| 方向 | 已证终点 | 仍缺什么 |
| --- | --- | --- |
| 单看覆盖商或一次和 | 对同一个早段的全部标号、所有支持素数和所有有限精度，分别都可能自由命中 | 允许平移时单项模筛没有普遍排除保证 |
| 同一平移量上的联合判定 | 给定 $k,x,h$，有统一的有限精度判定。单位情形还给出精确可交接位数 | $R=0$ 时任意精度都通过，尚未证明所有首次覆盖必有 $R\ne0$ |
| 实数支撑直线 | 原题等价于所有相位的严格性，接触自动恢复实际起点 | 需要独立严格下界。已知非负、最小值存在、每个固定输入可判定，都不能代替严格性 |
| 逐项对数的凸组合 | 真实全覆盖的公共权重已能伪造目标 | 无法只靠所有对数仿射不等式排除目标。可继续考虑不取对数的结构 |

**下一步的具体测试。** 对固定 $G,k,f$，把 $z\bmod G$ 分解为各素数最高幂上的相位。由 $L_k\mid G$，每个 $v_p(f_z)$ 只依赖对应的局部相位，固定损耗可以逐素数限定。每个允许的局部相位产生一个向量
$$
 a_{p,i}=p^{v_p(G)-\min(v_p(G),v_p(z+i))},\qquad \ell_i=\prod_{p\mid G}a_{p,i}.
$$
于是可以直接研究 $\sum_i(u+i)\prod_p a_{p,i}$ 的下界。把各个素数各自的向量换成其凸组合，再逐坐标相乘，展开得到真实向量的凸组合，系数是局部权重的乘积。反向每个真实向量也允许，故这样放宽**完全保留最小值**。中国剩余定理保证每个展开项都有真实相位。这个纸笔结论允许局部向量在实数范围内变化，有别于把各项的对数作凸组合。它给出精确的多重线性优化问题，仍未给出最小值严格超过 $kG$ 的独立证明。若只把最小值推到顶点，便回到原相位枚举，应及时放弃这一步作为独立证明路线。

## 9. 来源与核验范围

学案第 14C 份提供固定覆盖类上的局部根和单位提升判别，第 19 份提醒区分同一步的读数与能否交接给下一步。首次覆盖、推迟定理、损耗周期和逐项缺额乘积沿用仓库原有成果。本轮增加同一早段全标号构造、两种联合判据、首次代表反射、缺项分界、支撑直线和对数平均反例。上述论文式说明中的凸组合推论、$C$ 的有理函数表示及 §8 最后一段为纸笔推论。各节列出的 Lean 定理在本仓库中核验，不依赖未证的 677 或外部数论猜想。没有运行附件里的程序，没有做新枚举。

2026-12-29 核验了 13 个新增模块的 83 条定理或引理。运行 `lake build LeanSmallProblems.Erdos677.All`、`lmcp` 的 `lean_diagnostic_messages` 和 `#print axioms`。两批 16 份响应都完整返回、无诊断。两次 MCP 客户端在退出清理时均记录 `RuntimeError: Event loop is closed`。核对响应条数、超时和部分结果标记，并用 Lake 另行编译。83 条声明中一条不依赖任何公理，其余最多依赖 `propext`、`Classical.choice`、`Quot.sound`。专题原始文件第 64 行的 `erdos_677` 仍保留 `sorry`。
