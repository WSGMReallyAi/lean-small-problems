# Erdős 677 的同一组约束在三个坐标中的表现

截至 2026-12-27，主猜想仍开放。设 $k\ge1,\ n\ge0,\ m\ge n+k$，记
$M_z=\operatorname{lcm}_{1\le i\le k}(z+i)$，$P_z=\prod_{1\le i\le k}(z+i)$。目标是 $M_m\ne M_n$。
下文给出三个可以合并的步骤，分别把比例改写为行列式，把行列式改写为差商，把互补平方的分母改写为长度整除。每一步都能说明忽略哪部分信息会出错。

## 1. 从原题回看已有路线

令 $A:B=(P_n/M_n):(P_m/M_m)$ 为**真实**既约周期系数，令
$pg=2m+k+1,\ qg=2n+k+1,\ (p,q)=1$。有
$$
  M_m=M_n\quad\Longleftrightarrow\quad AP_m=BP_n.
$$
这个等价对任意预选 $A,B$ 不成立。若把每项的素数 $\ell$ 指数记为 $v_i$，则
$\nu_\ell(M_z)=\max_i v_i$，而
$\nu_\ell(P_z/M_z)=\sum_{s\ge1}(\#\{i:v_i\ge s\}-1)_+$。
后一个等式只需逐层扣去第一次出现。周期法和矩阵法因此能交接。

| 比较对象 | 可以共用的部分 | 各自保留的信息 |
|---|---|---|
| [矩阵分配](erdos677-matrix.md)、[割](erdos677-cuts.md)、[删格与变化总量](erdos677-wide.md)、[素数层](erdos677-prime-profile.md) | 先逐素数分层，再按整除目标选择最大指数或累加指数。固定总整数的无限族只需有限个见证 | 割保留层的承载位置，单独的行列总量丢失格子的相容性。总整数可变时无统一有限支撑保证 |
| [周期与文献](erdos677-literature.md)、[反对角线](erdos677-reflect.md)、[对齐](erdos677-alignment.md)、[缺额](erdos677-deficit.md) | 各方向对同一乘积的重复素数幂作不同扣除 | 周期固定真实比例，窗口和删项能检测是哪几个位置贡献了重复；逆向构造还需要共同起点 |
| [联合高度](erdos677-joint-height.md)、[辅助多项式](erdos677-auxiliary.md)、[正反中心](erdos677-det-neighbors.md)、[整数根](erdos677-root-compatibility.md) | 必整除的非零整数 $D$ 受到 $0<|D|<M$ 与 $M\mid D$ 的排除 | 实数估计负责上界和非零性，模数负责离散间距。重叠模数只能按素数最高次数合并 |
| [相邻分数](erdos677-farey.md)、[全高度反解](erdos677-ray.md)、[双侧尺度](erdos677-linked-scales.md)、[提升](erdos677-branch.md) | 都在尝试恢复同一比例射线上的 $g$，或它的互补平方 | 完整乘积能比较大小，双侧界只用部分大小信息，同余能够以较小模数给出直接失败见证 |
| [方向筛](erdos677-cofactor-sieve.md)、[相交长度](erdos677-low-gap.md) | 两个区间承载同一大素数幂时出现既约方向 | 此处只要求 $M_m\mid M_n$，无需事先恢复 $A:B$ 或 $g$，所以能独立补上恢复法的高度假设 |

例如指数列 $(2,0)$ 和 $(1,1)$ 有相同总和、不同最大值。$(2,0)$ 和 $(2,1)$ 有相同最大值、不同总和。这是在说明投影损失，未宣称任意这样的列都由两个真实区间产生。另一个确实涉及真实起点的警示是[跨素数尺度 §2–4](erdos677-linked-scales.md)中的任意大最小不相容族。逐个模数存在见证，不保证存在同一个见证。

## 2. 比例的统一判据

取整数向量 $X=(A_0,B_0),Y=(A_1,B_1)$，令 $\Delta=A_0B_1-B_0A_1$。问哪些情况下，每一条在 $X$ 上成立的齐次线性同余在 $Y$ 上也成立。对 $M>0$，置 $d=\gcd(A_0,B_0,M)$，有
$$
 \boxed{\ \forall u,v,\ M\mid u A_0+v B_0\Rightarrow M\mid u A_1+v B_1\ }
 \ \Longleftrightarrow\
 d\mid A_1,\quad d\mid B_1,\quad Md\mid\Delta
 \ \Longleftrightarrow\ \exists t,\ Y\equiv tX\bmod M .
$$
必要性分别取系数 $(M/d,0),(0,M/d),(-B_0/d,A_0/d)$。反过来写 $d=iA_0+jB_0+hM$，取 $t=i(A_1/d)+j(B_1/d)$，展开 $Y-tX$，两项都是 $M$ 的倍数。比例式直接给出全部同余。$M=0$ 时要求 $\Delta=0$ 并附加 $X=0\Rightarrow Y=0$。见 [RayWedge](../LeanSmallProblems/Erdos677/RayWedge.lean)。

这正是“辅助系数任取”和“只验一个行列式”的联系。$d=1$ 才能普遍省去修正。例如 $M>1,\ X=(M,M),Y=(2,1)$，有 $M\mid\Delta$，但 $(0,1)$ 这条检验不传递。反过来，只知道一条指定的线性式传递也不保证所有线性式传递。

若 $u A_0+v B_0=0$ 是精确等式，则
$$
 \gcd(u,v)|\Delta|=\gcd(A_0,B_0)|uA_1+vB_1|.
$$
约去两向量各自的公因数后，正交的本原整数向量仅相差旋转九十度及符号，零向量情形直接成立。Lean 中 `wedge_root_exact` 用双向整除避免了非零假设。

## 3. 有序域和模环中的差商

令 $A(X),B(X),F(X)\in\mathbb Z[X]$ 且 $uA+vB=cF$，把 §2 的向量取为在 $x,y$ 两点的取值。对任意整数 $x,y$，取整数 $w$ 使
$$
 F(y)-F(x)=(y-x)w,\qquad w\equiv F'(x)\pmod{y-x}.
$$
展开 $F(x+(y-x))$ 即得，重合时取导数。若 $F(x)=0$，则 §2 给出
$$
 \gcd(u,v)|A(x)B(y)-B(x)A(y)|
 =\gcd(A(x),B(x))\,|c|\,|y-x|\,|w|.
$$
即使不要求有根，对每个正整数 $M$ 也有
$$
 M\mid F(y)-F(x)\iff \frac{M}{\gcd(M,|w|)}\mid y-x .
$$
对任意有限多个 $F_i,M_i$ 将右边取最小公倍数，就是两点能通过同一组函数值同余的充要条件。这个有效模数一般依赖两点，不能未经估计拿它当先验步长。若有统一有限支撑和指数上界，无限族的最小公倍数由有限子族达到。若没有上界而所有条件仍成立，则只能有 $x=y$，因为非零距离只有有限个正因子。见 [RaySecant](../LeanSmallProblems/Erdos677/RaySecant.lean)、[RayWedgeSecant](../LeanSmallProblems/Erdos677/RayWedgeSecant.lean)，无限族这句是纸笔推论。

**为什么可以同时解释两条证明。** 沿用[本原多项式 §1](erdos677-primitive-link.md)，令 $h=\lfloor k/2\rfloor,\ \epsilon=k\bmod 2,\ \tau_i=k+1-2i$。
$G$ 是静态尺度上限 `spanCap`，$x=(G/g)^2$。写
$$
 L_i(X)=p^2G^2-\tau_i^2X,\quad T_i(X)=q^2G^2-\tau_i^2X,\quad
 L=\prod_i L_i,\quad T=\prod_i T_i,\quad
 \beta T-\alpha L=cF,
$$
其中 $\alpha=Ap^\epsilon,\ \beta=Bq^\epsilon$，$c$ 取多项式内容，$F$ 为本原部分。`scaled_wedge_data` 给出上述接口。直接对各对称因子按位置作望远镜求和，有纸笔恒等式
$$
 L(y)T(x)-L(x)T(y)=(y-x)(p^2-q^2)G^2
 \sum_i\tau_i^2
 \prod_{j<i}L_j(y)T_j(x)\prod_{j>i}L_j(x)T_j(y).
$$
每项用 $L_i(y)T_i(x)-L_i(x)T_i(y)=\tau_i^2(p^2-q^2)G^2(y-x)$ 替换。这里与 §2 的行列式取了反号，绝对值不变。若 $p>q>0,\ G>0,\ h\ge1$，两点全部因子为正，则 $y>x$ 时严格为正，故精确比例在该区域至多取到一次。

模数端则取一个素数 $\ell$。若 $x\equiv y\equiv R\bmod\ell$ 且 $\ell\nmid F'(R)$，就有 $\ell\nmid w$，故任意 $e$ 下
$\ell^e\mid F(y)-F(x)\iff\ell^e\mid y-x$。这里同余只规定一个剩余类，导数给出这个类里的全部精度。$F(X)=X^2$ 在非负整数上严格递增，却在 $0,\ell^e$ 处模 $\ell^{2e}$ 取值相同。反向看，$X(X-1)$ 在零点 $0$ 的导数对每个素数都是单位，仍有另一个整数根 $1$。由此可见，单调性和局部可逆性各自需要额外信息。

## 4. 为什么本题中的导数条件自动成立

令 $L_*=\operatorname{lcm}\tau_i,\ c_i=L_*/\tau_i,\ H=\sum_i c_i^2,\ C_k=L_*^2 H$。设 $D$ 是[联合模数](erdos677-joint-pin.md)中的可用因子，$S=S_D,\ R=R_D$。本节与下节使用同一 $D$，真实碰撞必须同时满足每个可用 $D$ 的条件。这里的 $T_0$ 暂指展开中两两乘积的公因子。

**离散展开。** 在任意交换环，非空有限族满足 $T_0\mid y_i y_j$（$i\ne j$），且 $\beta-\alpha=rJ,\ \beta Q-\alpha P=r\gamma$。则有
$$
 \beta\prod_i(Y+Qy_i)-\alpha\prod_i(Y+Py_i)
 =r\left(Y^{h-1}(JY+\gamma\sum_i y_i)+T_0 V\right).
$$
二项以上的混合项都含 $T_0$，权重差由递推 $J_{s+2}=(P+Q)J_{s+1}-PQJ_s$ 保证含 $r$。此处无需 $r$ 可逆。见 [RayTailExpand](../LeanSmallProblems/Erdos677/RayTailExpand.lean)。

**消去内容。** 用 $y_i=N c_i^2,\ T_0=N^2D^2$，$N=(G/\gcd(G,L_*))^2$。按[本原多项式 §2](erdos677-primitive-link.md)先除去 $N\gcd(N,H)$，贝祖等式给出单位首系数。经 [RayTailNormalize](../LeanSmallProblems/Erdos677/RayTailNormalize.lean)、[RayTailPrimitive](../LeanSmallProblems/Erdos677/RayTailPrimitive.lean) 传给本原部分。[RayTailScale](../LeanSmallProblems/Erdos677/RayTailScale.lean) 对 $k\ge2,\ q\le p,\ \alpha<\beta$ 和可用 $D$，无需碰撞即给出
$$
 F(X)=uX^a(X-R)+S V(X),\qquad (u,S)=1
$$
的存在式，足以令 $\ell\mid S,\ \ell\nmid R$ 时 $\ell\nmid F'(R)$。这里仅声称 Lean 的 `linearTail` 形式，逐次幂更强的系数界另见纸笔展开。对 $k\ge3$ 真实碰撞，严格权重差由 `budget_power_gap` 提供，[RayTailCollision](../LeanSmallProblems/Erdos677/RayTailCollision.lean) 去除了附加恒等式假设。

**因子本身。** $k\ge4$ 时 $D\mid c_i c_j$ 对所有不同位置成立就自动无平方因子。素数 $\ell$ 符合这条条件恰当且仅当偏移中相应最高素数幂只出现一次。设 $m_\ell=\ell^{\nu_\ell(L_*)}$，$b_\ell=\operatorname{lcm}(2,m_\ell)$，第一个同奇偶正倍数 $w_\ell$ 在偶 $k$ 时为 $m_\ell$，奇 $k$ 时为 $b_\ell$。第二个倍数 $w_\ell+b_\ell\ge k$ 给出确切门槛。再加与 `jointCoeff` 和 `sqUnit` 的互素条件便得到 $D_\star$ 的显式素数乘积。见 [RayPairAuto](../LeanSmallProblems/Erdos677/RayPairAuto.lean)。只有一个偏移时两两条件为空，不能省略限制。

## 5. 一个分母同时决定零侧和全部单位侧

这是对单个真实反例直接有效的部分。设 $k\ge3$，假设发生碰撞，$gt=G$，$x=t^2$。对任意自然数 $z$ 有
$$
 \boxed{S\mid xz\quad\Longleftrightarrow\quad(gD)^2\mid C_k z}.
$$
证明沿用[零侧消去](erdos677-branch.md)的 $\delta=\gcd(H,N)$。因 $D$ 与 $H$ 互素，$S=ND^2/\gcd(ND^2,H)$，故左边等价于 $ND^2\mid t^2Hz$。同乘 $\gcd(G,L_*)^2$ 后消去 $t^2$，再利用 $L_*/\gcd(G,L_*)$ 与 $ND^2$ 互素，可把右侧的 $\gcd(G,L_*)^2$ 换成 $L_*^2$。把两端各自约到既约，允许的 $z$ 的最小正值必须相等，得
$$
 \boxed{b=\frac{S}{\gcd(S,x)}
    =\frac{(gD)^2}{\gcd((gD)^2,C_k)}}.
$$
见 [RayLengthBlock](../LeanSmallProblems/Erdos677/RayLengthBlock.lean)。$z=1$ 只看到 $b=1$ 与否。保留所有 $z$ 则能读出每个素数的精确缺额
$\nu_\ell(b)=\max(0,2\nu_\ell(gD)-\nu_\ell(C_k))$。该公式中 $G$ 已消失。

由[整块分解](erdos677-branch.md)有 $S=ab,\ a\mid x,\ b\mid x-R,\ (a,b)=(b,x)=1$。故每个正 $M\mid b$ 都有 $(M,R)=1$，§4 给 $(M,F'(R))=1$，不要求 $M$ 是素数。由 [RayBlockLift](../LeanSmallProblems/Erdos677/RayBlockLift.lean)
$$
  x<M^{2^j}\qquad\Longrightarrow\qquad
  x=\operatorname{liftRead}(F,(M,R),j).
$$
每个这样的读数同时成立。若 $b>1$，可直接取 $M=b$，免去素因数分解。$b=1$ 时没有满足精度要求的 $M$，这时回到 $(gD)^2\mid C_k$ 和 $(g/\gcd(g,L_*))^4\mid J$。两项都是必要条件。

**怎样用在单个候选上。** [高度下界](erdos677-low-gap.md)在纸笔上从单向整除推出 $m>k^2$，用到外部有限素数间距记录。[RayBandHeight](../LeanSmallProblems/Erdos677/RayBandHeight.lean) 已在 Lean 中把更弱的 $k^2\le3m$ 接到既约方向上的 `readScale`。据此把上式中的 $g$ 全部换成只依赖 $k,A,B,p,q$ 的读数，任何一个指定约数读数不同便由 `read_block_reject` 否定碰撞。这里不要求 $S>U$，也没有小分母例外。只看 Lean 时保留高度假设。若本来就给出了两个起点，`collision_every_lift` 直接用它们的 $g$，连高度假设也不需要。

## 6. 任意精度的两点判据与整族上界

固定 $F,S,R$ 且 $S>0$，要求 §4 的 `linearTail`。对两个候选 $0<x<y$，假设已有 §5 的整块分解，分别记单位侧为 $b_x,b_y$，$t_0=\gcd(b_x,b_y)$。无需假定任一为精确根。每个素数幂 $\ell^f\Vert S$ 要么整块进入 $x$ 或 $y$ 的零侧，要么同时进入单位侧。后一种情形，$\ell\nmid xy$。因此
$$
 \frac S{\gcd(S,xy)}
 =\frac S{\gcd(S,\operatorname{lcm}(x,y))}
 =t_0 .
$$
对任意 $e\ge0$ 有[精确等价](../LeanSmallProblems/Erdos677/RaySplitGap.lean)
$$
 \boxed{\begin{aligned}
 S^e\mid (xy)^e(y-x)
 &\iff S^e\mid\operatorname{lcm}(x,y)^e(y-x)\\
 &\iff t_0^e\mid y-x
 \iff t_0^e\mid F(y)-F(x).
 \end{aligned}}
$$
前两步按整块消去，最后一步用 §3。$e=1$ 时两点已经同余于 $R\bmod t_0$，故恢复旧的三次界 $4S\le y^3$。$e>1$ 要求新精度，需要另行验证。若 $y\le U$ 且通过该精度，则对 $e\ge1$ 还有纸笔界
$$
 S^e\le U^{2e+1}\frac{e^e}{(e+1)^{e+1}} .
$$
事实上令 $s=x/y$，最大化 $s^e(1-s)$ 即得。在 $t_0=1$ 时共同同余恒真，任何更高精度都无法通过这条共同约束继续排除。

**有限精度已足够。** 对 $r\ge1$ 个互异候选 $0<x_i\le U$，只要求每个共同单位素数 $\ell$ 上，两个函数值在某个 $\ell^{e}>U$ 下相同。充分的单点条件是各自在单位侧的相应精度为零。由 §3 得该素数幂整除两点距离，矛盾。所以 $b_i$ 两两互素。写 $S=a_i b_i$，得
$$
 \prod_i b_i\mid S,\qquad
 S^{r-1}\mid \prod_i x_i,\qquad
 S^{r-1}\le U^r,\qquad
 r\le\omega(S)+\lfloor U/S\rfloor .
$$
中间的整除来自 $\prod_i a_i=S^r/\prod_i b_i$。末项来自 $b_i>1$ 的每个候选独占至少一个素因子，$b_i=1$ 只容许 $S$ 的正倍数。见 [RaySplitMass](../LeanSmallProblems/Erdos677/RaySplitMass.lean)、[RayPrecision](../LeanSmallProblems/Erdos677/RayPrecision.lean)。对无限指标集的不同取值仍可取任意有限子集，故同一上界有效。重复的指标没有数量界。

特别地，两个候选必满足 $S\mid xy$，从而 $S\ge U^2$ 就有唯一性。这里的额外精度和整块分解不可从原二次同余无条件推出。若还满足 §5 的分母公式，则两两互素等价于
$$
 \big(D\gcd(g_i,g_j)\big)^2\mid C_k\qquad(i\ne j).
$$
这是因为 $\min((a-c)_+,(b-c)_+)=(\min(a,b)-c)_+$，逐素数代入即得。这一纸笔推论把多点条件改写成同一个长度量。原题并不提供第二个互异候选，因而无法仅凭此式排除第一个。

**二次阈值的极限。** 任取 $N\in\mathbb N$，置 $u=2N+1,\ v=u+1,\ x=u^2,\ y=v^2,\ U=y,\ S=xy,\ R=x+y$。有
$$
 F(X)=(X-x)(X-y)=X(X-R)+S,\qquad (N+1)S>NU^2 .
$$
两个正平方均为精确根，满足整块分解，通过所有同余精度。即使要求平方根整除共同的 $G$，也可取 $G=uv$。故在此放宽模型中，任意固定常数 $c<1$ 都不能将阈值改为 $S\ge cU^2$。见 [RayPrecisionSharp](../LeanSmallProblems/Erdos677/RayPrecisionSharp.lean)。该反例没有真实区间的有序乘积结构，不能视为原题反例。若保留整数间距还有 $xy\le U(U-1)$，这里的最佳性只指二次项系数。

## 7. 回到原问题

1. 本轮真正直接缩小起点范围的是独立的[交长筛](erdos677-low-gap.md)。单向整除便要求 $m>k^2\max\{1,\log^2(m/k)/100\}$，真实碰撞还要求 $n>k^2/5$。这覆盖原先小分母的高度缺口。解析估计和外部有限记录仍是纸笔输入。
2. 取 $k\ge3$ 的真实周期系数和既约中心方向。双侧读数在上述高度内固定 $g$。本轮去掉了本原多项式的额外恒等式假设，且从任取一个可用素数加强到每个指定约数。若 $b>1$，任何一次不相容即可排除。若 $b=1$，提升法给不出额外约束。即使 $b>1$，也不能假定必有一次失败。
3. 不依赖提升法的另一条路线是对方向筛继续保留大小信息。对每方向的重合长度用积分计费能改进面积项，但仍有每个方向一次的端点误差。当前证明的该项为 $2U_{\rm dir}^2/m$，其中 $U_{\rm dir}=(m+k)/h_{\rm cut}$。在 $m/(k^2\log^2(m/k))$ 无界时会丧失控制。值得直接研究带权总量 $\sum_{u,v}\log\binom{b_{uv}}{r_{uv}}$ 的上界，利用同一大素数幂不能任意重复分配的事实，而非再次提高单点恢复精度。
4. 与[旧文献核对](erdos677-literature.md)对照，Farhi–Kane 给出周期输入，Danesh–Bianchetti 定理 26 已用平方斜率和整除约束。这里使用互补平方 $x=(G/g)^2$、精确分母与共同单位侧。差商、贝祖消元、素数幂提升均为标准工具。本文没有对这些工具或所推结论作首创声明。新采用的 Visser 与 Dusart 的具体命题、适用范围在高度笔记列明。

**仍缺的命题。** 对每个通过真实系数、奇偶、分离和双侧界的唯一读数，证明至少一项必要条件失败，或另证 $AP_m\ne BP_n$。提高多点分离精度只能改善候选数。原始目标要求候选数为零。
