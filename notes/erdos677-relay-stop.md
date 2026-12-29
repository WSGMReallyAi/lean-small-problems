# 677 的外侧检验何时终止，平移增长能否传回指定起点

2026-12-29。接[最小传递模数与共同整数](erdos677-relay.md)、[终止性复盘](erdos677-termination.md)。用户转交学案《给677研究者的反馈_平移方案与最少验收次数》，内含第 9、10、11、13、14、16 份。本文区分三件事，分别是检查何时停、检验保留了哪些信息、停止时能否排除相等。[原始 Erdős #677](https://www.erdosproblems.com/677) 仍未解决。

## 1. 先写清停止时还剩什么

令 $k>0,\ a\ge0,\ d\ge k,\ b=a+d$。用
$$
 M_x=\operatorname{lcm}_{1\le i\le k}(x+i),\quad
 P(x)=\prod_{i=1}^k(x+i),\quad f_x=P(x)/M_x,\quad L_j=\operatorname{lcm}(1,\ldots,j).
$$
记 $A=M_a,\ B=M_b,\ C=\operatorname{lcm}_{|t|<k}(d+t),\ D=\gcd(A,C),\ G=\gcd(A,B)$。其中 $A,B$ 表示两个窗口值，与早期的周期系数分开。整除 $G$ 的每个素数幂都整除两项的正差，故 $G\mid C$ 及 $\gcd(D,B)=G$。

[上一轮第 4 节](erdos677-relay.md)使用一步乘积条件和大小门槛
$$
 \mathcal S:\quad B\le A,\quad (b+1)A<(b+1+k)B,\qquad
 \mathcal B(E):\quad kA\le(b+1+k)E.
$$
外侧点是 $x=b-j$ 或 $x=b+k+1+j$，其中 $0\le j\le k-2$。在该点要求 $\gcd(E,x)\mid L_{k+j}$。记全部要求为 $\mathcal F(E)$。以下三行已经在 Lean 中核验。

| 问题 | 精确结论 |
| --- | --- |
| 从 $D$ 逐点删超额，多久能停 | 每个外侧点至少检查一次后恰好剩 $G$，可重复、可换序。$k=1$ 时空表即完成 |
| 假定 $\mathcal S$，一轮后大小门槛还成立吗 | $\mathcal B(G)\iff A=B$。若不相等，最迟一轮后门槛失败。若相等，从第一步起就没有可删因子 |
| 原题仍需排除什么 | $B\le A,\ A\mid C,\ \mathcal F(A)$ 在同一对真实区间同时成立。这三条合起来恰等价于 $A=B$ |

第三行的原因是后两条合起来等价于 $A\mid B$。问题在于能否在真正实现 $A\mid B$ 的位置上，统一证明整数商 $B/A\ge2$。这个表述用来检查有没有循环论证，本身没有减少未解情形。

## 2. 逐点删除与整批合并

### 2.1 一般整除规则

一条规则 $r=(x,L)$ 要求 $\gcd(E,x)\mid L$。对当前正整数 $E$ 定义
$$
 c_r(E)=\frac{\gcd(E,x)}{\gcd(\gcd(E,x),L)},\quad E\longmapsto E/c_r(E).
$$
遇到失败时 $c_r(E)\ge2$。给定有限规则表 $\mathcal R$，从 $D$ 顺次操作后的值记 $E_*$。另用初始数一次计算 $R=\operatorname{lcm}_{r\in\mathcal R}c_r(D)$。假定

1. 每条规则对 $B$ 成立，即 $\gcd(B,x)\mid L$。
2. 每个 $q=p^i\mid D,\ q\nmid B$ 都有一条规则满足 $q\mid x,\ \gcd(x,L)\mid B$。

则
$$
 \boxed{\quad E_*=\gcd(D,B),\qquad R=D/\gcd(D,B).\quad} \tag{1}
$$
只要满足两条假设，无须指定规则次序和重数。仅用第一条就有 $\gcd(D,B)\mid E_*$ 及 $R E_*\mid D$。

**证明。** 一条规则的超额整除 $u$ 当且仅当 $\gcd(E,x)\mid uL$。若 $E=vE'$ 且 $\gcd(E',x)\mid wL$，则
$\gcd(E,x)\mid \gcd(vE',vx)=v\gcd(E',x)\mid vwL$。
由此凡是通过检验的 $E$ 的因子都被本次删除保留。另一方面，逐步累计删去的倍数 $D/E_*$ 足以补足每个已查点在 $D$ 上的超额。两条整除随即成立。

对任意 $u>0$ 还有
$$
 R\mid u\ \Longleftrightarrow\ \forall (x,L)\in\mathcal R,\
 \gcd(D,x)\mid uL\ \Longleftrightarrow\ D\mid uB.
$$
右推左用 $\gcd(D,x)\mid\gcd(uB,ux)\mid uL$。左推右对每个未进入 $B$ 的 $q$ 取第二条给出的点，有 $q\mid\gcd(ux,uL)\mid uB$。故 $R=D/\gcd(D,B)$。代回前两条整除即得 (1)。不能把各点超额相乘，重叠素数幂会被重复扣除。

对任意 $E\mid D$，输出同样是 $\gcd(E,B)$。因此再查一轮毫无变化。甚至只要附加操作满足
$$
 \gcd(E,B)\mid F(E)\mid E\qquad(E\mid D),
$$
它在该终点上也只能保持原值。这是对一类更新的严格限制，未排除改变区间、改换递降量或使用额外大小信息。

Lean 见 [RelaySweep](../LeanSmallProblems/Erdos677/RelaySweep.lean) 和 [RelayTerminal](../LeanSmallProblems/Erdos677/RelayTerminal.lean)。

### 2.2 外侧点为什么覆盖全部缺层

取 $L=L_{k+j}$。外侧点 $x$ 与任一晚段项距离在 $1$ 到 $k+j$ 之间，故 $\gcd(B,x)\mid L$。反过来，若素数幂 $q\mid\gcd(x,L)$，则 $q\le k+j$。当 $q\le k$ 时它必进入 $B$，当 $k<q\le k+j$ 时，从 $x$ 向内走 $q$ 步就进入晚段。因此每个点还满足 $\gcd(x,L)\mid B$。

每个整除 $D$ 的素数幂 $q$ 分别整除某个 $a+i$ 和某个跨距 $d+t$。相加给出 $q$ 在 $[b+2-k,b+2k-1]$ 的一个倍数。若 $q\nmid B$，倍数只能在外侧。这就验证了 (1) 的全部前提。整轮长度可以取 $2(k-1)$。

在 $\mathcal S$ 下若 $A>B$，则 $A\ge B+G$，所以
$$
 (b+1+k)G\le (b+1+k)(A-B)<kA.
$$
若 $A=B$，则 $D=G=A$，所有删除都停在初值。故“每次真删除至少减半”不能保证发生第一次真删除。见 [RelayRound.sweep、aggregate](../LeanSmallProblems/Erdos677/RelayRound.lean) 和 [RelayExit.final_iff、minimal](../LeanSmallProblems/Erdos677/RelayExit.lean)。

## 3. 学案的验收问题给出两种不同的最少点数

固定 §1 的一对窗口及其 $D,B$，从全部外侧点中选择一部分，允许事先知道它们的关系。成本只数选了哪些点，表选好后要对**所有** $E\mid D$ 有效。若可以直接求 $\gcd(E,B)$，当然无须查外侧。这一成本模型不计选表本身的代价。

给定 $u>0$，要让所选规则准确判定
$$
 [\forall (x,L)\text{ 被选},\ \gcd(E,x)\mid uL]\ \Longleftrightarrow\ E\mid uB
 \qquad(E\mid D).
$$
记 $q_p(u)=p^{v_p(uB)+1}$。**充要条件**是每个 $q_p(u)\mid D$ 至少整除一个被选位置 $x$。必要性取 $E=q_p(u)$，若所有点都漏掉它，则每个 $\gcd(E,x)$ 都是它的真因子，必整除 $uB$，从而整除 $uL$。充分性取 $E$ 中第一个超过 $uB$ 的层，用该点和 $\gcd(x,L)\mid B$ 即得矛盾。

* 只判定 $E\mid B$ 用 $u=1$，命中第一缺层即可。
* 要使所选点的静态超额最小公倍数等于 $D/\gcd(D,B)$，必须且只须对每个 $v_p(D)>v_p(B)$ 命中 $p^{v_p(D)}$。这是让所有 $u$ 的判定都正确。若静态总量正确，对任意 $E\mid D$ 把补偿量放大 $D/E$ 即可在 $D$ 上判定。反过来，对 $E=D$ 取所有 $u$ 即恢复静态总量。对每个缺层 $i$ 取 $u=p^{i-1-v_p(B)}$，它就成为第一缺层。

上述充要条件见 [RelayLayers.detection、rescale、every、recovery](../LeanSmallProblems/Erdos677/RelayLayers.lean)。

**最少点数的图论表达（纸笔）。** 每个待命中的 $q$ 均大于 $k$，故两侧各至多有一个可选点，且至少有一个。单点要求强制选取，记这些点的集合为 $F$。删除所有已覆盖要求，把余下的双点要求连成左右二分图 $\Gamma$。最少点数恰为 $|F|+\nu(\Gamma)$，其中 $\nu$ 是最大匹配数。剩下问题正是最小点覆盖，用有限二分图的 Kőnig 定理。分别放入第一缺层或最高缺层，得到两种最小成本。若只允许每个选中点动态检查一次，恢复终点也需要最高层。若漏掉最高层，其第一缺层在全表至多有两个位置，其中至少一个最高层点已被漏掉。剩下至多一次有效删除，$v_p(x)<v_p(D)$ 且 $v_p(L)\ge v_p(B)$，删不净。若允许同一点反复使用，这个必要性论证不再适用。

**一个手构的真实窗口例子。** 取 $k=4,\ a=47,\ b=70,\ d=23$。早段 $48,\ldots,51$，跨距带 $20,\ldots,26$，晚段 $71,\ldots,74$。得到
$$
 D=2^3\cdot3\cdot5^2\cdot7=4200,\qquad G=2^3\cdot3=24.
$$
第一缺层 $5,7$ 都在 $70$，一个点足够判定。最高层 $25$ 只在 $75$，而 $7$ 在 $70,77$，必须选两个点。$70$ 与 $75$ 对应的超额为 $35,25$，最小公倍数 $175=D/G$。该例显示两种最少点数确实能不同。它不满足全部潜在反例条件，也没有用于估计反例数量。

## 4. 反馈稿中的平移、验收与单点相等

### 4.1 哪些结论能直接用

第 9 份从素数幂层计数计算平移的频率。最小周期与 [Farhi–Kane](https://arxiv.org/abs/0808.1507) 和本库的 [Period](../LeanSmallProblems/Erdos677/Period.lean) 有联系。来稿还论证了每个允许阶的所有原始频率都出现，因而能精确计数最短常系数递推。若 $1/f$ 有 $D_{\rm freq}$ 个非零傅里叶系数，其中 $D_d$ 个频率满足 $\zeta^d=1$，那么 $M_{a+d}-M_a$ 的阶数为 $(k+1)D_{\rm freq}-D_d$。对每个频率，平移差把多项式 $P(a)$ 换成 $\zeta^dP(a+d)-P(a)$，恰在 $\zeta^d=1$ 时降一次。递推可以重建数列，不能单凭阶数排除一项为零。

第 10 和第 16 份的数量必须分开。下表取 $k=7,d=11$，验收指对给定类型的**任意**非负归一权重，只能在选定起点读取准确残差，目标为处处抵消。

| 任务 | 来稿所需的最少数 | 代价单位 |
| --- | ---: | --- |
| 对 $1/f$ 设计固定权重抵消 | 60 | 不同偏移 |
| 对 $\log f$ 设计固定权重抵消 | 9 | 不同偏移 |
| 对每个 $a$ 只保证至少一处增长 | 3 | 不同偏移 |
| 验收 $1/f$ 的抵消式 | 59 | 起点 |
| 验收 $\log f$ 的抵消式，实权重 | 9 | 起点 |
| 验收 $\log f$ 的抵消式，有理权重 | 4 | 起点 |

**纸笔复核。** 三根活跃轴的规模为 $4,3,5$。第一行在模 60 需要所有非常数傅里叶系数消失，故权重均匀。第二行要求各轴均匀边际。规模 4、5 的两列若仅用八行，其二分图由互素性必须连通，从而为树。叶端消元使每条边权都在 $\tfrac1{20}\mathbb Z$ 中，拼不出第三列的 $1/3$。来稿的九行按模 $3,4,5$ 分组，整数权重分别汇到 $20,15,12$，达到下界。第三行的最优性涉及来稿的 60 项表，本文未重跑，后面的定理不依赖这个数。

后三行分别来自 $60-1$、$3+2+4$ 与 $\max(3,2,4)$。实残差的平移空间维数等于非零频率数，取连续同样多的起点给出可逆的范德蒙德矩阵。少取时有非零方向全过，围绕均匀权重作小扰动可保持非负归一。对有理权重的对数式，清分母后按素数唯一分解，一次检验同时给出三根轴上的精确等式。每轴分别用连续四点足够。只在最大轴上扰动、其他轴保持均匀，说明少于四点不够。能直接读系数时可以直接检查边际，不能把这些下界搬到该模型。

第 11 份保持损耗表，把分子的起点改为实数 $z$。当 $f_{a+d}>f_a$ 时，$\prod_i(1+d/(z+i))$ 在 $z>-1$ 上从无穷严格下降到一，恰有一处与损耗比相同。允许改变一次因子及整体放大时还可保证所有输出为正整数。这说明损耗与真实起点之间的对应有用。下文只用真实整数窗口，得到另一类限制。第 13、14 份考察保序改写、权重系数域与联合可行性，影响抵消的成本。只要最终交付的结论仍是某些位置必须增长，下面的适用范围就与使用哪种系数无关。本文没有复核来稿的全部有限表、搜索计数和多方系数例子，未将这些作为 Lean 输入。

### 4.2 所有非负偏移可以一起处理（Lean）

定义两组非负偏移
$$
 I_a=\{t:M_{a+t+d}>M_{a+t}\},\qquad
 S_a=\{t:f_{a+t+d}\le f_{a+t}\}.
$$
取损耗的任意正周期 $T$，例如 $L_{k-1}$。由于 $P$ 严格增加，总有 $S_a\subseteq I_a$。反向有一个同时作用于**全部**非负偏移的结论
$$
 \forall a,H\quad\exists x\ge H,\qquad x\equiv a\pmod T,\qquad I_x=S_a. \tag{2}
$$
原稿第 10 份在有限表上把每个下界同时超过，这里给出与偏移无关的界。对 $n\ge1$，归纳得
$$
 (n+c)^k\le n^k+(1+c)^k n^{k-1}.
$$
归纳时把 $(n+c)^{k+1}$ 分为 $n(n+c)^k+c(n+c)^k$，前项用归纳假设，后项用 $n+c\le(1+c)n$。若 $n>k!(1+d+k)^k$ 且 $f_{n+d}>f_n$，由 $f_n\mid k!$ 得
$$
 f_nP(n+d)\le f_n(n+d+k)^k
 < (f_n+1)n^k\le f_{n+d}P(n).
$$
于是 $M_{n+d}<M_n$。取 $x$ 同余且超过这个界，就能同时对 $n=x+t,\ t\ge0$ 应用。式 (2) 还给出所有其余位置均严格下降。

对任意随 $a\bmod T$ 变化、关于偏移集合向上单调的命题 $\Phi$，因而有
$$
 \boxed{\quad
 [\forall a,\ \Phi(a,I_a)]\ \Longleftrightarrow\
 [\forall a,\ \Phi(a,S_a)] .\quad} \tag{3}
$$
左推右用 (2)，右推左用包含关系。例如 $\Phi$ 可以要求与任意给定的无限集合相交，也可以要求命中至少若干处，或者同时满足任意多条这类要求。对固定 $a$ 的单独结论、依赖绝对高度的前提、增长幅度、精确乘积等式，不能直接使用 (3)。

若 $M_{a+d}=M_a$，则必有 $f_{a+d}>f_a$。此时 $S_a$ 与全部 $t\equiv0\bmod T$ 的偏移不交。故任何保证每个起点都有某处增长的平移表，在所有损耗上升的起点，都能找到**避开目标周期类**的增长位置。甚至删去所有损耗上升处，上述全称的单调结论依然成立。该结论没有证明所有平移方法均无效。若从原始碰撞还能证明新的非增长传递，迫使一整组偏移同时不增长，则仍可能与 (3) 矛盾。

见 [RelayGrowth.realize、monotone_iff、anywhere、elsewhere](../LeanSmallProblems/Erdos677/RelayGrowth.lean)。

## 5. 真实区间同时保持平移读数与外侧终点

### 5.1 改变晚段，先固定一个全覆盖样本

取固定早段 $a$ 和 $k$，任意有限素数集 $\Sigma$，令
$$
 H_x=(k-1)!/f_x,\qquad
 \mathcal P(a,d):\quad A\mid B,\quad
 v_p(A)=v_p(B)\quad(p\in\Sigma\cup\{p:p\mid C\}).
$$
这里 $C$ 随 $d$ 变化。对任意标号 $h$，存在任意高的 $b=a+d$ 使 $d\ge k,\ \mathcal P(a,d),\ H_b=h,\ B>A$，当且仅当
$$
 k\le a+1,\qquad h\in\mathcal H_k(A).
$$
$\mathcal H_k(A)$ 是[共同整数与最高差分第 2 节](erdos677-pascal.md)的合法标号集，代码为 [PascalPack.labels](../LeanSmallProblems/Erdos677/PascalPack.lean)。具体地，令 $U=L_k/k$，要求 $h\mid U$，且每个 $p\mid U$ 满足 $v_p(U)\le v_p(h)+\operatorname{free}(k,p,v_p(A))$，其中 free 是此前算出的自由层数。

若 $a+1<k$，晚段首项 $b+1$ 同时在跨距带内，匹配强迫 $b+1\mid A$，故高度有界。若 $a+1\ge k$，晚段与跨距带分离。任何同时整除 $B,C$ 的素数都整除一个介于 $1$ 与 $a+2k-1$ 之间的差。于是只须把这批小素数全部加入既有的有限匹配构造，便能同时处理变化的 $C$。反向，$A\mid B$ 导致 $A=G\mid C$，故对 $U$ 的素因子匹配，标号只能是合法值。

在所有这样的样本上，$D=G=A$，外侧无处可删，$\mathcal B(D)$ 也成立。但 $B>A$，它们都没通过 $\mathcal S$ 的第一项。对每个 $k\ge4$ 可以把 $a$ 取为任意大的 $L_k$ 倍数，此时 $H_a=U$。用 [PascalTwo.both](../LeanSmallProblems/Erdos677/PascalTwo.lean) 取 $k/2<p<k$ 使 $U/p$ 也合法，指定 $H_b=U/p$，还能强制 $f_b>f_a$。

固定 $a,k,h$ 后，若某个早一些的晚段已经覆盖 $A$，此后同标号的晚段都严格超过 $A$。这是因为 $M_b=k\binom{b+k}{k}H_b$。仍需排除**首次**覆盖取等。参见 [RelayTrap.unbounded、still](../LeanSmallProblems/Erdos677/RelayTrap.lean) 和 [RelayExit.witnesses、first](../LeanSmallProblems/Erdos677/RelayExit.lean)。

### 5.2 固定间距，保留任意指定的同余精度

对任意真实 $a,k,d$，给定 $Q>0$。把起点改为充分大的
$$
 x\equiv a\pmod{L_{k-1}\, k!\, C Q}.
$$
对所有 $t\ge0$ 同时成立
$$
 f_{x+t}=f_{a+t},\qquad M_{x+t}\equiv M_{a+t}\pmod Q,\qquad
 (D_{x+t},G_{x+t})=(D_{a+t},G_{a+t}). \tag{4}
$$
此处 $D_y=\gcd(M_y,C),\ G_y=\gcd(M_y,M_{y+d})$。同余的连续积先保留到模 $k! C Q$，再除去相同且整除 $k!$ 的损耗，因而窗口值甚至模 $C Q$ 相同。截到 $C$ 得到 $D$，再用 $G_y=\gcd(D_y,M_{y+d})$ 得到 $G$。同一个 $x$ 还实现 (2)。要保留额外有限名单上的**匹配真假**，再把模数乘上 [RelayDepth](../LeanSmallProblems/Erdos677/RelayDepth.lean) 的 $\prod_p p^{v_p(C)+1}$ 即可，不要求每个偏移上的指数本身都有统一上界。

对 $k\ge2$ 和充分大的 $x$，有 $C<M_x$ 且 $kM_x>(x+d+1+k)D_x$。只需用连续两项互素，故 $(x+1)(x+2)\le M_x$，取 $x\ge2C+d+k+1$ 即可。见 [RelayLift.lift、overflow](../LeanSmallProblems/Erdos677/RelayLift.lean)。

**合并后的反向构造（Lean）。** 对任意 $k\ge4$、有限素数集 $\Sigma$ 和早段高度下界，先依 §5.1 选定 $a,d$。此后对任意 $Q>0$ 和高度下界，都有一个 $x$ 满足 (4)、$x\equiv a\bmod Q$，并在全部平移处保持 $\Sigma\cup\{p:p\mid C\}$ 上每个匹配判断的真假。两个样本的区别如下。

| 检验 | 起点 $a$ | 起点 $x$ |
| --- | --- | --- |
| 间距、长度、损耗表 | 相同 | 相同 |
| $D_y,G_y$ | 都是 $M_a$ | 都是 $M_a$ |
| 外侧检验 $\mathcal F(D_y)$ | 全通过 | 全通过 |
| 早段是否被晚段覆盖 | $M_a\mid M_{a+d}$ | $M_x>C$，不能被覆盖 |
| 晚段是否较小 | $M_{a+d}>M_a$ | $M_{x+d}<M_x$ |
| 用各自 $D_y$ 的大小门槛 | 通过 | 失败 |

见 [RelaySplit.pair](../LeanSmallProblems/Erdos677/RelaySplit.lean)。量词是先选 $a,d$ 再给 $Q$，允许 $Q$ 依赖前一对窗口。$x$ 随 $Q$ 变化。没有把无穷多种不同精度交给同一个 $x$。两个样本的等值判断均为假，因此它们证实的是**大小顺序不能由这些数据决定**，也排除了把两个代表的单独可行性直接合并，未证明这些数据不能决定原题真假。

## 6. 补回哪条信息可以合并代表

给定 $k\ge2$，仍记 $A=M_a$。设 $Q$ 满足 $kQ\ge A$，$x\equiv a\bmod Q$。只要有一条跨代表的大小约束
$$
 kM_{x+d}\le (x+d+1+k)A, \tag{5}
$$
就必有 $x=a$。不要求 $M_x=A$，也不用任何指数匹配或外侧检验。

证明只用最后两项互素。对任意 $n\ge0$，
$$
 M_n\ge(n+k-1)(n+k)>(n+1+k)n,
$$
因为两边多项式之差为 $(k-2)n+k(k-1)>0$。因此 $ka<A$。在 $n=x+d$ 使用 (5) 并约去 $n+1+k$，得 $k(x+d)<A$。两个起点都在 $[0,Q)$，同余即相等。因 $k\mid A$，可直接取 $Q=A/k$。这里只给出足够的模数，未断言最小性。

这给出一个含两个起点的精确判据
$$
\begin{aligned}
 A=B\quad\Longleftrightarrow\quad
 & A\mid B,\quad \exists x\equiv a\pmod{A/k},\\
 & M_{x+d}\le M_x,\qquad k M_{x+d}\le (x+d+1+k)A.
\end{aligned}
$$
正向取 $x=a$。反向先用 (5) 合并，再用整除和大小。若删除 (5)，§5.2 的两代表定理立即提供每个 $k\ge4$ 的反例，即使在看到 $a,d$ 后再任意增大模数也一样。补回 (5) 做到了唯一对齐，**没有证明满足 (5) 的那个起点永远无法同值**。见 [RelayJoin.glue、criterion](../LeanSmallProblems/Erdos677/RelayJoin.lean)。

## 7. 哪些终止已经无条件，哪些还没有

### 7.1 给早段起点上界，允许长度和间距同时变化（Lean）

只用 $B\le A$、$b\ge a+k$ 就有
$$
 k\le4\cdot16^a,\qquad b<4(a+k). \tag{6}
$$
[RelayBox](../LeanSmallProblems/Erdos677/RelayBox.lean) 以中心二项式递推归纳证明 $16^k\le4k\binom{2k}{k}^2$。结合
$$
 k\binom{2k}k\le k\binom{b+k}k\le B\le A\le L_{a+k}\le4^{a+k},
$$
得 $k16^k\le4A^2\le4\cdot16^{a+k}$。另外由 [QuotientHeights.bound](../LeanSmallProblems/Erdos677/QuotientHeights.lean)，$A\le4^k\binom{a+k}k$，所以
$$
 (b+1)^k\le P(b)\le4^kP(a)\le[4(a+k)]^k.
$$
给定 $a\le N$，对这一整个范围的原题等价于在
$$
 0\le a\le N,\quad 1\le k\le4\cdot16^N,\quad
 a+k\le b<4(N+4\cdot16^N)
$$
内无碰撞。这里给的是可判定的有限范围，没有执行候选枚举，也没有证明盒内为空。该界为证明终止而选，数值很大。

### 7.2 对原题的影响

| 量词或方法 | 目前能保证什么 | 剩余缺口 |
| --- | --- | --- |
| 任意给定一对区间 | 外侧一轮精确到 $G$，再做保持共同因子的删除无效 | 假想碰撞恰在不动点 |
| 给定早段上界 $N$，或给定间距上界 | (6) 或 [StopSlice](../LeanSmallProblems/Erdos677/StopSlice.lean) 提供无条件的有限判定 | 没有对所有上界的空性证明 |
| 固定长度的外部路线 | [Siegel 的整点路线](erdos677-mirror-tests.md)提供定性有限性。[Wang 预印本的接口](erdos677-literature.md)把 $k\ge7$ 的条件性高度输入化为有效范围 | 定性有限性本身不产出可执行截止值。有效高度也没有判定范围内均空。本轮未调用这两项作为证明前提 |
| 平移增长 | (3) 完全刻画以全起点单调增长要求为结论的能力 | 需要额外的、与真实起点相关的非增长传递 |
| 有限精度与两个代表 | (4) 证明单独可行不能合并，(5) 给出可合并的充分条件 | 合并后仍须排除首次覆盖取等 |

**方向选择。** 在当前证据下，停止把重查外侧、增加固定精度、缩短平移表作为主线。若沿学案的建议从相等传递非增长，先审查拟议证明能否推出下述有内容的结论。令 $T$ 为损耗周期，设 $J$ 是全起点增长表。碰撞若只能迫使 $t\equiv0\bmod T$ 的位置不增长，§4.2 已证明所有增长要求都能从别处满足。真正需要覆盖 $J$ 的其余位置，并且要用到整除与同一起点的联系。对任何拟议传递引理，先检查它在 §5 两个代表之间是否可被错误替换。

另一条直接途径是固定早段，在每个合法标号的首次全覆盖处证明晚段多出一个因子。对 $A\mid B$，多出的因子等价于某个 $p^{v_p(A)+1}$ 进入晚段。若另知所有 $p\mid C$ 的最高指数已经匹配，则多出因子的素数必须在 $C$ 之外。若尝试用“必有一个跨距带以外的素因子”作充分条件，必须先限定匹配前提并独立证明该条件，不能把它当作已有结论。**当前没有对所有 $k,a,d$ 保证触发新矛盾或严格递降的机制。** 本轮的主要推进是判定两类路线能读到什么，找到能合并代表的条件，并增加一个多参数有限性定理，没有据此宣称已统一排除新的碰撞分支。

## 8. 来源与核验

* 起点、连续窗口、周期损耗、跨距精度、合法标号及构造沿用本库 [Period](../LeanSmallProblems/Erdos677/Period.lean)、[RelayFlank](../LeanSmallProblems/Erdos677/RelayFlank.lean)、[RelayRange](../LeanSmallProblems/Erdos677/RelayRange.lean)、[PascalShare](../LeanSmallProblems/Erdos677/PascalShare.lean)、[PascalTwo](../LeanSmallProblems/Erdos677/PascalTwo.lean)。与[先前的全表构造](erdos677-relay.md)相较，这次在抬高起点时保持 $d$ 不变，结论涉及所有非负偏移，未同时保持严格一步区间。先前的构造允许 $d$ 改变。二者前提不可混用。
* 用户提供的学案稿启发了 §3 的验收区分及 §4–6 的平移研究。§3 的匹配数表达、具体数例及 §4.1 的频率与验收推导属纸笔部分。未复跑来稿中的枚举，未将其整篇视作已形式化，未作首创性判断。
* 新增 11 个模块及统一入口导入。独立运行 `lake build LeanSmallProblems.Erdos677.All` 通过，`lake env lean` 逐条检查 71 条新增定理或引理，均只依赖 `propext`、`Classical.choice`、`Quot.sound`。Lean MCP 的 `lean_diagnostic_messages` 对全部新文件及统一入口均返回完整、成功、无诊断。两批客户端输出结果后，Python 子进程清理均打印 `Event loop is closed`。原始 [erdos_677](../LeanSmallProblems/Erdos677.lean#L64) 的第 66 行仍有 `sorry`，新结论不依赖该占位。未修改项目研究规则。
