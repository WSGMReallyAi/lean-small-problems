# Erdős 677 的终止性、递降障碍与跨位置计数

2026-12-28。本轮暂停收紧局部估计。取 $m,n,k\in\mathbb N$，$k>0$，$d=m-n\ge k$，$m\ge n+k$。记
$$
 I_x(k)=[x+1,x+k]\cap\mathbb N,\quad M_x(k)=\operatorname{lcm}I_x(k),\quad
 L_r=\operatorname{lcm}(1,\ldots,r),\quad C_D=L_{2D-1}
$$
（空表的值为一，$D=0$ 时取 $C_0=1$）。原目标 [StatementFC](../LeanSmallProblems/Erdos677.lean) 要求在全部这些输入上 $M_m(k)\ne M_n(k)$。

**结论。** 尚无证明保证排掉全部反例。已证明会停的几种过程都容许真碰撞以终点形式保留下来。本轮给出两个严格障碍，分别针对有限精度的联合检验以及仅用原项做递降。另一条路线把任意多素因子对应的窗口计数精确降到一阶和二阶。所缺的跨位置不等式列在 §5。本轮没有排除新的真实反例类，也没有运行候选枚举。

## 1. 哪些过程有终止证明

| 范围与方法 | 已知结论 | 尚缺的推论 |
| --- | --- | --- |
| 指定 $m>n$，所有 $1\le k\le d$ | [EscapePair.criterion](../LeanSmallProblems/Erdos677/EscapePair.lean) 从长度一出发，$d$ 步足以判定。对偶收缩也成立 | 若无解则越过 $d$，有解时可停在正长度。须统一排除后一种终点 |
| 指定起点，公共整数递降 | [EscapeTerminal](../LeanSmallProblems/Erdos677/EscapeTerminal.lean) 从 $C_d$ 开始，每次变化至少减半，至多 $\lfloor\log_2 C_d\rfloor$ 次变化。任何真碰撞值都始终整除当前整数 | 不动点可以承载正长度真碰撞。终点恒为一等价于原题 |
| 任意 $D$，同时允许 $d\le D$ 的一切长度、起点 | 本轮 [StopSlice.mem_cases](../LeanSmallProblems/Erdos677/StopSlice.lean) 给出完整有限集合。§2 还有共同的充分精度 | 仍须证明每个 $D$ 的返回集合都空 |
| 给定长度与高度上限，或指定一张有全表大小条件的矩阵 | [Height.solve_iff](../LeanSmallProblems/Erdos677/Anchor.lean) 与[联合求解](erdos677-joint-search.md)给出精确判定或唯一候选 | 需要所有可能矩阵上的无解证明。候选数为一也不足够 |
| 特殊因子分布、辅助式降次 | [ContactTotal.stop](../LeanSmallProblems/Erdos677/ContactTotal.lean) 需 $d=ur$，$\omega(u)<k$，$r^{2e}\le d$，$e=1+k(k-1)/2$。[余式降次](erdos677-contact.md)有相应幂次条件 | 降次得到辅助式，给有限性也仍有低处。不能推断所有反例进入这些条件 |
| 按公共值 $G$ 作强归纳 | [SpectrumDescent](../LeanSmallProblems/Erdos677/SpectrumDescent.lean) 的两处同标号冲突给出 $G/p<G$ 的碰撞。保证反复应用必停 | 最小反例可以没有重复标号。仍需无重复时的矛盾或另一种必可执行的递降 |
| 按间距下降 | [反射根](erdos677-reflection.md)在满足共享条件的分支给出更小间距或矛盾 | 没有从每个正向碰撞产生适合反射根的定理 |
| 固定形状或固定 $k\ge3$ | [Siegel 路线](erdos677-mirror-tests.md)为外部整点定理加纸笔推导，可得定性有限性 | 定性有限性本身没有给出何时已搜尽的有效标准 |
| 有效高度 | [Wang 的预印本与本库接口](erdos677-literature.md)对 $k\ge7$ 有外部输入。[有效 abc 路线](erdos677-abc-center.md)对 $k\ge3$ 还用纸笔的 Belyi 构造和证书存在性。Lean 只核验带前提的传递 | 即便接受输入，也只是给每个 $k$ 一个可算的 $H(k)$。没有证明高度以下皆空，更没有用有限步处理无界的 $k$ |

这里要区分三件事。一个算法对任意给定 $k$ 都会返回有限列表，可以用一个关于 $k$ 的全称定理证明。但还需要证明返回值恒为空。倘若能用同一个证明给出对任意 $k$ 的空性，就足够了，无需再要求大小独立于 $k$ 的共同截止值。单纯循环 $k=1,2,\ldots$ 无法从此前的空列表推出下一项为空。

## 2. 按间距一次覆盖所有长度

若两段同值，每个最高素数幂都整除两个不同成员之差，后者在 $[1,2d-1]$ 内。因此
$$
 M_m(k)=M_n(k)\mid C_d\mid C_D,\qquad m+1\mid C_D,\qquad 1\le k\le d\le D .
$$
[StopSlice.casesUpTo](../LeanSmallProblems/Erdos677/StopSlice.lean) 将有限高度判定器与 $1\le k\le D$ 及 $m-n\le D$ 组合。成员定理为双向，包含 $n=0$、$k=1$ 以及 $d=k$。不需要外部高度定理。运行它只会回答这一有限范围的问题。

**为检验终止性而指定的一组筛选。** 以下取 $k\ge2$，长度一已经证明。设 $P_x=\prod_{i=1}^k(x+i)$，$f_x=P_x/M_x$，$A:B=f_n:f_m$ 既约。把 $x+i$ 写成 $a_{x,i}R_{x,i}$，其中 $a_{x,i}$ 只含不超过 $k$ 的素因子，$R_{x,i}$ 的素因子均大于 $k$。再写
$$
 g_{ij}=\gcd(m+i,n+j),\quad U_{ij}=g_{ij}/\gcd(g_{ij},L_k),\quad
 Z_{ij}=\text{由 }U_{ij}\text{ 的所有大于 }k\text{ 的素因子及其重数给出的乘积}.
$$

[StopSlice.Check](../LeanSmallProblems/Erdos677/StopSlice.lean) 对合法位置检验下列条件。

* 两侧 $M_m,M_n$ 分别整除实际间距给出的 $C_d$。
* $A<B$，且 $A\prod_i a_{m,i}=B\prod_j a_{n,j}$。
* 真实表的全部 $k^2$ 条[雅可比符号十字等式](../LeanSmallProblems/Erdos677/CrossMatrix.lean)成立。
* $R_{m,i}\equiv\prod_j Z_{ij}$ 和 $R_{n,j}\equiv\prod_i Z_{ij}\pmod q$ 同时成立。

[StopPath.stage](../LeanSmallProblems/Erdos677/StopPath.lean) 取 $q=L_r$，再要求 $M_m\equiv M_n\pmod q$。不要求 $B$ 中预先有某个素因子。没有把所有已知全局条件都装进这个筛选。

**共同精度定理。** 若 $d\le D$ 且 $q>C_D$，仅 Check 就等价于真实碰撞。事实上即使没有碰撞，$\prod_j Z_{ij}\mid m+i$，由 [CutGrid.factor](../LeanSmallProblems/Erdos677/CutGrid.lean) 和 $Z_{ij}\mid U_{ij}$ 得到。另一侧对称。各行列同余的两边都小于 $q$，所以全部提升为等式。总乘积相等后，[SymbolBarrier.criterion](../LeanSmallProblems/Erdos677/SymbolBarrier.lean) 用小素数部分的平衡恢复原等式。逆向由真实行列分解得到。十字条件对这一步充分性并非必需。特别地，$r>C_D$ 时 stage 也是精确判定。这里给的是足够精度，未作最优性主张。

## 3. 每个有限阶段都有假阳性，且不同精度相容

**定理。** 对每个 $k\ge4$，可以先固定 $u,p$，$p$ 是 $k/2<p<k$ 的素数，$u+1+k=2p$。两段 $I_{u+1},I_u$ 重叠且最小公倍数相等。此后对任意 $q>0$ 和任意 $N,H$，存在 $m,n$，同时有

$$
\begin{gathered}
 n>N,\quad d>N,\quad d\ge k,\quad \mathrm{Check}(m,n,k,q),\quad
 M_m\ne M_n,\quad M_m\equiv M_n\equiv M_u\pmod q,\\
 (m,n)\equiv(u+1,u)\pmod q,\qquad (f_m,f_n)=(f_{u+1},f_u),\\
 \min_{ij} Z_{ij}>H,\qquad \min_{ij} U_{ij}>H .
\end{gathered}
$$

每项的小素数部分与种子完全相等，大素数部分及所有 $Z_{ij}$ 与种子模 $q$ 相等。一个种子用于所有精度，不能把这些整数实现看成同一对整数。取 $q=L_r$ 后前后记录自动相容。

**构造与边界。** [StopTrace](../LeanSmallProblems/Erdos677/StopTrace.lean) 和 [StopCoherent.realize](../LeanSmallProblems/Erdos677/StopCoherent.lean) 复用[已有重叠构造](erdos677-symbols.md)。先把精度放大到 $f_{u+1}f_u q$，以便通过 $P_x=f_x M_x$ 消去损耗。沿保持原表的方向移到两段分离，随后逐格取与该格两项成比例的方向，同时传递此前全部记录。最后对当时的起点 $(a,b)$ 沿 $(a+k+3,1)$ 作足够大的整倍平移。这个方向不平行于任何格，保持交叉公因数却使第一行的整数等式失效，并使 $m+k<2d$。两段这时自动逐项整除 $C_d$。此处的高度比例是构造的一部分，未主张它也满足其他高度带、精确行列等式、所有全局窗口界或任意另加的条件。

对任意固定 $H$，有限次自适应选择精度，取所问精度的最大值即可有共同实现。若要有固定整数实现这份种子的全部记录，则所有模数都迫使 $m=u+1,n=u$，违反分离。[StopPath.runs、invalid、obstruction](../LeanSmallProblems/Erdos677/StopPath.lean) 说明仅在该有限记录不再有无界实现时才允许停机的策略，不能在所有继续步骤上严格降低良基量。允许读取整个起点后按实际间距选择精度的过程不受此限制。

**最小幸存间距。** 任取包含某个 $k\ge4$ 的长度集合 $I$，可取单点或全部长度。定义
$$
 \delta_I(r)=\min\{m-n:k\in I,\ \mathrm{stage}(m,n,k,r)\}.
$$
每个有限阶段都非空，$\delta_I$ 单调不减。每个阶段之后还会有真正删掉某个候选的阶段。即便如此，一个始终存在的真实碰撞也可能把最小值永久固定住。

[StopGap.test、stable、alternatives](../LeanSmallProblems/Erdos677/StopGap.lean) 给出
$$
 r>C_D\quad\Longrightarrow\quad
 \left(\delta_I(r)\le D\ \Longleftrightarrow\
 \text{存在长度属于 }I\text{ 且间距不超过 }D\text{ 的真实碰撞}\right).
$$
若左式成立，取达到最小值的点，用 §2 即得真碰撞。任何真碰撞通过所有筛选，所以此时它也是最小真实间距，之后恒定。若没有碰撞则 $\delta_I(r)\to\infty$。这是数学上的最小值，Lean 用非计算定义，未声称对任意集合 $I$ 有算法。对照组 [control](../LeanSmallProblems/Erdos677/StopGap.lean) 取 $I=\{4\}$，由库内长度四定理，所有有限阶段都非空，交集为空，最小值趋于无穷。这里的交集只要求普遍必要条件 stage，不要求起点模拟种子。

对 $I=\mathbb N$，发散恰等价于原题。该二择一给出识别终止论证是否充分的标准，尚未给出独立强迫发散的原理。

## 4. 何种递降即使允许换组也无法移动

假定 $k\ge2$ 且全部 $U_{ij}>h$。从原来 $2k$ 项里任取不交的两组 $A,B$，第一组非空。允许删项、交换位置和任意混合两段。每个被选项 $x$ 可以独立选 $1\le a_x\le h$，要求 $f(x)=x/a_x$ 是整数。此节 $f$ 专指变换，区别于周期损耗 $f_x$。

**刚性定理。** 若两组变换后的最小公倍数相等，则原分组必完整保留，至多交换左右。若每组变换后的最大值与最小值之差都小于 $k$，则每个 $f(x)=x$。无需预设新的两组等长、互不重值或连续。特别是不能产生长度不超过 $k$ 的严格更小反例。

1. 对异侧 $x,y$，令 $g=\gcd(x,y)$。若 $\gcd(f(x),y)\mid L_k$，就有 $g\mid a_x L_k$，从而 $U_{ij}\mid a_x$，矛盾。因此有素数幂 $q>k$ 同时整除 $f(x),y$。它在原来两段中分别只可能出现在 $x,y$。若 $x\in A$，相等迫使 $q$ 被 $B$ 中某项的像携带，该项只能是 $y$。由完整二部图强制两组。若只看非空真子集，跨越删留边界的边还会产生仅出现一次的素数幂。
2. 每行或列的格子乘积整除相应的原项，即 $\prod_j U_{ij}\mid m+i$ 和 $\prod_i U_{ij}\mid n+j$。因此
   $$
       y\ge(h+1)^k>h^2(k-1).
   $$
   后一个不等式从 $k=2$ 归纳即可。
3. 若同段 $x=a f(x), y=b f(y)$ 且 $a<b$，则
   $$
     (b-a)f(y)=y-x+a(f(x)-f(y))\le (a+1)(k-1)\le h(k-1).
   $$
   所以 $y\le h^2(k-1)$，矛盾。约数在每段恒定，又因有两个相邻整数，只能为一。

[StopSupport.proper、no_child、high](../LeanSmallProblems/Erdos677/StopSupport.lean) 与 [StopRigid.split、rigid](../LeanSmallProblems/Erdos677/StopRigid.lean) 已核验。由 [ContactDense.uniform](../LeanSmallProblems/Erdos677/ContactDense.lean)，每个固定 $k,h$ 存在阈值，超过阈值的假想真碰撞必满足这里的稠密前提。没有证明真碰撞达到该高度，亦没有给出对所有高度的稠密性。§3 的非碰撞族证明稠密前提本身在真实整数区间上并非空条件。

另有一个对长度迭代的直接结论。若 $U_{ij}>1$，格子 $(1,k)$ 强制从一开始的覆盖步 $F(1)\ge k$。若长度 $k$ 碰撞，单调性便给出所有 $1\le t\le k$ 都有 $F(t)=k$。否则 $F(F(1))>k$。这是 [StopSupport.dichotomy](../LeanSmallProblems/Erdos677/StopSupport.lean)，越过 $k$ 仍未必越过 $d$。

这个障碍不涉及引入全新整数、按点选择任意大的约数、改变长度上限或使用整张表上的额外算术关系。整条曲线上统一换元的限制另见[几何换元审查](erdos677-escape-maps.md)，其中的几何论证是纸笔推导。

## 5. 直接比较两个位置，精确容斥只需二阶

这一部分尝试摆脱候选逐步收缩。固定 $G>0$，一个实现区间的最小公倍数恰为 $G$。它含有唯一的 $Q=2^{v_2(G)}$ 的倍数 $x$。若有两个，则其间或端点会出现 $2Q$ 的倍数，不能整除 $G$。同一 $G$ 的两个实现区间相交当且仅当位置相同，见 [EscapePivot](../LeanSmallProblems/Erdos677/EscapePivot.lean)。取 $1\le x\le G$ 和任意一族正整数闭区间 $\mathcal W$。定义
$$
 F_x(D)=\#\{[a,b]\in\mathcal W:1\le a\le x\le b\le G,\ \forall t\in[a,b],\ t\mid D\}.
$$
$N_x$ 为 $F_x(G)$ 所计窗口中最小公倍数**恰等于** $G$ 的区间数。取全体长度 $w$ 的窗口时，若 $x\mid D$，设 $[x-l,x+r]$ 是 $[1,G]$ 中围绕 $x$ 的连续因数段，则
$$
 F_x(D)=\big(\min(l,w-1)-\max(0,w-1-r)+1\big)_+ .
$$
这里 $w\ge1$，计算用有符号整数。若 $x\nmid D$ 则为零。这条端点计数是从左延长度直接读出的纸笔公式。

**统一的二阶恒等式。** 在 $G$ 的不同素因子上取树 $T$，至多一个顶点时边集为空。置
$$
 S_x=\sum_{p\mid G} F_x(G/p),\qquad
 B_x(T)=F_x(G)+\sum_{\{p,q\}\in T} F_x(G/(pq)).
$$
求和中的 $p,q$ 都是素数。对任意树 $B_x(T)\le S_x+N_x$。而且存在一棵**只依赖于 $G,x$** 的树 $T_x$，同时对所有 $\mathcal W$ 都有
$$
                     N_x+S_x=B_x(T_x).                         \tag{1}
$$
二阶修正仅用 $\max(0,\omega(G)-1)$ 对交集。Lean 直接取 $\gcd(G/p,G/q)$，它对不同素数等于 $G/(pq)$。

**证明。** 令 $E_p$ 是所有含 $x$ 且逐项整除 $G/p$ 的窗口。$G$ 的整除窗口中，所有未实现 $G$ 的窗口恰是 $\bigcup_p E_p$。若一个窗口在 $t>0$ 个 $E_p$ 中，树在这些顶点间最多有 $t-1$ 条边，故一次计数减去边交集计数至少为一。

为了同时取等，暂时允许任意有限批整数 $D_p$ 取代 $G/p$。含 $x$ 且整除 $D_p$ 的窗口在左右端点平面是矩形，允许的左端点组成终段，右端点组成初段。选左端点选择数最少的 $p$，从其余顶点中选右端点选择数最多的 $q$。若窗口同时属于 $E_p$ 和任意剩余 $E_r$，它的左端点对 $q$ 合法，右端点对 $q$ 也合法。因此
$$
 E_p\cap\bigcup_{r\ne p}E_r=E_p\cap E_q .
$$
接边 $pq$，删除顶点 $p$，递归处理其余顶点。每步恰删一个，直到至多一个顶点。等式对任意窗口族取交仍成立，所以同一棵树恢复所有长度。根本条件是左右端点各自的嵌套顺序。若只有普遍的树上界而没有此顺序，就不能保证等号。

[StopTree.telescope、bound、size](../LeanSmallProblems/Erdos677/StopTree.lean) 和 [StopCount.partition、identity、upper](../LeanSmallProblems/Erdos677/StopCount.lean) 已验证上述定理。一般的生成树并集上界与 [David Hunter, An upper bound for the probability of a union, J. Appl. Probab. 13 (1976), 597–603](https://doi.org/10.1017/S0021900200104164) 同属一种方法。用 Crossref 核对了刊目信息与摘要。本文直接证明所用的有限集合命题，未把一般树界或精确容斥主张为首创。精确性使用了左右端点结构，未从该摘要推断。

**足以闭合的全局命题。** 取全体同长度 $w$ 的窗口。对任意 $G>0$、$x\ne y$ 且 $Q\mid x,y$，证明任意两棵树 $T,U$ 都满足
$$
                 B_x(T)\le S_x\quad\text{或}\quad B_y(U)\le S_y.       \tag{2}
$$
由 (1) 也只需检查两棵同时取等的树。[StopCount.statement](../LeanSmallProblems/Erdos677/StopCount.lean) 核验的是 (2) 与原题**等价**。(2) 本身未证。与逐模数方法的差异在于，(2) 中的每个数只靠同一个 $G$ 的真实连续因数段即可计算，无近似或丢失相位。从[长度谱](erdos677-escape.md)还可只比较按整段宽度排序的相邻可用位置，令 $w$ 等于较窄段的宽度。在较窄段 $N_x=1$，需要较宽段在该长度的二阶计数精确抵消。两段宽度相同时不能用严格的宽度差作前提。

**把未证的比较写回真实算术。** 记 $[x-l,x+r]$ 为 $G$ 在位置 $x$ 的连续因数段，$q_p=p^{v_p(G)}$，$u_p=x\bmod q_p$。若 $u_p=0$，删去 $p$ 后所有含 $x$ 的窗口消失。否则 $G/p$ 的新左右延长量恰为
$$
 \left(\min(l,u_p-1),\ \min(r,q_p-u_p-1)\right).
$$
因为原段内恰好失去 $q_p$ 的倍数。删去两个不同素因子时，两边分别取两次收缩的最小值。对于位置 $y$，所有余数由同一个整数 $y-x$ 平移得到。特别是可直接把 (2) 化为两组截断线性式的比较。这一步没有用到 $G$ 以下的等长唯一性。仍待证明的是两个完整因数段的实际长度与这组同时平移的余数能强迫一边精确抵消。这里的端点公式为纸笔推导。

## 6. 为什么不能仅对较小公共值作归纳

(1) 中的 $F_x(G/p)$ 计入一切整除窗口。即便所有较小公共值的等长实现都已唯一，也没有给出不同位置上这些**整除**计数的联合关系。以下构造检验能否只靠归纳假设、树恒等式和全表连通性补上这一步。

**纸笔反例族，故意放松连续整数条件。** 给定任意 $k\ge2$ 和 $h\ge1$，取 $k^2$ 个不同的奇素数 $p_{ij}>\max(k,h)$。令
$$
 R_i=2^{[i=1]}\prod_j p_{ij},\quad C_j=2^{[j=1]}\prod_i p_{ij}.
$$
再取各不相同且均大于 $2\max_i R_i$ 的素数 $t_i$，记 $T=\prod_i t_i$。左段取 $a_i=t_iR_i$，右段取 $b_j=TC_j$，两段分别按值递增排列。因 $T/t_i>2R_i$，故 $2\max_i a_i<T<\min_j b_j$。由 Bertrand 定理可在中间插入一个素数 $s$，满足 $\max_i a_i<s<2\max_i a_i$。这给出长 $2k+1$ 的严格递增正整数列。

两段的最小公倍数同为 $G=2T\prod_{ij}p_{ij}$，每段恰有一个偶数，$s\nmid G$。每个 $p_{ij}$ 只出现在 $a_i,b_j$。两个不交非空子集若最小公倍数相等，则都不能含 $s$，从任一入选项沿这些素数传播，必选完整的两段，且必须按原分组。故**每个小于 $G$ 的值甚至对任意不交子集都没有碰撞**。跨段表仍然每格都有大素数，同一位置的整除窗口仍是矩形，(1) 对按索引取的窗口照常成立。然而在 $G$ 的两个偶数位置上，长 $k$ 的实现数同时为一。

这个变体保留了严格顺序、整除、交叉大素数和全部较小公共值的无碰撞性，破坏了相邻项差为一及素数幂在整数轴上的共同相位。它不反驳原题，也不能说明在真实整数上作强归纳必然失败。它排除的是只用上述保留信息推出归纳步的论证。

## 7. 决策与核验

* **优先研究不同位置的精确比较。** 目标是把同一 $G$ 的两个因数段及 $G/p,G/(pq)$ 的端点联系起来。对每个 $q=p^{v_p(G)}$，从 $G$ 改到 $G/p$ 正好删除 $q$ 的倍数。因此端点收缩距离由 $x\bmod q$ 和 $y\bmod q$ 同时给定，两份余数相差同一个 $y-x$。树边只需取两次收缩的交集。关键问题是能否用这些共同的位移和两段外侧的非因数，证明较宽段的漏项覆盖全部宽度为 $w$ 的窗口。若只对单个位置证明 (1)，则尚无跨位置的信息增益。
* **另一条直接路线是乘积等式的严格过零。** 固定 $k,d$ 和一个允许的周期类 $n\equiv a\bmod L_{k-1}$。令 $A<B$ 取自该类，令 $n_*$ 是类内第一个使 $A P_{n+d}\le B P_n$ 的非负 $n$。因 $\prod_{i=1}^k(1+d/(n+i))$ 严格下降到一，$n_*$ 存在，且只有它可能为根。若能独立证明每个类的首次过零都有 $A P_{n_*+d}<B P_{n_*}$，即可闭合。目前只有单调性与唯一性，等号缺口仍在。无间距限制的重叠种子就会取到等号。故这条路线需要真正使用分离条件和精确的周期相位。参见[已有唯一性](erdos677-state.md)。
* **换元递降的要求。** 真反例须必然产生另一个合法反例，并使同一良基量严格下降，或直接产生矛盾。需说明新项来自哪里、为什么恢复连续整数及同一公共值条件，尤其要越过 §4 及 §6 的障碍。仅能从非终点继续执行不足以证明不存在非平凡终点。
* **当前工作选择。** 暂停以更高模数、更低的固定长度高度界或更多局部检验为主要目标。没有证明所有既有数学路线均不可能成功。当前最明确的空缺是两处真实连续因数段在同一长度上的算术互斥。§5 给出了只用二阶整除计数表述该问题的方法，§6 限定了归纳可使用的信息。

**验证范围。** 九个新增模块共 78 条定理及引理。对新增模块与 [All](../LeanSmallProblems/Erdos677/All.lean) 使用 Lean LSP MCP 的 lean_diagnostic_messages。独立运行 lake build LeanSmallProblems.Erdos677.All 和 lake env lean 检查全部新增声明的公理依赖。只用 propext、Classical.choice、Quot.sound 的子集。MCP 在给出完整响应后有 Python 事件循环清理异常。原题文件第 64 行主声明仍有原有占位，新增证明不依赖该声明。§6 的稀疏反例族、§7 的方向比较及注明的外部输入不在新增 Lean 定理的核验范围内。
