# Erdős 677 的文献重合与可用结论

2026-12-26 核对。研究对象是 $k\ge1,\ n\ge0,\ m\ge n+k$ 且
$M_m=M_n$，其中 $M_a=\operatorname{lcm}(a+1,\ldots,a+k)$。目标是限制
$(m,n)$、完整素数幂分配与约化格表的联合像。每个素数的承载位置、格集和权重允许改变。
以下统一用 $L_k=\operatorname{lcm}(1,\ldots,k)$，记 $L=L_k$，$P_a=\prod_{i=1}^k(a+i)$。
[原题](https://www.erdosproblems.com/677)和[近期提交索引](https://erdosproblemaday.com/problem/677)
均未提供一般解。下表标记的是本次查到的重合范围，不能作为首创性证明。

| 来源 | 与本库的重合和处理 |
|---|---|
| [Farhi–Kane，定理 2.2、3.2](https://arxiv.org/abs/0808.1507) | 连续积除以最小公倍数的周期及逐素数幂分解是已有结果。本库本次独立形式化精确周期的等价式，并接到正反混合检验。 |
| [Danesh–Bianchetti，2026](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) | [全文](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf)命题 2、4、6 涉及公共最小公倍数、素数幂分配和二次同余。定理 19 已排除相邻区间，定理 23 给出 $d\gg_\eta k^{3/2-\eta}$，常数依赖于 $\eta$。已有工作不宜重复声称为原创。 |
| [Julsgaard，长度五、六](https://aixiv.online/pdf/2612.03214) | 预印本声称排除两种长度。[仓库的 Lean 范围](https://github.com/T-Julsgaard/Erdos677#lean)限于曲线约化，未形式化排除全部整点的算术。[对较早版本的复核](https://erdosproblemaday.com/submission/63rdn6)区分了长度六与五。[长度五的两项计算复核](https://erdosproblemaday.com/submission/4t4w3a)并不覆盖完整证明。保留小长度排除为外部输入。 |
| [Kapre，Hexagon 2612.05245](https://hexagonmath.org/2612.05245) | 预印本的引理 3 保留删去精确对齐项后的阶乘，推论 2 给出全长度分离界，命题 5 的逐格估计与本库辅助多项式思路重合。前两节和命题 5 的适用条件不同，详见下文。 |
| [Ethan Cheung Wang，v1.2 定理 3.5](https://doi.org/10.5281/zenodo.25218653) | [预印本](https://isitsolved.com/files/f0ff56401175790a67dbc0e25838c913bc1abad84df25917189e83ca0668f7b9/Erdos_677_Uniform_Effective_Finiteness.pdf)给出 $k\ge7$ 的条件性显式起点上界。已转成整数截止值并接入 solve。 |
| [Alpöge 等的平面曲线高度定理](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/MordellPlaneCurves.lean) | 作为 Wang 的外部输入。[MIT 核验记录](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#MordellPlaneCurvesProved)区分题面文件和证明模块。核验的是通用高度命题，未覆盖本题曲线到该命题的全部转换。 |

检索使用 Exa 与 SciSpace，关键词包括题号、相同最小公倍数的分离区间、乘积曲线、完整素数幂分配、精确周期和有效 Mordell。核对了上述文章的正文或作者给出的计算范围，另经 GitHub 读取平面曲线 Lean 题面。未复算外部搜索，未复审全部代数几何或计算证明。不同长度、逐个对应项具有相同素因子等问题的假设与本题有别。

## 1. 精确周期与两次取样

本库的 $c(a,k)=P_a/M_a$ 等于 Farhi–Kane 的 $g_{k-1}(a+1)$，注意两处偏移。
对 $T>0$，[ExactPeriod](../LeanSmallProblems/Erdos677/ExactPeriod.lean) 给出下列等价条件。

1. 对每个 $a\ge0$，$c(a+T,k)=c(a,k)$。
2. 只对 $a=L-1,L$ 有上式。
3. $L\mid\operatorname{lcm}(k,T)$。

当 $k=1$ 时直接成立。对其余长度，由第三条可读出最小周期是
$\prod_{p\le k,\ p^{e_p}\nmid k} p^{e_p}$，$e_p=\lfloor\log_p k\rfloor$。
当 $k$ 本身是素数幂，该素数的最大层已被 $k$ 吸收。这与原文定理 3.2 用 $k-1$ 表示长度减一相容。
原文定理 2.2 的证明已比较相邻两次取值，不能把这一思路声称为首创。

证明使用每个 $q=p^e\le k$ 的窗口中倍数个数减一。起点从 $L-1$ 变到 $L$ 时，
$q\mid k$ 的层不变，其余每层都下降一。任意平移之后，每层至多下降这么多。
若两次读数都一致，则逐层也必须取到同样的下降量，故每个 $q\nmid k$ 都整除 $T$。
反向由已有的 Period.squeeze 得出。设 $d=m-n,\ X=m+n+k+1$，
若 $\operatorname{lcm}(d,X)$ 是该周期函数的一个周期，则 Period.exclude_mixed 排除相等。
这是原混合排除条件的等价重述，允许不同素数选择不同方向。

## 2. 两种格表的精确转换

沿用本库的行列方向，$g_{ij}=\gcd(m+i,n+j)$，$U_{ij}=g_{ij}/\gcd(g_{ij},L)$，
$W=\prod U_{ij}=M_m/L$。Kapre 第 6 节的行列顺序相反，把其 $W_{ji}$ 记作 $V_{ij}$。
每个素数在公共最小公倍数中的完整幂分配给一个同时含它的格子，得到两两互素的
$V_z\mid g_z$，$\prod V_z=M_m$。不要把文献的单格 $W_{ji}$ 与本库的总量 $W$ 混用。

[Transport](../LeanSmallProblems/Erdos677/Transport.lean) 的 compare、split、weighted 已用 Lean 证明

$$
 V_z=U_z b_z,\qquad \prod_z b_z=L,\qquad
 \prod_z U_z^{e_z}\mid \prod_z V_z^{e_z}
 \mid L^R\prod_z U_z^{e_z}\quad(0\le e_z\le R).
$$

对任意格集 $S$，每个 $V_z$ 都整除 $L\prod_S U$，由互素性其乘积也整除这个数。
将这一上界用于补集，再用全表乘积等式消去，得到 $\prod_S U\mid\prod_S V$。
取单点便得到逐格分解。对任意格集，转换代价只有一个 $L$，与格数无关。
反向任给 $\prod b_z=L$ 并不足以构成完整素数幂分配，还要保留逐格整除与互素性。

**直接用于缺格和删格行积。** Kapre 命题 5 令 $\alpha=(P_m/P_n)^{1/k}$，
要求 $[\mathbb Q(\alpha):\mathbb Q]=k$。该命题独立于文中的分离界有限搜索。
若接受它给出的 $n\le C_* V_z^r$，$r=k(k-1)/2+1$，则 $U_z=1$ 强迫 $n\le C_*L^r$。
Transport.missing 验证了这一步，实常数可向上取整。
命题 5 的第二部分在同一满次数条件及其有效门槛以上给出
$C_0^{-1}n^{1/k-\epsilon}\le V_z\le C_0 n^{1/k+\epsilon}$。
由格集比较，对 $B_*=\min_{i,j}\prod_{b\ne j}U_{ib}$ 有纸笔推论

$$
 \frac{n^{(k-1)(1/k-\epsilon)}}{LC_0^{k-1}}
 \le B_*\le C_0^{k-1} n^{(k-1)(1/k+\epsilon)}.
$$

这限制了删格行积相对于起点的大小。取足够小的正 $\epsilon$ 时，
$k\ge3$ 下 $(k-1)(1/k-\epsilon)>1/2$，所以不能靠这个量级和原有的 $m<2L^5B_*^2$ 直接推出统一起点上界。
本库[任意列集的构造](erdos677-factors.md)也用局部消失阶，但以结式保证不消失。
不能把命题 5 的满次数前提直接删去，或把两边不同的分配定义当成完全一致。

## 3. 分离界带来的指数总量下界

Kapre 定理 1 和推论 2 报告 $d\ge17k+2,\ n\ge89k+5,\ m\ge179k+10$，
以及两段成员的可能比值区间与小分子分母分数的分离。
证明依赖素数区间估计、阶乘比较和外部有限计算。文末说明其 Lean 部分保留了外部输入。
仅采用 $m\ge179k+10$ 这一条即可排除全部低高度反例。低高度上单独的弱幂界和全格通过
是否足够仍是不同的问题。

[Literature](../LeanSmallProblems/Erdos677/Literature.lean) 中的 mass_from_height 无条件证明
对 $k\ge2,\ c\ge1,\ m+k\ge2ck$ 有
$$
 M_m=M_n\Longrightarrow W\ge 3k c^k .
$$
因 $m+i\ge c(k+i)$ 对 $1\le i\le k$ 同时成立，两段积相比有
$\binom{m+k}k\ge c^k\binom{2k}k$。再用 $M_m\ge k\binom{m+k}k$ 和 $3L\le\binom{2k}k$。
因此接受上述分离界即可取 $c=90$，得到 $W\ge3k\,90^k$，
并只在高处用全格通过与弱幂界判定。high_only 将分离界列为参数。

## 4. 有效高度与求解器

Wang 定理 3.5 中，奇数长度用 $e=1,d=k$，偶数长度用 $e=2,d=k/2$。
设 $F_k(t)=\prod_{j=1}^k(t+2j-k-1)=H_k(t^e)$，
则 $F_k(2a+k+1)=2^kP_a$。文中的 $A/B=P_m/P_n>1$ 与本库的系数命名相反。
折叠后得到次数 $d\ge4$ 的曲线。作者用临界值控制普通二重点个数，
给出绝对不可约性与几何亏格至少二，再代入有效 Mordell 上界。

核查外部 Lean 陈述时，mordell_height_max_le 需要次数上界、逐系数高度界和
HasLargeHeight，其中包含不可约性及函数域的 Riemann–Roch 条件。
代入数域 $\mathbb Q$ 后扩张次数为 1，判别式绝对值为 1。
题面中的 statement 带占位，MIT 核验页另列出证明模块、比较器和内核检查。
本库没有导入该外部工程，未在 Lean 中构造本题对应的函数域和亏格见证。
故本次仅使用 Wang 式 (6) 作为明确前提，未引入新公理。

$$
 N_k=(15k)^{4\cdot10^{16}},\qquad \log m<2N_k\quad(k\ge7).
$$

由 $\log8>2$ 可取严格整数截止值 $H_k^*=8^{N_k}$。
Literature.cutoff、solve_all、anchor_all 分别证明起点小于该整数、已有求解器恰好收录全部满足可判定谓词的解、
以及 $B_*\le H_k^*$。最后一条只需取首行，删一格后乘积整除 $m+1$。
这是一个符号上可计算但规模极大的界，没有实际求值或枚举。接受该输入后，应直接用 $m<H_k^*$，
绕经 $B_*$ 再平方会放大搜索范围。

Literature.combined 将小长度排除、分离界与对数上界分成三个显式假设。
在三者下，任意反例同时满足
$$
 k\ge7,\quad 179k+10\le m<8^{N_k},\quad W\ge3k\,90^k .
$$
在上述范围内再检验全部格子和弱幂界即可反推相等。固定 $k$ 的有效有限性仍不能排除所有 $k$。
原问题尚未证明。

## 验证

定向构建 LeanSmallProblems.Erdos677.All 通过。三个新增模块共 17 项定理的公理依赖均限于标准公理。
对三个模块和 All 使用 lean_diagnostic_messages 均为空，MCP 进程退出清理时报事件循环关闭。
未运行数值枚举，未做第三方独立复核。
