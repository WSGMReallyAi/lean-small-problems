# 固定间隔下 aⁿbⁿ 的渐近阶

最新结果见[英文投稿稿](gill-variable-paper.pdf)、[LaTeX](gill-variable-paper.tex)、[文献逐项核查](gill-prior-art.md)与[形式化复现](#最优分差与幂差加强)。早期版本保留当时的验证状态。第三版第 1 页关于一般零间隔问题仍开放的说明有误，Kjos-Hanssen 定理 1.2 已给出三状态上界，新稿已更正。

## 最优分差与幂差加强

[Lean 版本 914d338](https://github.com/WSGMReallyAi/lean-small-problems/tree/914d338f1a91d235da8bb4677847ffdf65a97b59) 对应十页英文稿。有限证明把近似特征向量阈值换成 $1/(448k^6)$。因为 $448=7\cdot8^2$，沿长度至多 $k$ 的环求和后，误差至多 $k\sqrt{7k^2/(448k^6)}=1/(8k)$。相位系数为 896，残差为 897，有限傅里叶证明的端点损失为 2。[GillPower](../LeanSmallProblems/GillPower.lean) 中的 `common_period` 得到 $1794k^7d/(t+1)$，继而推出 `common_period_8193`。Dolzhenko–Spijker 路线给出幂差常数 897，仍只在论文中推导。

[GillOptimal](../LeanSmallProblems/GillOptimal.lean) 用紧参数空间上的连续最小分差证明最大值能达到。对有限字母表、非空竞争集、$k\ge1$ 与 $\delta<1$，有 $A_{P,\delta}(w)\le k$ 当且仅当 $\delta<\gamma^k(w)$。当 $a\ne b$、$n\ge1$、$k\ge2$ 时，

$$
\frac1{64n^2}\le\gamma^k(a^nb^n)\le\min\left(1,\frac{10^{10}k^{14}g(2k)^2}{n^2}\right).
$$

$g(m)$ 是总和至多 $m$ 的正整数多重集的最大最小公倍数。固定状态数后两界同阶。[SourceAudit](../scripts/gill/SourceAudit.lean) 用显式矩阵乘积和竞争串最小差复述了最大值与渐近式。没有要求同一台机器适用于不同的 $n$。

在空项目输出目录复用依赖缓存，重编 21 个模块并运行下列脚本。74 项声明都只用标准三公理。全仓构建另有 Erdos677 既有警告。

```sh
lake build LeanSmallProblems.GillOptimal
for f in Check SourceAudit Alphabet SmallGap Phase Power Variable Optimal
do
  lake env lean "scripts/gill/$f.lean"
done
```

## 早期固定间隔结果

[英文研究说明](gill-two-runs.pdf) · [LaTeX 源文件](gill-two-runs.tex) · [代码提交](https://github.com/WSGMReallyAi/lean-small-problems/tree/7afdecec3ad76c45228edaabe7fe22565d0d4f98)

沿用 [Gill](gill.md) 的概率自动机和严格间隔定义。固定不同字母 a,b 和 0 < δ < 1。令 K(n) = A_{P,δ}(aⁿbⁿ)。得到

    K(n) = Θδ((log n)² / log log n)，n → ∞。

下面给出两侧有限界和渐近换算。[Gill.two_runs_theta](../LeanSmallProblems/GillGrowth.lean)已经在 Lean 中把两侧有限界合成最少状态数的 IsTheta。仅对这族串给出匹配的增长率。机器可以随 n 改变。常数可以依赖 δ。未确认首创性。

## 下界的核心是有限时间估计

[GillPeriod](../LeanSmallProblems/GillPeriod.lean) 的 Period.approx。给 k 状态行随机矩阵 P，向量 x₀ ∈ [0,1]ᵏ，xₜ₊₁ = P xₜ。给定 N,T 和 R ≥ 0，存在一组正整数环长，总和 ≤ k。其最小公倍数的任意正倍数 d，只要 N+k+d ≤ T，就对每个坐标 i 满足

    NR (x_{N+k+d}(i) − x_{N+k}(i))² ≤ 4k(k+d)² R² + (N+T)k。

长度组可依赖矩阵、向量、时间窗和 R。误差估计没有最小正转移概率参数。只知道每个固定矩阵有渐近周期，无法直接给出这里随 n 换机器时所需的一致界。

1. 记 U(i) = ∑_{t<T} xₜ(i)²，c(i,j) = ∑_{t<T} (xₜ₊₁(i)−xₜ(j))²。条件方差求和得 ∑ⱼ Pᵢⱼ c(i,j) = (PU)(i) − U(i) + x₀(i)² − x_T(i)² ≤ 1 + (PU)(i) − U(i)。
2. 允许沿 c(i,j) ≤ R 的边走，无需 Pᵢⱼ > 0。记 Sᵣ 为可走 r 步的起点集合，S₀ 为全体。递减链至多严格下降 k 次，S = Sₖ = Sₖ₊₁。从 S 的每点选一条留在 S 的允许边，得到函数 f，其余点任意补全。f 迭代 k 次后进入周期点。周期点上 f 为置换，非平凡环长之和 ≤ k，空组公倍数取 1。故 f^(k+d) = f^k。
3. 对 i ∈ S，比较 x_{t+r}(i) 和 xₜ(fʳ(i))。沿路径展开并用平方和不等式，在 t<N 上的平方误差和至多 r²R（N+r ≤ T）。分别取 k+d 和 k，终点相同。记 Zₜ(i) = (x_{t+k+d}(i)−x_{t+k}(i))²，Bₜ = ∑_{i∈S} Zₜ(i)，则 ∑_{t<N} Bₜ ≤ 4k(k+d)²R。
4. 对 S 以外的点，任意长 k 的走法至少有一条边代价大于 R。令 E = ∑_{r<k} Pʳ U，则 0 ≤ E ≤ kT。由第一步对 k 步期望代价求和，R 1_{i∉S} ≤ k + (PE)(i) − E(i)。Lean 中 barrier 直接按步数归纳。因此 RZₜ ≤ RBₜ + k + PE − E，标量按常向量处理。
5. 凸性给 Zₜ₊₁ ≤ PZₜ。把上式乘以 P^(N−t) 后在 t<N 求和，左侧至少 NR Z_N，势函数项相消，只剩 P^(N+1)E − PE ≤ kT。代入第三步即得。Lean 用 accumulate 归纳。

## 从近似周期到换串

[GillLandau](../LeanSmallProblems/GillLandau.lean) 的 landau。给定可行的 k 状态机器，取 R = 16k/δ² ≥ 4(3k+1)/δ²，N = ⌊n/2⌋，T=2N。对串 aᵗbⁿ 和 bᵗ 从每种状态出发的接受概率列向量分别用上面的估计。设 d 为两组环长合在一起的最小公倍数。若 k+d ≤ N 且 N > 4k(k+d)²R²，则每个坐标在 N+k 与 N+k+d 的差绝对值小于 δ/2。任意公共前缀只作凸组合。先把 a 的个数从 n 增至 n+d，再把 b 的个数从 n 减至 n−d。得到另一条等长串，总损失至多 δ。这与严格间隔冲突。因此 Lean 给出

    n ≤ 2(k+d) + 8k(k+d)²R²，d ≤ g(2k)。

这里 g 是 Landau 函数。Lean 输出的是和至多 2k、最小公倍数为 d 的多重集，故可补若干长度 1 的环到 2k。[Landau 的渐近估计](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.644.pdf) 也可推出所需阶。实际的 [GillLower](../LeanSmallProblems/GillLower.lean) 在 Mathlib 的切比雪夫估计上直接证明了以下不等式，对所有 y ≥ 0 有

    y log d ≤ 7y² + 2k log(2k).

长度不超过 y 的环均整除 1 到 ⌊y⌋ 的最小公倍数，其对数至多 7y。其余每个长度 m 的代价 y log m 至多 m log(2k)。令 x=log n，D=16/δ²，则 n ≤ (4+32D²)k⁵d²。当 k ≤ x² 时，对充分大的 n，log(4+32D²) ≤ x/4，10 log x ≤ x/4，故 log d ≥ x/4。取 y=x/56，利用 log(2k) ≤ 3 log x，得到 x² ≤ 2688 k log x。若 k > x² 结论也成立。

## 匹配上界

[GillMod](../LeanSmallProblems/GillMod.lean) 的 Modular.upper。取 q 个两两互素的正整数 pᵢ，L ≤ pᵢ ≤ H，L ≥ 1。若 0 < n < Lᵗ 且 t ≤ (1−δ)q，则 q(H+2) 个状态足够。

初态均匀选一个分支。在该分支读初始的 a 时按 pᵢ 计数；读到第一个 b 时检查余数是否等于 n 的余数，此后只允许 b。每个分支预留 H 个计数状态、一个接受状态、一个陷阱。目标必被接受。其余等长串若有分支接受，则形如 aʳbˢ，r≠n，所有接受分支的模数都整除 |r−n| ∈ [1,n]。若有至少 t 个分支接受，模数乘积至少 Lᵗ>n，矛盾。错误接受概率严格低于 1−δ。

[GillUpper](../LeanSmallProblems/GillUpper.lean) 用切比雪夫估计代替素数定理。取固定整数 M ≥ 1 满足 (1−δ)(M log 2 / 2−4) ≥ 2。令 L=⌈log n⌉，H=ML，取 (L,H] 内全部素数，t=⌊log n / log L⌋+1。对充分大的 n，有 M≤L 和 z log 2 ≤ π(z) log z ≤ 4z（z=L,H）。因此

    2L ≤ (1−δ) q log L，q log L ≤ 4H.

由 t log L ≤ log n + log L ≤ 2L 得到所需间隔。状态数满足 q(H+2) log log n ≤ 8H² ≤ 32M²(log n)²。最终定理分别将上下界应用于最小状态数，并在 log log n > 0 的尾部相除。

## 核验和相关工作

[核验脚本](../scripts/gill/Check.lean) 展示 PFA 定义，另以概率差及 IsLeast 检查严格间隔与最小性。运行 `lake build LeanSmallProblems.GillGrowth`，再运行 `lake env lean scripts/gill/Check.lean`。全仓构建通过，十个结果仅用 propext、Classical.choice、Quot.sound。新定理没有引入额外数论假设。已自行对照 Gill v4 定义 1.1–1.3、2.1–2.2，检查了随机初态、行随机转移、0/1 终态、机器随 n 变化、等长竞争和严格不等号。对于 n≥1 且 a≠b 竞争集非空，空串约定不影响无穷远处的结论。没有实例枚举。独立 AI 对六页稿的审阅范围见文末，尚待源码独立复核、人工核对及优先权核查。

上界的随机模数与下界的置换阶均属经典工具。[Mereghetti、Palano、Pighizzini](https://www.numdam.org/article/ITA_2001__35_5_477_0.pdf) 研究一元循环语言的状态数，另有[一元 PFA 的确定化界](https://doi.org/10.25596/jalc-2001-481)。这里仅约束给定长度的竞争串，不能默认一台机器在所有长度上都有孤立切点。仍需深入查有限时随机矩阵幂的先例。

## 查重记录（2026-12-19）

**判断**　暂未查到同一固定间隔、等长竞争模型下的匹配阶，也未查到可直接推出下界的同量级有限时间近似周期定理。上界的主要构造有明确先例。最值得独立复核的贡献是上面的有限时间不等式及两段共用位移的应用。此判断不构成首创性证明。

| 来源 | 已有结果 | 和这里的关系 |
| --- | --- | --- |
| [Gill v4](https://arxiv.org/pdf/2402.13376v4) 问题 1.4，[主页稿](https://nowheredense.github.io/PFAcomplexity.pdf) 定理 4.1、推论 4.20 的证明 | 主页稿已用 0ⁿ1ⁿ 比较 A_N 与 A_P，后者只需两状态 | 题目和见证串均有出处。两状态结论只要求严格胜出，优势可以随 n 趋零。问题 1.4 也问给定间隔的版本 |
| [Kjos-Hanssen](https://arxiv.org/pdf/2607.26275v1) 定理 1.2、评注 5.4 | 每个串的 A_P 至多 3，所给构造的间隔按长度指数衰减 | 没有限制其他机器在固定正间隔下的最少状态数 |
| [Milani、Pighizzini](https://doi.org/10.25596/jalc-2001-481)（据摘要），[Mereghetti、Palano、Pighizzini](https://www.numdam.org/item/ITA_2001__35_5_477_0.pdf) 引理 2.6、定理 2.7–2.8 | 一元孤立切点语言的最终周期和遍历状态数受最小公倍数、素数幂之和控制。前文还区分了确定化的初始路径和周期部分 | 最接近下界的结构。最终周期不能保证在指定长度 n 前已逼近该周期。初始路径不能仅由状态数控制的说法也不能解读为固定隔离度下无界 |
| [Gainutdinova、Yakaryılmaz](https://arxiv.org/pdf/1502.01462v2) 定理 7、8 | 一元承诺问题用等概率选择素数模环，给出定误差状态界 | 上界核心操作相同。这里通过差值至多 n 和模数乘积超过 n 保证所有错误分段的拒绝概率，再检查串形。其下界用可任意延长的承诺输入 |
| [Xu、Regan](https://arxiv.org/abs/2612.21244) | 构造两个等长词，任何分开它们的确定型自动机都要超多对数状态 | 这里固定一个目标与全部同长词比较，允许随机转移。两种下界没有直接蕴含关系 |

一个用于核验量词的例子是两状态链，初态在第一状态，每步以 1/n 的概率转入吸收态。在第 n 步尚未吸收的概率趋于 1/e，尽管极限周期为 1。它说明只引用收敛到周期极限会留下缺口。此时相邻两步的差却很小，正是有限时间估计要利用的现象。

另一个查重入口是有限长度的一元承诺问题。给每个 n 单独选机器，要求在 0 ≤ j ≤ 2n 中，长度 n 比任何 j ≠ n 高出固定 δ。对单个转移矩阵和终态向量用上面的估计，环长之和只需 k，直接比较 n 与 n+d。上界只需在余数为 n 模 pᵢ 时接受。因而这一版本也有相同的渐近阶。这是纸笔推论，尚未单独形式化。Gill 原定义在一元字母表上没有其他等长竞争串，二者应分开。

检索使用 Exa、alphaXiv，交叉查作者主页、arXiv、GitHub、Zenodo 和 Hexagon 的可检索记录。关键词包括 probabilistic automatic complexity、fixed gap、isolated cut point、unary promise problems、finite-time periodicity、stochastic matrix powers、Landau function、separating words 及作者姓名。查了不同记号 δ 和 γ。仍有漏检旧会议论文、学位论文与未索引稿件的可能。下一优先项是请独立读者检查 Gill 定义转写和有限时间一致性，并检查原陈述到形式化的对应。

## 首轮外部意见及第二轮材料

用户转交了对 [六页稿 Revision 1](https://github.com/WSGMReallyAi/lean-small-problems/blob/7720fa0196249350ea5d2f847278a2392c6ad783/notes/gill-review.pdf) 的独立 AI 报告。报告逐式检查 A1、U1–U3、F1–F6、L1–L4 和纸面语义，未发现实质性数学漏洞。该次审阅没有取得 Gill 原文、Lean 源码或运行环境，也没有查重。不能据此登记源码通过独立复核或论文已经过同行评议。

[第二轮单文件材料](gill-review2.txt) 为一次性快照，包括九个原始模块、原脚本、增补脚本及两份实际日志。代码单独检出 7afdecec3ad76c45228edaabe7fe22565d0d4f98，使用锁定版本的依赖缓存，项目输出目录初始为空。重编 GillGrowth，运行 Check.lean 和另行加入的 [SourceAudit.lean](../scripts/gill/SourceAudit.lean)，原十条和增补九条声明均只用标准三公理。可在当前仓库运行以下命令。

    lake build LeanSmallProblems.GillGrowth
    lake env lean scripts/gill/Check.lean
    lake env lean scripts/gill/SourceAudit.lean

对照 [Gill v4](https://arxiv.org/pdf/2402.13376v4) 第 2 页（定义 1.1–1.3 及脚注）、第 4 页（问题 1.4）及第 4–5 页（定义 2.1–2.2）。GillReview.row_formula 验证按字母顺序的转移矩阵乘积，gap_attained 在有限字母表及有竞争串时证明概率差下确界取到，gill_min 对 n≥1 给出自然数最小值，gill_theta 将主定理转写到这两重最小值。n=0 不用原文的空竞争集约定。该脚本调用原定理，作用是核对语义，不能代替独立重证。

### 对首轮报告扩展的复算

* 原模数上界仅初始分布随机，GillMod 的 machine 在每行恰有一个 1。只限制转移确定性的模型夹在原下界与同一上界间，固定正间隔同阶。这里允许不同状态转移到同一状态。
* 原 L3 加 Landau 渐近式 log g(m)∼√(m log m)，在 k≤(log n)² 时给出 log n ≤ (4+o(1))√(k log log n)，归一化下极限至少 1/16。原 L3 中 δ 的代价至多为常数乘 δ⁻⁴，所以 n^(−1/4+ε)≤δ≤δ₀<1，固定 0<ε<1/4 时也可得同阶。
* 取所有至 α log n 的素数，α>1/(1−δ)。若 m≤n 有 s 个不同素因子，则 (s+1)!≤n，故 s≤(1+o(1))log n/log log n。素数定理和分部求和给出素数个数及其和的渐近式，按各分支实际状态数求和并令 α 从上方趋近，归一化上极限至多 1/[2(1−δ)²]。上述更好常数均未在原 Lean 中证明。

### 后续纸笔稿 A+

[四页独立补稿](gill-shrinking.pdf)（[源文件](gill-shrinking.tex)）提出统一尺度 u=n√δ。下界先由随机矩阵各行的条件期望鞅得到一组不交环，利用复近似特征向量的相位、预解式及有限秩矩阵的迹估计，给出对所有共同倍数 d 的矩阵幂差界 O(k¹³d/(t+1))。再同时比较左右两个等长竞争串，以二阶差消去一次项。上界混合两个独立生存位和短距离模数检验。若成立，则在 δ≤δ₀<1 时状态数有界当且仅当 n²δ 有界，固定正间隔归一化下极限配合 Landau 定理可提高至 1/4。优先复核第 2–3 页的选环量词、相位放大与矩阵压缩。该补稿未经过独立复核、未形式化、未确认首创性。首轮意见只针对原六页稿。

补检的相邻文献有 [Condon 与 Saks 的矩阵集合极限定理](https://doi.org/10.1016/j.laa.2003.09.020) 和 [Nevanlinna 的预解式与算子幂](https://doi.org/10.4064/sm145-2-2)。前者讨论收敛，后者讨论预解式假设下的幂估计。仅据当前检索不能判断是否已有同样的有限时间定量定理，更不能确认优先权。

### A+ 第三轮内部复核和第二版

[第二版五页 PDF](gill-shrinking-v2.pdf) · [LaTeX](gill-shrinking-v2.tex) · [相位估计](../LeanSmallProblems/GillPhase.lean) · [检查脚本](../scripts/gill/Phase.lean)

第一版的审查由本项目内部完成。没有收到第三方对 A+ 的审稿结论。对第一版逐步复算未见实质性漏洞，第二版保留同一命题，另给出全有限的矩阵论证。未查明优先权。

#### 第一版逐页检查

* 第 1 页和第 4 页。两比特检验在 0≤r≤2n 上的导数估计针对 pʳ，最小斜率绝对值为 (log 2)/(4n)。目标得分 1/2。模数检验的目标得分为 1。混合权重 w=(1−δ₀)/2 使 1−w>δ₀，选择 γ 的区间非空。偏移恰为 B 也在模数分支的严格范围内。若 B>n，远端分支为空，推导仍成立。B 有界时直接用 B+1。阈值只依赖 γ，和实际 δ 及 n 无关。
* 第 2 页。鞅增量右乘 P^(r+1) 得到统一时间的行差，方向和指数吻合。平方和界为 k。小残差时 T(T+1)ε/2≤1/16，联合失败概率至多 3/8。坏边上限 4096k⁵ 严格小于区块数 8192k⁵。先选最大到不可扩充的环族，再按向量找一条相交的环，量词合法。
* 第 3 页。复投影用的是方向间隙的一半，负投影和零向量也满足上界。近似特征向量只用于幂的望远镜估计，无需谱分解。原预解式产生有理函数，若边界真有极点，沿圆周也会发散。有限秩压缩的指标 t+i−j 最低为零，迹估计无需正定性。
* 第 4 页。X²−2XY+Y² 中的混合项不能写作 −XY−YX。保留原顺序才能拼成两个等长竞争串的分差。两次矩阵幂差给出 d²/n² 的尺度。固定间隔的 1/4 归一化下极限需要另引 Landau 渐近式。

#### 第二版的关键变化

1. 在误差不超过 1/(4096k⁶) 的所有归一化近似特征对上，按边取最大相位误差。每条边保留一个达到最大值的向量。最多 k² 个，按有序边重复计数。先选互不相交、环上总误差至多 1/(8k) 的极大环族。对当前向量额外给 2k² 权重，势函数 U 从最大值出发。沿 k 步，平方代价总和至多 kη₀，η₀=6k²/(4096k⁶)。所以总误差至多 √6/(64k)。任何具体向量都在一条已选环的某个顶点上具有至少 1/2 的振幅。
2. 令 β=|λ^ℓ−1|。若 0<β≤1/(4k)，用步长 h=⌈1/(4kβ)⌉ 采样 k+1 次，每次用 k 个坐标中的一个逼近。重复坐标迫使 hβ²≤32kℓε，从而 β≤128k²ℓε。大残差情形用 2≤8192k⁶ε，合并后得到第二版式 (3)。
3. 截断到 2t 次多项式。在单位圆上乘 P−z⁻¹I 后只剩两个端点。再取 2t+1 次单位根平均，指数范围 [−2t,2t] 内只有零次项留下。矩阵 H 的像空间至多 k 维，以像空间的标准正交基开始扩充，余下的对角元均为零。得到 ‖Pᵗ(Pᵈ−I)‖∞ ≤ 16386k⁷d/(t+1)。此法包含 t=0、单位圆特征值以及非正规矩阵。
4. 两侧共同位移后得到 u≤10⁵k⁷d，因为 4√2·16386<10⁵。令 x=log u。对足够大的 u，若 k≤x² 则 x/2≤8√(6k log x)，所以 k≥x²/(1536 log x)。有界 u 只需 k≥1。若 n²δ→∞，即使增长任意慢也有 u→∞，全部估计都在 u 轴上切分。若 n²δ 仅无界，只能沿子序列推出状态数无界，不能推出整列趋于无穷。

#### 第二版的 Lean 覆盖边界

执行 `lake build LeanSmallProblems.GillPhase` 和 `lake env lean scripts/gill/Phase.lean`。八个声明均只依赖 propext、Classical.choice、Quot.sound。energy 对应单行能量式，orbit 通过逐行复投影给出轨道逼近，chord_upper、chord_lower、amplify、multiple 证明相位放大，closed_walk 和 from_cycle 合成给定闭游走的结论。from_cycle 明确假设闭游走、起点振幅和误差预算。它尚未构造公共环族。选环存在性、有限傅里叶与秩估计、两侧转移、变化间隔上界和统一换算还需形式化。固定间隔 A 以及很小间隔的两状态结果见[单版本核验](gill-audit.md)。

## 第三版与 Lean 复现

[英文六页证明](gill-shrinking-v3.pdf) · [LaTeX 源码](gill-shrinking-v3.tex) · [主定理](../LeanSmallProblems/GillVariable.lean) · [原定义核验](../scripts/gill/SourceAudit.lean)

固定 $0<\delta_0<1$。存在只依赖于 $\delta_0$ 的正数 $c,C$，对任意有限字母表、不同字母 $a,b$、正整数 $n$ 及 $0\le\delta\le\delta_0$，有

$$
c F(n\sqrt\delta)\le A_{P,\delta}(a^nb^n)\le C F(n\sqrt\delta),
\qquad F(u)=\frac{\log^2(e+u)}{\log\log(e^e+u)}.
$$

下界常数甚至可取绝对常数。核心定理用逐个竞争串的严格不等式，对任意字母表类型成立。有限字母表上，脚本先证明竞争串分差的下确界可取到，再证明可行状态数的最小值就是 states。由此得到 GillReview.gill_variable，常数在字母表之前选取。

Gill.Variable.bounded_iff 对固定字母对的任意指标族证明状态数有界当且仅当 $n^2\delta$ 有界。正向用周期长度总和界直接控制最小公倍数，反向只需控制 $F$ 的分子，分母始终至少为 1。结论覆盖 $\delta=0$，没有处理一般字符串的零间隔无界性，也不主张当 $\delta$ 趋于 1 时上界常数仍然统一。

### 证明对照

| 第三版 | 主要 Lean 声明 | 关键步骤 |
|---|---|---|
| 第 2 页与第 6 页 | SmallGap.loss_identity、SmallGap.deviation、Modular.local_test、Growth.local_uniform、PFA.mix_score、Variable.combine | 令 $r=1-1/(2n)$，$q=r^n$。对 $i+j=2n$，两状态分支的分差满足 $2q\Delta=r^{2j}(r^i-q)^2$。远处用该分支，近处及不合格式的串用模数分支。只要求混合机器的总分差严格超过实际间隔。 |
| 第 3、4 页 | Phase.from_cycle、Phase.periods、Power.residual | 对平方误差选近似最大见证，按高振幅顶点递归删除互不相交的环。先定一张周期表，再对所有共同倍数、单位圆频率和向量证明残差不等式。 |
| 第 5 页 | Fourier.central、Power.common_period | 用 $3t+1$ 个单位根取离散平均。将矩阵分解为 $UV$，把 $VU$ 的非零特征值转移给 $UV$，再用迹的循环性。无正规性或可对角化假设。 |
| 第 5、6 页 | Power.boundary、Variable.lower | 两侧等长竞争串共用位移，混合项按原次序相乘。得到 $n\sqrt\delta\le 10^5 k^7d$，周期和至多 $2k$。切分点用 $(\log u)/56$，大参数区间有 $F(u)\le10752k$。 |
| 第 1、6 页 | Variable.upper、Variable.two_runs_uniform、Variable.bounded_iff | 取 $B=\lceil K(e+u)\rceil$，一次保证素数计数阈值、严格分差和两个对数的比较。无需对实际间隔另取起始长度。 |

表中声明均在 Gill 命名空间。第二版采用六状态平滑测试、紧集极大值和正交基论证，第三版改为上述形式以贴近 Lean。纸面证明以诱导无穷范数表述矩阵引理，Lean 直接对每个复列向量给出同一不等式。

### 同一版本的复编

使用仓库 lean-toolchain 与 lake-manifest.json。若尚无依赖缓存，可先执行 `lake exe cache get`。只复核 Gill 时执行以下命令。

```bash
set -e
lake build LeanSmallProblems.GillVariable
for f in Check SourceAudit Alphabet SmallGap Phase Power Variable
do
  lake env lean "scripts/gill/$f.lean"
done
```

本轮从暂存树导出 Gill 源码、核验脚本和锁定配置，在新目录中仅复用依赖包，未复用本项目编译输出。20 个 Gill 模块全部重新编译通过。七个脚本依次打印 13、11、5、6、8、7、11 项公理报告，共 61 个不同声明，均只使用 propext、Classical.choice、Quot.sound。全仓另行执行 `lake build` 通过，原有 Erdos677 的 sorry 警告与这些声明无关。此为内部重编，A+ 的独立审稿、人工语义核对和首创性确认仍待完成。
