# 跨零点的前缀价格与任意票序的能量下界

采用[不平衡块](top-k-sparse-slope.md)的定义。以 Rₐ 表示报告名字 a 的票集，tₐ=μ(Rₐ)，票权总和 W。保留前缀条件与参照条件，可以利用所有投票者共用的一行半径。在以下结果中每张票可有自己的顺序、长度和平局，选民数与候选人数任意有限，权重为任意非负实数。

**主要结果。** 若有一个名字 f 出现在每张票上，则对任意 0<h≤W 有

    2W² ≤ 2(E+hb) + (W−h)² + c(W−2h)₊²，                         (1)
    c=3/4 当 W≤3h，其他情形可取 c=1。

无需把 f 放在最后。τ=1 自动保证这样的名字存在。由此，当有共同名字且 W≤4−√2 时，已证明 4E+4b+15τ≥14W。W≤1 时该目标无须共同名字。关键点 W=3、τ=1 给出 E+b≥53/8，离所需的 54/8 还有 1/8。

## 1. 所有名字共用一组价格

记 Pₐ(B) 为票集 B⊆Rₐ 中至少一张票上排在 a 之前或与之同位的所有已报名字的并集，包含 a 本身（B 非空时）。固定 h≥0。称非负需求价 q 满足前缀约束，若

    μ(B) ≤ h+q(Pₐ(B))       对每个 a 和每个 B⊆Rₐ。                (2)

这里 q 的总量自由，勿与概率分布混同。还要求每个 qₐ>0 都有一个活跃集 Sₐ⊆Rₐ 使 (2) 取等。这样的 q 总存在。具体地，在盒 [0,W]ᴬ 上同步更新

    q'ₐ = max(0, max_{B⊆Rₐ} (μ(B)−h−q(Pₐ(B)∖{a})))。

这个映射是有限个仿射函数的逐坐标最大值，连续且取值在该盒内。用 Brouwer 不动点定理。固定点满足 (2)，正分量处的最大值由非空 B 实现，取为 Sₐ。零分量可以取空集。这给出存在性和逐项可核验的条件，未证明简单迭代收敛或价格唯一。

以后 h>0，Pₐ=Pₐ(Sₐ)。这里允许在 a 的活跃票上把不活跃但已报告的前驱也计入 Pₐ。因此满足[逐票消去定理](top-k-sparse-greedy.md)的全部前提。写 Q=Σₐqₐ。若 W≥h 则 Q≤W−h。

## 2. 一个给定零点的两侧阈值

固定任意零点行 s。Xₐ 和 Iᵢ 可为实数，要求 a 已报且 s 未报或 a 不晚于 s 时 Xₐ≤Iᵢ。这里及下文的“且”约束整个后续析取，即 a 必须已报。

**高于阈值。** 对任意实数 z，

    q{a:Xₐ≥z} ≤ μ{i:Iᵢ≥z}。                                      (3)

事实上可将两集合换成 L,N，只要任何 i∈Rₐ∖N、a∈L 都满足 s 已报且严格早于 a。对 qₐ>0、a∈L，取 B=Sₐ∖N，则 Pₛ(B)⊆Pₐ∖L。用 (2) 和 a 的取等条件相减，

    q(Pₐ∩L) ≤ μ(Sₐ∩N)。

将需求截到 L、票权截到 N，应用逐票消去定理的零保留量版本，得到 q(L)≤μ(N)。这里保留原始活跃集和前驱集。半径跨票相同，故同一个 L 对每一张票都适用。

**低于阈值。** 另给实数 H 和 p≥0，满足 Iᵢ<H 时 s 已报且 H−Iᵢ≤p。对任意 z>0，令 B={i:H−Iᵢ≥z}。若 B 非空，z≤p 且 Pₛ(B) 中的每个 a 都有 H−Xₐ≥z。因此

    μ{H−I≥z} ≤ q{H−X≥z} + h 1{z≤p}。                              (4)

空集时显然。将 (3) 的阈值改成 H+z，在正半轴上分别积分两式，得到

    Σₐqₐ(Xₐ−H)₊ ≤ Σᵢwᵢ(Iᵢ−H)₊，
    Σᵢwᵢ(H−Iᵢ)₊ ≤ Σₐqₐ(H−Xₐ)₊ + hp。

两个方向相减，精确保留正负抵消，

    (W−Q)H + ΣₐqₐXₐ ≤ ΣᵢwᵢIᵢ + hp。                             (5)

这里的积分只需把全部有限断点按从小到大的顺序排列，给每个正断点分配到前一非负断点（没有则到 0）的距离。Lean 以此证明了任意有限实权的阈值求和和额外单个原子的版本。

## 3. 合回原始矩阵

每行 s 单独选择 Hₛ，使 Iᵢₛ<Hₛ 时 s 已报且 Hₛ−Iᵢₛ≤pₛ。(5) 求和并用列和约束，得到

    (W−Q)(ΣₛHₛ−b) + Σₐqₐtₐ ≤ E+hb。                              (6)

(2)–(6) 均无需共同名字。若每票列出 f，就取 Hₛ=xₛf，前缀和参照条件保证可行。此时 ΣHₛ≥b+W，故

    E+hb ≥ W²−Σₐqₐ(W−tₐ) ≥ W²−Σₐqₐ(W−μ(Sₐ))。                   (7)

τ=1 时，取一个覆盖权 u_f>0。若某票未列 f，它列出的总覆盖权至多 1−u_f，矛盾。

## 4. 圈与互斥名字同时存在时的估计

设 dₐ 为与 Sₐ 不相交的名字总价，D=Σₐqₐdₐ（每对计两次）。对于任意非负 q 及可随票变化的顺序，同时活跃的两名至少在一个方向上付费。因此

    Q² ≤ 2Σₐqₐ q(Pₐ) + D。

由 (2) 的正分量取等可得

    2Σₐqₐ(W−μ(Sₐ)) + (Q−(W−h))² ≤ (W−h)²+D。                     (8)

令 β=W−2h，X=Σ_{a:dₐ>0}qₐ。若 dₐ>0，仅保留与 Sₐ 不交的名字，票权限制到 Sₐ 之外，逐票消去后可留 h。于是 μ(Sₐ)+h+dₐ≤W，对有正价的此类 a 有 q(Pₐ)+dₐ≤β。只保留 dₐ>0 的价格，上式仍成立，且 D 不变。按这些价格加权求和，再用同一方向计数得到

    X²+D ≤ 2βX。                                                   (9)

故 D≤β₊²。W≤3h 时有更强的估计。前一笔记中的互斥对引理给出 dₐ+d_b≤β 对每一对正价互斥名字成立。按 qₐq_b 加权求和得

    2Σₐqₐdₐ² ≤ βD。

对所有 dₐ>0 的名字把 (dₐ−β/2)² 乘 qₐ 后相加，结合上式得到 2D≤βX（β=0 时直接用 (9)，β<0 时 D=0）。当 0≤X≤3β/2，立得 D≤3β²/4。当 X≥3β/2 且 β≥0，(9) 给同一上界。得证 (1)。

取 h=1，W≤1 时由 E,b≥0 和非空时 τ≥1 直接得目标。1≤W≤2 时，(1) 给出余量 E+b−7W/2+15/4 至少为 (W−5/2)²/2+1/8。2≤W≤3 时该余量至少为 ((4−W)²−2)/8。这就给出开头所述范围。

## 5. 形式化来源与审计

[69 项检查](../scripts/top-k/CheckSparseEnvelope.lean)含下表各模块的声明和 Brouwer 定理，全部只依赖 Lean 标准三公理。目标 Lake 构建、Lean MCP 的文件诊断与所列主要定理核验通过。

| 模块 | 主要结果 |
|---|---|
| [SparseGate](../LeanSmallProblems/TopKVoting/SparseGate.lean)、[SparsePrices](../LeanSmallProblems/TopKVoting/SparsePrices.lean) | 同步价格的存在性、任意集合 cut 和 (3) |
| [SparseIntegral](../LeanSmallProblems/TopKVoting/SparseIntegral.lean)、[SparseSigned](../LeanSmallProblems/TopKVoting/SparseSigned.lean) | 有限断点求和、额外原子、(4)–(5) |
| [SparseTerminal](../LeanSmallProblems/TopKVoting/SparseTerminal.lean) | (6) 的一般证书、(7) 及 τ=1 的共同名字 |
| [SparseEdges](../LeanSmallProblems/TopKVoting/SparseEdges.lean)、[SparseDegree](../LeanSmallProblems/TopKVoting/SparseDegree.lean) | (9)、互斥度二次矩及 D 的两种界 |
| [SparseEnvelope](../LeanSmallProblems/TopKVoting/SparseEnvelope.lean) | (8)、(1)、small、small_one 和 at_three |

**外部证明复用。** 本地库里有 [EconCSLib](https://github.com/gametheoryinlean/EconCSLib/tree/e4b6302a8b6743c9ba57597be67d85814fccc619/EconCSLib/Math/FixedPoint) 的单纯形版本和 [PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/31093401370ba22116568624ad96f6999631386e/PDE/Analysis/FixedPoint/Brouwer) 的有限维紧凸集版本。选用 Robert Kirkby 的 [LeanEconomics](https://github.com/LeanEconomics/LeanEconomics/tree/d349b23e5a3aa7c1c5b578d9f9e02c420aa05523/LeanEconomics/FixedPoint)，它直接给出所需的非空紧凸集结论，依赖只含三个源文件和 Mathlib。[移植目录](../LeanSmallProblems/TopKVoting/FixedPoint)保留作者、版本与 Apache 2.0 声明。修改模块系统、命名空间、导数接口、投影和弃用名称，未改工程依赖。三文件已按本仓版本编译，最终存在性定理的公理检查包含整个调用链。其他两库只查阅源码。Mathlib 的 MeasureTheory.Integral.Layercake 有测度版本，这里只需有限实权和，采用离散证明。相关投票文献的适用范围见[前驱计数笔记](top-k-sparse-greedy.md)和[查重记录](top-k-sparse-priority.md)。

**复盘。** 前一阶段的前驱约束已从原始票型构造出来，并经 (5) 保留相对参照量的正负抵消。用一个统一末名先做化简的限制降到了只需一个共同已报名。仍需处理两个独立问题。第一，能否用活跃集实际可实现性将 W=3 时的 D 从 3/4 降至 1/2，或在 (8) 中找回同等余量。第二，没有共同名字时，(6) 未保证 ΣHₛ 足够大。按覆盖权拆成有共同名字的小组选民会重复支出 hpₛ，简单相加无效。下一步同时比较互斥关系的极值条件与直接对一般矩阵选取参照水平的办法。本文未假定[同票比较](top-k-sparse-relay.md)可以在固定选举中无损删除。
