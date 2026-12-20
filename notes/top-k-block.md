# 每票漏选两人时的双零点界与例外集内的半径

继续研究 [Sun–Zhu v2 §6 第一问](https://arxiv.org/pdf/2607.03564v2#page=7) 的子问题。下文 n≥4、k=n−2，选民集任意有限非空。每票有序列出 k 人，未列出的两人不可比较。有限小数均表示精确有理数。

## 1. 结论和范围

沿用[上一轮](top-k-many.md)的 [Many.W](../LeanSmallProblems/TopKVoting/Many.lean)。给定 2≤r≤n，先取票型，再选赢家，最后允许攻击者自由指定所有非负实数半径，至少 r 个不同名字的半径为零。记相应的 biased 最优最坏失真为 W(r)。有

    W(2) ≤ 25/7，
    W(r) ≤ 1 + (1 + √(4r²+1))/r，  r≥3。

见 [Block.pair、many](../LeanSmallProblems/TopKVoting/Block.lean)。上界的数值如下，尚未证明最优。

| r | 旧公式 | 本轮 |
|---|---:|---:|
| 2 | 3.637459 | 3.571429 |
| 3 | 3.392969 | 3.360921 |
| 4 | 3.283042 | 3.265564 |

上一轮对话中 r=4 的旧值有笔误，正确值是 1+(3+√233)/8。旧笔记和 Lean 的通式不受影响。

若记新上界为 C(r)，则每个票型和 r 都能先选一名 w，对任意 0≤t<1 和任意至少 r 人的集合 Z 同时保证

    ∀ a∈Z，x_a ≤ t x_w    ⇒    失真 ≤ (C(r)+t)/(1−t)。

各半径可以独立变化，Z 外无上界。见 Block.ranked。按公式解不等式，r≥3、ε>0 时，C(r)≤3+ε 等价于 r≥(4+2ε)/(4ε+ε²)。这是上界的反解，不能据此判定实际 W(r) 的必要条件。结合旧的两票下界，n≥2r 时仍有 3≤W(r)，上界为 3+1/r+O(1/r²)。

**共同赢家。** 另有一个固定的 w 和至多四个人组成的 F，不含 w。只要某个零点在 F 外，或至少有三个零点，这名赢家的失真就不超过 3.4，改进了此前共用赢家的 3.4104。见 Block.common。各 r 单独优化的赢家可以不同。

**例外集内的正半径。** n≥5 时，[Window.region、test](../LeanSmallProblems/TopKVoting/Window.lean) 进一步给出一名这样的赢家，覆盖率至少 0.6。以下三条中任意一条均保证失真至多 3.4。

- F 外有一个零点。
- F 内至少三个名字的半径各自不超过赢家半径的 3/28。
- F 有四人，四个半径各自不超过赢家半径的 8/33。

若三个零点不全在 F 内，第一条已覆盖。第二、三条的正半径门槛只适用于 F 内。

对 n≥7，取 [polar 精确界](top-k-omissions.md)中的 β，满足 β³+β²−β=2，1.205≤β≤1.206。把失真目标放到 1+2β≈3.411139 后，任何严格击败同一赢家的合法 biased 测试都要满足以下全部限制。写 X=x_w，严格失败必有 X>0。

1. F 外每个半径都严格大于 (β−1.2)X/(1+β)，约 0.00252517 X。
2. 若 F 至少三人，其内部第三小的半径严格大于 (1−5/(2+3β))X，约 0.109799 X。
3. 若 F 有四人，其内部最大半径严格大于 (1−5/(3+3β))X，约 0.244337 X。

因此仍需处理 F 内单零点及双零点。双零点的全局新上界 25/7 仍高于 polar 目标，不能把两个赢家的结论叠加。每票遗漏两人的一般等价性尚未解决。

## 2. 同一次配对，三条可用的不等式

沿用[票签配对](top-k-cut.md)。固定尚未删除的候选人集合 S，至少三人。每票标记它在 S 内的首选，复制两份，两名遗漏者轮流排在最后。依次删除每张票当前最不喜欢的一个剩余票签，最后删除的名字为 w。于是每个副本 i 都配到一个副本 j，其票签 b∈S 在 i 的补完排名中不优于 w。见 Mirror.ticket。该配对先于半径的选择。

设 t 是 w 的上榜率，m 是同时漏选 w 和另一名 S 成员的概率。若 i 漏选 w 但另一漏选者在 S 外，配到的标签只能是 w。若二人都在 S 内，至少有一个副本也只能配到 w。所以平均每张原票至多 m/2 的配对可能有损失。**这里用的是 S 内尚存的遗漏对，与 w 的总遗漏率 1−t 分开计算。** 见 Block.internal、local_ticket。

设 w 在参数 L≥1 时有指向 c∈S 的失败边，即 (1+L)t≥1 且有 x≥0、x_c=0 使失真严格超过 1+2L。记

- X=x_w，D_i 为最大逆序半径降幅，Z_i 为 w 的后缀最小半径，D、Z 表示平均值。
- M 为列出 w 的票中最大的 Z_i，A=X−M。令 U 为漏选 w 的票上的 D_i 之和除以全部选民数。
- h 为明确报告 w 在 c 前的票占比，e=Z−D。

有 Z>LD 和 X+U≤D+Z。后者对列出 w 的票用 X≤D_i+Z_i，对遗漏 w 的票用 Z_i=X。

同一套配对可以反复使用。因 c∈S 且半径为零，D_j 至少是标签 b 的半径。无损配对都有 Z_i≤D_j。在可能有损的副本上，损失至多 X。又由 [Cycles.Witness.pay](../LeanSmallProblems/TopKVoting/Cycles.lean)，漏选 b 时 D_i≥M−x_b，故损失也至多 A+D_i。最后，标签为 w 的票一定报告 w 在 c 前。由此得到

    2e ≤ m X，    2e ≤ m A + U，    h ≥ 1−t−m/2。

前两式见 Block.peel，最后一式见 Block.support。这一步保留了对手 c 与 w 的比较。在列出 w 的票上，X−Z_i≥A，其中 w 在 c 前时 Z_i=0，还能多收 M。因此

    X−Z ≥ t A + h (X−A)。

若 t≥t₀ 且 m≤d，则总有 X−Z≥t₀ A。若 2A≥X，又有

    X−Z ≥ t₀ A + (1−t₀−d/2)(X−A)。

这是把 h 代入后用到 2A−X≥0 的地方。符号相反时不能照用这个界。

## 3. 两组参数的证明

把上一节的不等式记为 Block.Cert 的前提。若它们不可能同时成立，那么每个非空、内部每人都有失败边的集合 S 都存在内部遗漏度严格超过 d 的人。理由是配对得到的 w 在反设下恰有指向 S 内的失败边。

**双零点。** 取 L=9/7，d=0.28，t₀=0.44。由 Z>LD、X+U≤D+Z 得 2e>(X+U)/4。再由两条损失界得 U<0.12 X 和 0.28 A+0.75 U>0.25 X，故 2A>X。于是 X−Z≥0.44 A+0.42(X−A)。另一方面 16(X−Z)+9U<7X。代入得到 0.32 A+9U<0.28 X，与 0.28 A+0.75 U>0.25 X 矛盾。见 Block.pair_cert。

**统一参数。** 取 0<d≤1/4，L=1+d，t₀=1−2d。由严格失败和两条损失界，

    2d(X+U) < (2+d)·2e ≤ (2+d) min(dX,dA+U)。

第一项给出 U<dX/2，第二项给出

    d(2+d)(A−X/2) > (2−d)(dX/2−U)。

因 d(2+d)≤2−d，得 A−X/2≥dX/2−U>0。代入上一节末式并用 1−7d/2≥1/8，得到

    X−Z ≥ (1/2−d/4)X + (1−7d/2)(A−X/2)
         ≥ (1/2−3d/16)X − U/8。

但 (2+d)(1/2−3d/16)≥1，与严格失败所需的 (2+d)(X−Z)+(1+d)U<X 矛盾。见 Block.small_cert。

## 4. 从局部不等式到共同赢家

取满足上述证书的 L,d，令 t₀=1−2d，并要求 (1+L)t₀≥1。先取 H 为上榜率至少 t₀ 的全体候选人。若 H 为空，改用任一上榜率至少 1/(1+L) 的人组成单点集，平均上榜率至少 1/2 保证存在。此时 H 内无失败边，外部每人的遗漏率仍严格大于 2d。见 Block.pool。

对 H 使用[上轮的删除过程](top-k-many.md)。存在内部每人都有出边的当前集合时，删去共同遗漏图中当前加权度最大的点，否则选内部无出边的 w。定义 F 为 w 全部出边的终点，失真和出边始终按原票型计算。记 Q(S) 为遗漏对完全在 S 内的比例，μ(S,T) 为这种遗漏对还碰到 T 的比例。对任意 T⊆F∩H 有

    μ(H,T) ≥ d |T|，   μ(H∖{w},T) ≥ d (|T|−1)。

这是 [Pairs.Run.targets_on](../LeanSmallProblems/TopKVoting/Pairs.lean) 的局部版本，只要求在 H 的子集上满足删除条件。若 T 非空，第一步必发生删除，代价严格超过 d。剩下的 T 至多少一人，故 Q(H)>d |T|。同时 H 外的总遗漏率至多 2(1−Q(H))。由此 d |F|<1，严格性来自 F 内部非空时的删除或 H 外非空时的严格遗漏界。两者都空则 F 为空。见 Block.strict_mass、outside、exceptions。

若同一次失败在集合 R 上同时取零，必有 R⊆F。令 J 为一张票上的费用，漏选 R 中至少一人时取 L 加上 w 入选的指示量，否则为零。若遗漏对在 H 内，用上式计费。若不在 H 内，每漏掉一个 R∖H 的成员至少能分到 (1+L)/2，因为一旦漏掉两个这样的成员，w 一定上榜。令 T=R∩H，于是

    E J ≥ L μ(H,T) + μ(H∖{w},T) + (1+L)/2 · Σ_{a∈R∖H}(1−t_a)
        ≥ d ((1+L)|R|−1)。

而失败必须有 E J<1。由此得到联合充分条件

    R ⊈ F    或    d ((1+L)|R|−1) ≥ 1。

再用 [Pairs.lift](../LeanSmallProblems/TopKVoting/Pairs.lean)，所有 a∈R 同时满足 (1+B)x_a≤(B−L)X 时，失真至多 1+2B，其中 B≥L。反过来给定 t∈[0,1)，取 B=(L+t)/(1−t) 即可。见 Block.family、ranked。

- r=2 时，(L,d)=(9/7,7/25) 恰好使 d(2(1+L)−1)=1。且 d|F|<1，故此赢家还只需至多三个例外名字。
- r≥3 时，令 L=1+d，解 d((2+d)r−1)=1 得 d=(1+√(4r²+1))/(2r)−1。此根落在 (0,1/4]，见 Block.inc_spec、params。
- 共用四人例外与三零点保证时，取 L=1.2、d=0.2。于是 |F|<5 且 0.2(2.2×3−1)=1.12>1。下一步会用到多出的 0.12。

## 5. 保留余量后允许多大的正半径

n≥5 时平均上榜率至少 0.6，可直接从上榜率至少 0.6 的集合开始，无需单点替代。取上一节最后一种参数，固定 w、F。给定 B≥1.2 和 R⊆F，把 J 中的 L 换成 B。上节对 E J 的下界依然有效，因为 R 的每个成员都已是基准参数下的出边终点，无需它们在 B 下仍可攻击。若

    1 ≤ q ≤ min{0.6(1+B), 0.2((1+B)|R|−1)}，

则 q 同时不超过 (1+B)t_w 和 E J。对任何在 R 上为零的非负向量 y，用上轮的逐票费用不等式

    y_w − Z_i + B D_i ≥ (y_w−M)(1+B) 1[w 上榜] + M J_i，

取平均得到 Φ_B(y)=E(Z_i−B D_i)≤(1−q)y_w。见 Pairs.event_bound。

令 τ=(q−1)X/q，若对每个 a∈R 都有 x_a≤τ，取 y=(x−τ)₊。平移并把负坐标截到零只能使 Φ_B(y)≥Φ_B(x)−τ。于是

    Φ_B(x) ≤ τ + (1−q)(X−τ) = 0。

这证明了 Window.radius。F 外按单点测试继续用 Pairs.lift。两种结论对同一个赢家、全部 B 和全部半径组合有效。没有除以 X 的步骤，X=0 时也成立。代入 B=1.2，三人取 q=1.12，四人取 q=1.32，正好得到 3/28 和 8/33。代入 B=β 得第 1 节的三个剩余条件。

## 6. 复核入口

    lake build LeanSmallProblems.TopKVoting.Window LeanSmallProblems.TopKVoting.Block LeanSmallProblems.TopKVoting.Many LeanSmallProblems.TopKVoting.Unified LeanSmallProblems.TopKVoting.Pairs
    lake env lean scripts/top-k/CheckPairs.lean
    lake env lean scripts/top-k/CheckBlock.lean
    lake env lean scripts/top-k/CheckWindow.lean
    lake env lean scripts/top-k/CheckMany.lean
    lake env lean scripts/top-k/CheckUnified.lean

[Pairs](../scripts/top-k/CheckPairs.lean)、[Block](../scripts/top-k/CheckBlock.lean)、[Window](../scripts/top-k/CheckWindow.lean)、[Many](../scripts/top-k/CheckMany.lean)、[Unified](../scripts/top-k/CheckUnified.lean) 分别检查 21、20、4、7、7 项声明。五个目标模块构建通过，59 项仅依赖 propext、Classical.choice、Quot.sound，含新增 26 项。Lean MCP 对 Pairs、Block、Window 的完整诊断均为空，11 项 lean_verify 返回 standard。客户端在返回全部结果后出现 asyncio 退出清理警告，进程退出码为 0。Block 和 Window 不调用 LongCycle.Local 或外部枚举证书。小数近似、ε 反解、渐近展开及 Window.region 代入 β 后的表达式是纸笔说明。未新增枚举，未改预印本，此次没有做专项查重、独立复核或人工核对。
