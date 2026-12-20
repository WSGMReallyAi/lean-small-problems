# 固定上榜名单后的精确界与有序票型中的路径条件

研究 [Sun–Zhu v2 §6 第一问](https://arxiv.org/pdf/2607.03564v2#page=7) 相关的单变量问题。固定每位选民列出的 k 人集合，选民有限非空，允许各票分别重排。先选定赢家 w。重点考察一个任意大小的集合 Z，要求 x 在 Z 上为零，允许其他坐标取任意非负实数，包括额外零点。假设 w 不在 Z 中。以下结果不要求每票漏两人。

## 1. 精确公式和量词

把全部选民等权归一化。记

- t 为 w 的上榜率。
- μ 为至少漏掉 Z 中一人的票占比。
- η 为同时列出 w 且至少漏掉 Z 中一人的票占比。

对任意 L≥0，定义 A=(1+L)t，B=Lμ+η。记 D_i 为第 i 票的最大逆序半径降幅与 0 的较大者，Y_i 为 w 自身及明确排在其后的名字的最小半径。令 J=平均值(Y_i−L D_i)。由 [Joint.test](../LeanSmallProblems/TopKVoting/Joint.lean)，失真不超过 1+2L 等价于 J≤0。约定 0/0=1，正数除零为无穷。

**精确界。** 对所有允许的重排与半径，J≤(1−min(A,B))x_w。当 x_w=1 时取最大值得到

    max J = 1−min(A,B)。

A、B 都只需要原始名单。对每位选民，将列出的 Z 成员移到最前方，同一次重排就能对所有 w∉Z 和所有 L≥0 实现这个最大值。半径可以随 w、L 改变，只需两种选择之一。

1. 仅 w 半径为 1，其他人半径为 0。
2. Z 上半径为 0，其余半径为 1。

见 [Column.upper、hit_bound、simultaneous](../LeanSmallProblems/TopKVoting/Column.lean)。对失真问题取非空 Z。所有重排和合法半径下失真都不超过 1+2L，当且仅当

    (1+L)t ≥ 1，    Lμ+η ≥ 1。

见 Column.robust。因而当 t、μ 均为正，临界的 L 就是 max{(1−t)/t, (1−η)/μ}。任一分母为零时没有有限保证。

**不指定零点时。** 每个合法半径向量至少有一个零点。若 w 自身为零点，失真为 1。否则取所有单点集合 Z={c}，c≠w。于是对 n≥2，固定名单 P 和赢家 w，得到

    sup_{σ 重排 P} D_σ(w) = sup_{σ 重排 P} D_σ^pol(w)。

见 Column.criterion、unordered、unordered_eq。左侧为所有一致距离，使用 [Biased.pointwise](../LeanSmallProblems/TopKVoting/Realize.lean)。右侧只用唯一核心和唯一非核心两类 polar 度量。写 t_c 为 c 上榜率，q_wc 为 w,c 同时漏选率。单点的第二个条件等价于

    (1+L)(1−t_c)−q_wc ≥ 1。

特别地，所有候选人的上榜率与两两共同漏选率已经足够算出这个问题的最优赢家。选择赢家时没有看到票内顺序，即最小化的是 min_w sup_σ D_σ(w)。原有序问题允许规则看过顺序后再选人，对应 sup_σ min_w D_σ(w)。不能交换这两个运算。这里对有序模型的等价性没有作额外假定。

## 2. 为何任意实数可以归结为两种二值半径

设 X=x_w。令 M 为所有列出 w 的票中 Y_i 的最大值，无此类票时取 0。令 H_i 表示列出 w，P_i 表示漏掉至少一名 Z 成员，均取 0 或 1。逐票有

    (X−M)(1+L)H_i + M(L+H_i)P_i ≤ X−Y_i+L D_i。   (1)

这是从 [Pairs.event_rows](../LeanSmallProblems/TopKVoting/Pairs.lean) 提出的逐票估计，适用于所有 L≥0。

若 H_i=P_i=1，则 Y_i=0，D_i≥X。若 H_i=0 且 P_i=1，则 D_i≥M。后一结论的理由是，取达到 M 的票 j，第 i 票的 k 人不可能都在第 j 票除 w 外的 k−1 人中。因此 i 列出了一个半径至少 M 的名字，又漏掉了零点。若没有票列出 w，则 M=0。其余两种情况用 Y_i≤X，以及 w 上榜时 Y_i≤M、X−Y_i≤D_i。平均后得到

    X−J ≥ (X−M)A+MB ≥ X min(A,B)。

第一种二值方案在 w 落选时每票贡献 1，在上榜时贡献至少 −L，故 J≥1−A。第二种方案只需在完整列出 Z 的票上确保 Z 在最前面。此时完整列出的票贡献 1，其余票在 w 上榜时贡献至少 −L，未上榜时贡献至少 1−L，故 J≥1−B。这证明了精确公式。两种方案各自仅用下界，涵盖空名单、完整名单以及 Z 大于名单长度的边界。

## 3. 固定顺序后何时仍能取等

现在完全固定有序票型 σ，L>0。只保留完整列出 Z 的票，在所有名字上画有向边 a→b，当且仅当至少一张保留票明确把 a 排在 b 前，包括 a 上榜、b 未上榜的情形。这里的边由比较关系定义，与[上一轮](top-k-all.md)的真实失败边不同。

[Column.ordered、cut_iff](../LeanSmallProblems/TopKVoting/Column.lean) 给出以下充要条件

    存在合法 x，x_w=1，J=1−min(A,B)
    ⇔ A≤B 或者 w 没有通向 Z 的有向路径。

A≤B 时用第一种方案。若 B<A，取等迫使 M=1，且 (1) 必须逐票取等。在每张完整列出 Z 的票上，右侧必须为 0，因 L>0 得 D_i=0。令 C 为所有实际零点。如果 b∈C 且 a→b，必有 a∈C。于是任何通向 Z 的路径上的起点也必须在 C 内，w 不可能在其中。

反之，取 C 为能到达 Z 的所有名字，允许长度为零。若 w 不在 C 中，就把 C 上的半径设成 0，其他半径设成 1。在所有完整列出 Z 的票上都没有从 C 外到 C 内的逆序。第 2 节第二种方案的贡献估计依旧成立。这个构造说明允许额外零点很重要。

## 4. 多组零点能否用同一次重排

给定任意有限集合族 F。要求对每个 Z∈F，每张完整列出 Z 的票都把 Z 放在最前面。充要条件是每张票所完整包含的 F 中的集合按包含关系构成链。必要性来自同一有序表的前缀都嵌套。充分性只需在每张票上按“该票完整包含但不含这个名字的目标集合数”从少到多排序。若 a 在某个完整集合 Z 中而 b 不在，计数严格偏向 a。

见 Column.compatible_iff 和 simultaneous。这是同时成为前缀的充要条件，因而是全部最大值共同实现的充分条件。若某些 A≤B 或可增加零点，前缀条件可以并非必要。没有主张不相容时全部最大值必然无法实现。

## 5. 路径能定量压低有序票型的上界

[Route.rebate](../LeanSmallProblems/TopKVoting/Route.lean) 保留了 (1) 在完整列出 Z 的票上的差额。任选 g_i∈[0,1]，要求漏掉 Z 成员时 g_i=0。若

    B + (1+L) 平均值(g_i H_i) ≤ A，

则

    J + L 平均值(g_i D_i) ≤ (1−B)X。                         (2)

证明时在完整列出 Z 的票上取 (1) 的 1−g_i 倍，加上平凡界 X−Y_i+L D_i ≥ L D_i 的 g_i 倍。平均后得到

    X−J ≥ (X−M)(A−(1+L) 平均值(g_i H_i)) + MB + L 平均值(g_i D_i)。

假设从 w 到某个 z∈Z 有一条长度 d≥1 的路径，每条边至少有比例 p≥0 的选民完整列出 Z 并报告这条比较，比例以全体选民为分母。要求 B+(1+L)p≤A。考察其中一条边 a→b，其报告比例为 f。若 p>0，在这些票上取 g_i=p/f，其余票取零，应用 (2)。每张相关票 D_i≥x_a−x_b，故

    Lp(x_a−x_b) ≤ (1−B)X−J。

当 p=0，用第 2 节即可。沿路径相加得到

    J ≤ (1−B−Lp/d)X。

不需要不同边使用不同选民，因为相加时右侧也乘了 d。第 3 节中 B<A 且存在路径时，总可以取正 p 得到严格改进。路径的选择可以依赖 Z 和 L，无需知道 x。见 Route.step、path、safety。

**对原模型的应用。** 如果 (1+L)t≥1 且 L≥1，对每个 c≠w 取 Z={c}。只要以下两条之一成立，就能排除对应的严格失败。

- 原有得分 (1+L)h_wc+Lq_wc≥1，其中 h_wc 是明确报告 w 在 c 前的比例。
- 存在上述路径，并且 B+Lp/d≥1，B+(1+L)p≤A。

每个 c 都过关时，w 对任意一致距离的失真至多 1+2L。见 Route.Checked、guarantee。该条件对固定次序是充分条件。它没有给出总能选到这样一名赢家的证明。

## 6. 一个固定的七人五票例子

每票列五名，左侧优先。下表是一个纸笔应用，Lean 验证了用到的通用定理和 Route.two_steps 的数值条件，未逐票形式化此表。

| 票 | 依次列出 |
|---|---|
| 1 | c w a d e |
| 2 | a c w f g |
| 3 | c w d e f |
| 4 | w a d e g |
| 5 | w a d f g |

取 L=1.2，w 每票上榜，故 A=2.2。对 a，w 在它之前的比例是 4/5。对 d、e、f、g 则均为 1。直接得分全部过关。唯有 c 的得分只有 2.2×2/5=0.88，且 B=0.88。第 1 票给出 w→a，第 2 票给出 a→c，都完整列出 c。取 p=1/5，d=2（此处 d 表示步数），则

    B+Lp/d = 0.88+0.12 = 1，    B+(1+L)p = 1.32 ≤ A。

故对给定顺序，赢家 w 的最坏失真至多 3.4。

现在只保留五张名单。若先选 w 再允许对手排顺序，任何其他名字的遗漏票数至少为一，a、d 恰好各被漏掉一次。每个单点测试均有 η=μ，最小 μ=1/5。由第 1 节得临界 L=4，失真为 9。若先选 w 以外的名字，对手只需把每票都列出的 w 放在首位，唯一核心 w 就使所选名字失真无穷大。因此这批名单下先选赢家的最优保证恰为 9。两种保证对应不同的信息条件，此例没有给出同一有序票型的 polar 与一般失真分离。

## 7. 验证和边界

- [TopKColumn](../LeanSmallProblems/TopKVoting/Column.lean) 和 [TopKRoute](../LeanSmallProblems/TopKVoting/Route.lean) 为新增模块。[TopKPairs](../LeanSmallProblems/TopKVoting/Pairs.lean) 提取 event_rows，保留了 event_bound 的原接口。
- [新增 41 项](../scripts/top-k/CheckColumn.lean)和[原配对 21 项](../scripts/top-k/CheckPairs.lean)均只用 propext、Classical.choice、Quot.sound。Lean MCP 通过 lean_diagnostic_messages 检查三个文件，lean_verify 抽查 16 项，均返回标准公理。客户端在所有结果返回后报告 asyncio 清理错误，另用 Lake 和 Lean 独立检查。
- 没有进行新枚举或专项文献查重。这里不主张优先权。每票漏两人、n≥5 的有序问题仍开放，原有[统一上界](top-k-all.md)不变。

复核命令如下。

    lake build LeanSmallProblems.TopKVoting.Route LeanSmallProblems.TopKVoting.Window
    lake env lean scripts/top-k/CheckColumn.lean
    lake env lean scripts/top-k/CheckPairs.lean
