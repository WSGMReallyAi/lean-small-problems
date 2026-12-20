# 每票遗漏任意 m 人的确定性失真上界

## 结论和量词

沿用 [Sun–Zhu v2 §2、§6](https://arxiv.org/pdf/2607.03564v2) 的有序报告模型。n 名候选人，每位选民按顺序报告 k=n−m 名不同候选人。上榜者排在遗漏者前面，两名遗漏者之间不作比较。任意有限非空选民集，距离允许并列。规则读完全部报告就选出一个人 w，对所有相容的伪度量以及所有对手 o 同时满足 C(w)≤D C(o)。因此结论也适用于度量。按代价不等式表述可包括最优代价为零的情况。

令 ρ 是方程 ρ²(ρ−1)=1 在 (1,∞) 上的唯一根，约为 1.465571232。左端在此严格递增。φ=(1+√5)/2。对 **0≤m<n**，

    W_{n−m}(n) ≤ 1 + 2 max{ρ, √(2+m/n), m/(n−m)}.                  (1)

[Lean 主文件](../LeanSmallProblems/TopKVoting/Arbitrary.lean) 的 Arbitrary.omissions 证明 (1)。weighted 通过 [Stride.weighted_iff](../LeanSmallProblems/TopKVoting/WeightedVote.lean) 把相同保证推广到任意非负实权重，赢家可以依赖权重。下面的直接计数规则和 Python 程序用等权选票。对任意权重的存在性定理没有验证这段 Python 程序。

**更强的有限规模判据。** 取 1≤m<n，ρ≤L≤φ。只要

    1/(L−1) + (m−1)/(L²−2) ≤ n,                                  (2)

就有 W≤1+2L。左端严格递减。代 L=3/2 得 4m≤n+2 时 W≤4。代 L=ρ 得 n≥ρ²+(m−1)/(ρ²−2) 时 W≤1+2ρ≈3.931142464。Lean 的 dense 另给出只需整数运算的充分条件 677m≤100n+462，覆盖 (n,m)=(16,3)。例如每票漏三人，n=10 时 (2) 给 4，n=12 时给约 3.96739437，n≥16 时给 1+2ρ。界的端点取等也适用。

| 输入 | 结论 |
| --- | --- |
| n=0，m=0 | 没有可选的赢家。no_winner 证明任意实数 D 都无法满足规则的存在量词 |
| m>n | 报告负数人没有定义。不能借自然数截断减法将其当作空票 |
| n=1，k=0 或 1 | 唯一赢家的失真为 1，见 sole |
| n≥2，k=0 | W=∞，见 blank。对空报告选出的 w，把所有选民放在另一候选人处，令 w 距离为 1 |
| n≥2，m≤1 | W=3，见 complete_exact。未报告者之间没有待决的比较 |
| k>0，m/k≥φ | W=2n/k−1，见 [Golden.exact_value](../LeanSmallProblems/TopKVoting/Golden.lean) |
| m=2，n≥5 | 已有[专门的 3.68 上界](top-k-uniform.md)，继续取较强者 |

以往 [Golden.upper](top-k-golden.md) 的一般界是 max{2+√5,2n/k−1}，使用 Frank–Peters 的前缀规则和求和证明。在 0≤m/n<1/φ 时，(1) 严格降低其中的常数项。固定 m 时，(2) 在足够大 n 下统一给出 1+2ρ。若 m 随 n 任意增长，不存在独立于 n,m 的有限常数，k=1 时已有 2n−1。本文给的是上界，尚未确定整个稠密区间的精确值，也没有给出一般 polar 等价性的判定。未进行本结果的独立文献查重。

## 从代价到相邻深度

等权选民中均匀随机取一张票。t_a 是上榜率，h_ab 是明确把 a 排在 b 之前的比例。设

    T=2−L,  f(t)=1−L+Lt,  u=L−1,  δ=L²−2.

在上述 L 的范围有 0<δ≤u，(1+L)T≥1，f(f(T))=1−L²(L−1)≤0。称 t_a≥T 的人为高覆盖者。用 s 表示当前深度或前一深度，t'_c 是前 s 名中的覆盖率。比较 h 一律按当前深度计算。

沿用 [Biased](../LeanSmallProblems/TopKVoting/Biased.lean)、[Cycles](../LeanSmallProblems/TopKVoting/Cycles.lean) 和 [Paths](../LeanSmallProblems/TopKVoting/Path.lean)。若 (1+L)t_a≥1 且有非负半径向量 x，x_b=0，使 a 的 biased 失真大于 1+2L，记作 a→b。每条边可用不同的 x。记 X=x_a，Z_i 为 a 的后缀最小半径，I_i 为本票最大非负半径下降。失败等价于

    E[X−Z_i+L I_i] < X.

删去每张票最后一位只会减少比较，Z_i 不降，I_i 不升。如果 a 在短票仍达门槛，该边仍存在。见 shorten。

**跨深度支付。** 取 M 为列出 a 的票上 Z_i 的最大值。若第 j 票中 c 不在前 s 位，则 M−x_c≤I_j。事实上，在达到 M 的第 i 票上，比 a 靠前者至多 k−1 人，故第 j 票前 k 名中至少有一名 d 在第 i 票上属于 a 的后缀。于是 x_d≥M。第 j 票上 c 至早排第 k，故 d=c 或 d 排在 c 之前。见 capped。这个论证允许很多选民同时把 c 放在第 k 位。

由此得到以下三条只涉及报告的推论。设 a→b，t_a≥T。

1. **进入约束** h_ab<f(t'_b)。写 A=X−M。逐票损失至少为 A(1+L) 乘 a 上榜指示量，加上 M 乘「a 在 b 前的指示量加 L 倍 b 不在前 s 名的指示量」。对列出 a 的票分别考虑 a 在 b 前和 b 在 a 前。未列出 a 时由跨深度支付给出。取平均，若结论不成立则损失至少为 A+M。见 incoming。
2. **反向比较** 若 t'_a<T，则 h_ba≥f(t'_a)。由 [Bridge.opposite](../LeanSmallProblems/TopKVoting/Bridge.lean) 和 AllSizes.weak_edge 得 t_a−h_ba+L(1−h_ba)<1，故 (1+L)h_ba>1。而 (1+L)f(T)≤1。见 forward。
3. **沿边传递** 对 c 异于 a,b，若 t'_c<T 且 h_ac≥f(t'_c)，则 h_bc≥f(t'_c)。见 row 和 propagate。

第三条的细节如下。写 R=min(M,x_c)，O 为出现 c 在 b 前、b 在 a 前且 a 上榜的比例。逐票不等式取平均得到

    E[X−Z_i+L I_i] ≥ A(1+L)t_a + (M−R)(h_ac+L(1−t'_c))
                      + R(h_ab+L(1−h_bc)) − min(A,R) L O.

当 c 在前 s 位或 a 上榜时，可直接用 Paths.path_row。若 c 不在前 s 位且 a 未上榜，当 b 在 c 前时只需 I_i≥M−R，来自跨深度支付。否则 b 也未上榜，I_i≥M。这样覆盖了原路径估计无法直接处理的最后一位。

反设 h_bc<f(t'_c)。中间系数 h_ac+L(1−t'_c)≥1，且 f(h_bc)<f(f(T))≤0。减去 X 后右端至少为

    min(A,R) [(1+L)t_a−1 + h_ab−f(h_bc) − L O].

由 O+h_ac≤t_a，方括号至少为 t_a−T+h_ab+L(h_ac−h_bc)≥0，与失败矛盾。

## 直接从报告选赢家

先在完整报告上建立候选集 U。保留所有 t_a≥T 且对每一名 t_c<T 的人都满足 h_ac≥f(t_c) 的 a。若 a∈U 且 a→b，进入约束保证 b 也达到门槛，沿边传递保证 b∈U。

从深度 0 的全零分数开始，逐次加入一位。当前深度 j，只考虑前 j−1 位中覆盖率 t'_c<T 的参照人 c。a 对 c 得一分当且仅当 a≠c 且当前的 h_ac≥f(t'_c)。当层总分记为 N_a。令 B 为上一层最大整数分数加 1，更新

    K_j(a) = (B+1) N_a + (若 t'_a<T 则取 B，否则取 K_{j−1}(a)).

对任一高覆盖者间的真实失败边 a→b，必有 K_j(a)<K_j(b)。原因是 a 的每一分 b 都能得到。参照人恰为 b 时由进入约束排除 a 得分，其他情形用沿边传递。若 a 在前一层低于门槛，则 b 由反向比较另得参照人 a 的一分。故同分时 a 必然在前一层达到门槛。这时若 b 上一层低于门槛，其附加分严格较高。否则删掉最后一位，继续用上一层的严格增分性质。深度 0 没有高覆盖者。见 marks、key、increase。

因此只需在非空 U 内选最终分数最大者，平手选编号最小者。真实失败必然指向分数更高的集合内成员，矛盾。[Biased.transfer](../LeanSmallProblems/TopKVoting/Biased.lean) 把半径检验转回所有相容几何实现。见 select、winner、winner_safe、metric。规则不需要知道任何真实距离。只要 U 非空，即使 (2) 不满足，这个针对当前选票的保证仍成立。

## 为什么候选集非空

若 U 为空，每位高覆盖者 a 都有一名低覆盖者 c 使 h_ac<f(t_c)。凡列出 a 却未列出 c 的票都在 h_ac 中。于是共同遗漏率满足

    q_ac ≥ 1−t_c−h_ac > 1−T−f(T) = δ.

仅在遗漏至少一名低覆盖者的票上计数。每名被遗漏的低覆盖者记 1/u，每名被遗漏的高覆盖者记 1/δ。每名低覆盖者的平均分大于 1，因为其遗漏率大于 u。每名高覆盖者的平均分也大于 1，因为仅与上述 c 共同遗漏的概率就大于 δ。总分期望严格大于 n。

然而每张计分票至少有一个位置给低覆盖者，且 0<δ≤u。其总分至多为 1/u+(m−1)/δ，与 (2) 矛盾。这里一人一票至多计一次，不要求各人的遗漏事件独立。见 joint、slots、available、bound 和 finite_bound。

若取 (1) 中的最大值为 L 且 L≤φ，则 δ≥m/n，故 (2) 左端至多为 m/δ≤n，m=0 另由完整排序处理。L>φ 时直接用 Golden.upper。稀疏段 m/k≥φ 时，m/n≥1/φ，且 m/k 同时支配另外两项，因而 (1) 也达到已有精确值。

## 运行和复核

[等权实现](../scripts/top-k/arbitrary.py) 读入一个 JSON 对象，编号从 0 起。无遗漏或仅漏一人时按选民输入顺序作 plurality veto。每人提供一张首选票签，再从剩余票签中删去自己最不喜欢的一张，最后删到的候选人获胜。稀疏段按 [Golden](top-k-golden.md) 取第一层上榜率达 k/n 的候选人，平手取最小编号。多名候选人且空报告时返回编号 0，没有有限保证。

其余情形中，程序直接使用 (2) 允许的最小 L。因为 φ²−2=φ−1，L=φ 时左端是 mφ≤n，可行。给定正分母的有理数 z，判断 L<z 只需 z>1、z²(z−1)>1 且 (2) 在 z 处严格成立。把 t<T 写成 L<2−t，把低覆盖参照人的 h≥f(t) 写成 L≥(1−h)/(1−t)，每一步只需整数乘法和比较。当层逐票更新两两比较次数。对于 V 名选民，稠密段使用 O(kn(V+n)) 次基本计数及算术操作，按层保存 n 个分数、比较计数和已见名单。分数的二进制长度为 O(k log(n+1))。

    echo '{"n":6,"ballots":[[0,1,2,3],[2,3,4,5],[4,5,0,1]]}' | python -B -S scripts/top-k/arbitrary.py
    python -B -S scripts/top-k/check-arbitrary.py
    lake build LeanSmallProblems.TopKVoting.Arbitrary
    lake env lean scripts/top-k/CheckArbitrary.lean

**500 人手算对照。** [原例](top-k-polar.md) 取 (n,k)=(12,9)，四组分别 223、157、75、45 人，票面依次从编号 0、1、2、3 起连续列九人。脚本选出 B，编号 1。这一份报告上其最坏失真正好为 963/277。取 L=343/277，上榜门槛 (1+L)t_B≥1 已满足。由 [AllSizes.weak_edge](../LeanSmallProblems/TopKVoting/All.lean)，若有更坏的半径攻击，其零点 c 必须满足 (1+L)h_Bc+Lq_Bc<1。对 A，左端为 ((1+L)157+120L)/500=1。对其余不同于 B 的人，h_Bc=380/500 已足够。零点不能是赢家本身。结合四组半径下界得此结论。这里的精确值只针对这一份报告，(2) 对整个规模的保证更宽。

**验证边界。** [检查脚本](../scripts/top-k/CheckArbitrary.lean) 输出 44 项声明的类型及公理依赖，仅 propext、Classical.choice、Quot.sound。目标和全仓构建均通过，全仓已有的 Erdős 677 占位证明与本题无依赖关系。Lean MCP 最终诊断无消息，lean_verify 抽查 18 项均为标准依赖。Lean 验证了实数比较下的选法及上界。Python 实现、复杂度分析及上述 500 人手算使用纸笔核对和[回归样例](../scripts/top-k/check-arbitrary.py)，没有完成代码等价性的形式化。
