# 跨学科选题第三轮

A 后续已完成 [Lean 证明及非对称推广](chsh.md)。以下为当时的纸笔筛选，未枚举、未编译、未独立复核。行数只估目标片段。查重限公开 GitHub Lean 代码、部分本地参考库和相关论文，未确认首创性。

## A　允许有限信号时，两组 CHSH 值的精确范围

[Toner §4，式 (4.3) 前后](https://arxiv.org/pdf/quant-ph/0601172)。先做三方条件概率表。量子态与测量到无信号分布的推导另计。原文用线性规划说明无信号上界。以下为拟做的带参数版本。

输入 x,y,z 取 0 或 1，输出 A,B,C 取 ±1。要求 AB 边缘与 z 无关，AC 边缘与 y 无关。固定 y,z 后，x 从 0 改为 1 时 BC 联合分布的总变差至多 δ，0≤δ≤1。这里总变差为事件概率差绝对值的上确界。记 S 为 AB 四个相关系数按 +++− 求和，T 同理取 AC，A 使用同一对设置。候选精确区域为

    |S| ≤ 4，|T| ≤ 4，|S| + |T| ≤ 4 + 4δ。

对 y≠z，把 x=0 的 AB、AC 两项以及 x=1 的两项放在一起。前两项逐点用 AB+AC≤1+BC，后两项用 ±(AB−AC)≤1−BC。取期望后此组至多为 2+E₀(BC)−E₁(BC)≤2+2δ，因为 BC 的期望是事件 B=C 的概率的两倍减一。两组相加正好覆盖八项。分别翻转 B、C 得绝对值。单项界来自相关系数至多为一。

取均匀随机符号 A，令 B=A(−1)^(xy)，C=A(−1)^(xz)，得 (4,4)，此时 y≠z 时 BC 完全揭示 x。把 C 换成独立均匀符号得无信号 (4,0)。以前者权重 δ 混合，得 (4,4δ)。交换 B、C 以及分别翻转符号，得到全部顶点。凸组合保持边缘条件和总变差界。形式化亦可在第一象限先连两端点，再与原点混合或独立随机翻转输出缩小各坐标。δ=0、1 需覆盖。δ>0 的构造允许信号，不能解释为量子态。

Lean 可用有限和与实数不等式。先做两组上界约 150–350 行，再做概率表、混合和区域充分性，合计约 600–1200 行，无需枚举策略。若只做上界，甚至只需两个 B=C 事件的单侧差界（取绝对值版本时用双侧）。

部分重合。[Lean-QIT](https://github.com/QuAIR/Lean-QIT/blob/8a931d4bda61ba503cfc0728704cfef5dedf2cff/QIT/Nonlocality/Bell.lean) 涉及 Bell 场景，GitHub 搜 monogamy CHSH 也有标准命题相关命中。近邻文献 [Kłobus 等](https://arxiv.org/abs/1408.1223) 式 (4) 为一组 CHSH 加一个外部相关项，讨论违反单配性和通信能力。暂未定位同一 δ 区域的 Lean 证明，需继续查文献。

## B　固定权重下共形预测的精确尾部质量

[Barber 等 v5](https://arxiv.org/pdf/2202.13415) §6 式 (24)–(26)、Theorem 2。非负有限权重和为一，0≤α<1。令 β 为质量不超过 α 的所有下标子集的最大质量。对任意实分数向量 r，严格高于加权 1−α 分位数的集合质量至多 β。由分位数定义，低于或等于阈值的质量至少 1−α，取补集即得。反之取达到 β 的集合赋分 1，其他赋 0，分位数恰为 0，达到 β。零权与同分均适用。等权 N 项退化为 floor(Nα)/N。

把原式 (25) 的 α 换成 β，沿原证明在有限样本空间得到误覆盖上界 β 加原加权总变差误差项。仅对确定性尾部质量断言最优。不要将其直接解释为给定学习算法或给定各项总变差时最优。Lean 可先用 Finset.exists_max_image 证明存在极大子集，毋须实际遍历子集。约 120–250 行，有限概率版另约 350–750 行。若要求对具体权重计算 β 则另议。

部分重合。[formal-papers](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Statistics/Nonparametric/ConformalOrderStatistic.lean) 有共形预测次序统计量。搜 beyond exchangeability 未查到同一有限加权结论。原文另引 Harrison Lemma A.1。

## C　有序实例还原已有直接覆盖

[Barman 与 Krishnamurthy Theorem 2](https://arxiv.org/pdf/1703.01851) 的逐次选取保证已见 [FairDivisionMMSV2.lean](https://github.com/arr-research/arr-research.github.io/blob/17b32c8158f56c50292d57a7a2aed45ca90099b0/papers/2026/11/41/ARR-2026-41TR9NBJVV9QKVP1/versions/v2/src/lean/FairDivisionMMSV2.lean) 的 ordered_reduction_lift（自然数估值）。不优先重做。若需要实估值存在性版本，可把第 g 个位置连到该位置持有人心中的前 g 件。任意非空位置集的最大位置至少是集合基数，故 Hall 条件自动成立。Mathlib 有 Finset.all_card_le_biUnion_card_iff_exists_injective。预计 200–450 行，无需枚举，不涵盖多项式运行时间或全篇。
