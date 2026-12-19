# 双输入 CHSH 多接收者问题的文献比对

[原模型和统一构造](chsh-many.md) · [量子版推导](chsh-quantum.md)

## 应如何定位结果

目前最值得保留的是联合命题。给定每位接收者的两个带符号贡献，存在**同一个**分布，同时最小化每一个输入组合下每一个群体能观察到的总变差，并允许任意指标集。进一步可把输入相关预算下的总分问题精确化为有上下界的差分约束。此次检索没有定位到逐项覆盖上述量词的论文。不能据此声称首创。下列工作使若干更宽泛的新颖性表述站不住脚。

## 1. 共享阈值和单配性

- [Kujala 和 Dzhafarov，Contextuality and dichotomizations of random variables，定理 3–5](https://arxiv.org/pdf/2105.03718v3)。定理 5 明确允许任意指标集，给出 Yᵢ=1{U≤pᵢ}，定理 4 也明确处理乘积 σ 代数。我们的左段取 pᵢ=|uᵢ(0)|，右段取 pᵢ=1−|uᵢ(1)| 后对指示变量取补。于是激活变量的耦合已有直接先例，包括不可数情形。[早期有限版](https://arxiv.org/pdf/1604.04799)见定理 1。其优化目标是二元耦合中的一致概率。还需加上公平符号、CHSH 符号规则、群体事件在重叠区间外的配对和可达下界，才能推出这里的结论。
- [Toner §4](https://arxiv.org/pdf/quant-ph/0601172v2) 给出两接收者无信号总分菱形。[Pawłowski 和 Brukner 式 (2)–(9)](https://arxiv.org/pdf/0810.1175) 给出多个接收者的 Bell 总和界和分组论证，其中接收者数量与每位接收者的输入数相配。[Ramanathan 和 Horodecki](https://arxiv.org/pdf/1402.4453) 以矛盾数加强 XOR 游戏的无信号单配性。没有看到逐输入、逐群体的 TV 预算充分性。
- [Kłobus 等 §2–4，特别是式 (6)–(18)](https://arxiv.org/pdf/1408.1223) 用三元符号的相关三角不等式，通过另两方输出乘积的分布变化量化信号。与我们的必要性证明直接重合。该文式 (4) 是一项 CHSH 加外部相关项，后续研究信道容量。我们的 TV 最优性还需要对整个群体所有可测事件给出统一上界。
- [Horodecki 和 Ramanathan 命题 18、补充材料式 (103)](https://arxiv.org/pdf/1611.06781) 已实现两组 CHSH 同为 4。以中间方为 Alice 即为两接收者全部激活时的构造。[Weilenmann 式 (7)–(9)](https://arxiv.org/pdf/2311.07696) 另研究允许对联合相关性施加影响的熵单配性。这里没有假定特定时空排列或把允许的概率表解释成物理通信协议。

### 统一预算的总分版还有简短的凸混合推论

δ=0 时若所有绝对分数≤2，Alice 恒输出 +1，各人两输入都用均值 Sᵢ/2 的独立符号即可。否则仅一位 k 超过 2，令 w=(|Sₖ|−2)/2。权重 w 用一对带符号的 PR 盒，其余接收者贡献为零。权重 1−w 用局域盒，k 得到带符号的 2，其余目标除以 1−w 后至多为 2。w=1 时其余目标全零。

0<δ<1 时，把每个 |Sᵢ| 分为至多 4δ 的部分和剩余部分。用权重 δ 的全激活盒加各自独立翻转实现前一部分，所有群体的 TV 最多为 1。余量除以 1−δ 后满足无信号条件，因两项都超过 4δ 时可从和中扣去 8δ，只有一项超过时用单项界。δ=1 直接用前一部分即可。任意指标集上的独立翻转可用乘积概率。这说明只以统一预算总分公式为卖点较弱。这个混合论证一般不会同时最小化每个群体的信号量。

## 2. 有限路径判据已有一般理论及 Lean 代码

- [Gonczarowski，Satisfiability and Canonisation of Timely Constraints，定义 1.4、引理 2.4](https://arxiv.org/pdf/1304.5643)。任意基数，差分上界，取路径长度下确界的负数得到逐坐标最小解。设 Bᵢ=|Sᵢ|/2，把本项目的边 i→j 反向，权重取 1+d(y,C)−Bⱼ，得到 aᵢ−aⱼ≤1+d(y,C)−Bⱼ。平行边可取下确界。非零起点下界可用增加参考顶点或平移变量处理。无限图上只检查有无负环通常不够。
- **直接的一般覆盖**。[Gershuni，Closed-walk criteria for equations and inequalities on graphs，例 2.3、定理 4.1(c) 及紧随其后的上下界判据](https://arxiv.org/pdf/2612.11522v1)。取扩展实数为每个顶点的完备格，边映射为加上有限实数 Bⱼ−1−d(y,C)，保持非空上确界。初值为 max(0,Bᵢ−1)，上限为 min(1,Bᵢ)。定理直接给出所有有限走法像的上确界。若不超过上限，解自动为实数。若超过上限，必有一条有限走法已超过。已核对 [Multitubes 的 Paper.lean，339–366 行](https://github.com/elazarg/multitubes/blob/c9b71c5/Paper.lean#L339-L366) 的 least_lax_section 和 lax_sections_between_bounds，未编译该外部仓库。
- 因此不应把取上确界、无限图可行性或有限反证书作为新的一般图论定理。项目中的具体工作是证明 CHSH 总分分拆与这组差分约束双向等价，并把可行解提升到一张联合概率表。有限证书只指有限条预算约束，不保证所涉群体有限。

## 3. 量子版

- [Toner 和 Verstraete 定理 1、式 (13)–(14)](https://arxiv.org/pdf/quant-ph/0611001) 已给出共同 Alice 测量下两接收者的完整圆盘。式 (13) 的第三个量子比特是可分离的 |+⟩ 因子。因此即使原文未写出任意指标集公式，只要有一个分数大于 2，就把该位对应到强的一侧，其余接收者复制弱侧局域策略并按需翻转，足以得到全部允许的总分。若均不超过 2，用局域策略。不能把总分结论包装成全新量子单配性定律。
- [Kurzyński 等第 2–3 页](https://arxiv.org/pdf/1010.2012) 已用反对易算符的相关互补性导出单配性。[Woodhead、Acín、Pironio 式 (212)–(213)](https://arxiv.org/pdf/2007.16146) 直接给出了不同接收者分别关联 Z、X 时两相关系数平方和至多 1，正是量子版归一化交叉约束。另见 [Pauli 相关约束 §2.3](https://arxiv.org/pdf/2107.08894)。
- [Ramanathan 和 Mironowicz](https://arxiv.org/pdf/1704.03790)、[Bell monogamy relations in arbitrary qubit networks](https://arxiv.org/pdf/1801.03071) 研究网络中的 Bell 不等式和平方和界。界的常数能达到与刻画所有带符号坐标的联合可达域不同。[Schleppy 和 Soljanin](https://arxiv.org/pdf/2608.17201) 的逐人猜测游戏也与归一化贡献有关，其定理 IV.1–2 具体研究两人猜测三个 Pauli 基的加权胜率。
- 目前未找到同时给出共同参数椭圆的逆向构造、任意接收者逐设置贡献的投影和最小三人检查规模的文献。该方向值得优先复核。这里的“三人”均指三名接收者，另有 Alice。

## 检索记录与限制

使用 Exa、alphaXiv、arXiv 原文及 GitHub 代码搜索。Liner 返回额度不足，没有用它支撑结论。主要英文检索组合包括 CHSH monogamy / signaling strength / total variation / jamming / relativistic causality / PR box broadcasting、multimaximal coupling / infinite binary variables、infinite difference constraints / feasible potentials / closed walks、Toner Verstraete / many Bobs / simultaneous region、anticommuting observables / Pauli correlation constraints / one-at-a-time guessing。排除了重复测量同一粒子的顺序模型以及每对允许 Alice 单独优化测量的模型。

GitHub 的 multimaximal、CHSH monogamy、CHSH Toner、CHSH coalition 配合 language:Lean 检索还找到 [formal-papers-2023 的循环系统定义](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2305.16574/Papers/arxiv_2305_16574/Defs.lean)。未查到完整的多人联合预算定理。未覆盖所有语言、未索引仓库或所有引用链，未做优先权认证。
