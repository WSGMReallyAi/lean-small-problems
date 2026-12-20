# 人数、物品数和删除预算的联合范围

[Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) · [Hosseini 等的 sEF1](https://arxiv.org/abs/1907.02583) · [定义](../LeanSmallProblems/FairMany.lean) · [两人精确阈值](efk-threshold.md) · [原乘积判据](fair-descent.md) · [上一步的补偿方法](fair-layer.md) · [文献对照](fair-literature.md)

后续的[反例拼接与首次失败阈值](fair-join.md) 证明了固定人数下关于物品数的单调性，进一步把物品区间压到上端点，并给出跨人数的次可加性与极限。

人数 n≥1、物品数 m 均为任意有限数。效用在真包含下严格递增，不可比的包允许同价，值域只需线性序。所有存在性结论同时保证完整分配、全局帕累托最优（PO）和统一删除公平性。PO 也排除不完整分配的改善。每个目标包只在比较时删去至多 k 件，删除集对所有观察者相同。向量版允许目标包 i 的预算为 Kᵢ，仍对所有观察者共用。

本轮把三个问题分开。第一，估值不加额外条件，人数和物品数能怎样同时变化。第二，加入局部补偿条件后，全体人员的约束叠加能给出多大保证。第三，对一个固定实例，哪些人的预算可以同时独立变化。**无条件 m≤n+10、k=5 仍未解决。**

## 不加额外估值条件

### 给定物品上限，反求全人数通用预算

[FairPopulation](../LeanSmallProblems/FairPopulation.lean) 的 AllSizes M k 表示所有非空有限人口、所有 m≤M、所有允许估值都能得到上述分配。定义使用 [FairCover](../LeanSmallProblems/FairCover.lean) 的 Passes，AllSizes.solve 还原为任意线性序值域的存在性结论。**allBudget** 是使 AllSizes 成立的最小自然数。只固定预算，各实例的分配和删除集可以各自选择。

对 M>0，**allBudget_bounds** 证明

$$
\max(1,\lfloor M/4\rfloor)\le\operatorname{allBudget}(M)\le
B(M)=\max\left(1,\left\lceil\frac{M-3}{2}\right\rceil,
M+4-\left\lfloor\sqrt{8M+39}\right\rfloor\right).
$$

下界来自两人的精确阈值。**不存在一个固定 k 对所有有限 n、m 和所有严格递增估值都有效**，仅取 n=2、m=4k+4 即可排除正 k。上界 B 是从已有乘积判据和一两人结果求出的充分预算，未证明它等于真实最小值。

对正 k，上界的正向用法为

$$
M\le \min\{3+2k,\;k+\lfloor\sqrt{8k+23}\rfloor\}.
$$

先在 n≥3 同时使用乘积判据，再由单人情形和两人 4k+3 补齐。反求预算时，K≤M 下 $(M-K)^2\le 8K+23$ 等价于 $(M+4-K)^2\le 8M+39$，K>M 时直接处理。见 [FairBudgetBox](../LeanSmallProblems/FairBudgetBox.lean) 的 rim_small_start、populationBudget_iff、uniform_population。

### 整个参数区间只检查一个人口规模

固定 $1\le L\le U$、上限 M 和预算下限 K≥1。要覆盖全部 $L\le n\le U,\ m\le M,\ k\ge K$。令

$$
r=\max\left(L,\min\left(U,1+\left\lfloor\frac{\max(M-K,0)+2}{4}\right\rfloor\right)\right).
$$

**rim_box** 证明整段通过 RimRange 的充要条件为 $M\le L+2K$ 且 RimRange(r,M,K)。若 U 无上界，去掉外式中的 U 限制，见 rim_tail。单点 RimRange(n,m,k) 用 **RimRange.closed** 化成两个不等式。写 $d=\max(m-n-k,0)$，$p=\min(n-1,\lfloor(d+1)/2\rfloor)$，则检验 $m\le n+2k$ 和 $p(d+1-p)\le k+2$ 即可。

证明把原乘积条件改写成对所有自然数 $x<n,\ n+k+x+b\le m+1$ 要求 $xb\le k+2$。固定 x 后，让可用的 n 尽量小，得到 $n=\max(L,x+1)$。在由 x 决定人数的一侧，乘积上界为 $x(M-K-2x)$，整数峰值就是上述 r 对应的 x。另一侧直接使用 L 处的证书。若 L≤3，物品总量限制已处理小差额时的边界，剩余最大乘积可用平方界精确判定。

例子取 M=26、K=14、人数 3 至 5。三个规模的峰值乘积分别是 16、18、16，限额为 16。只查两个端点会漏掉 4 人。这个例子展示判据的局限，不能据此断言 4 人有反例。

### 剩余问题有多大

**allSizes_iff** 给出真正关于存在性的等价式。固定 M 和正 k，先要求 M≤4k+3。其余只需研究满足下列全部条件的规模，仍要覆盖这些规模的全部严格递增估值。

* $n\ge3,\ m\le M$。
* $m>n+k+\min(k,\lfloor\sqrt{4k+11}\rfloor-1)$。
* RimRange(n,m,k) 不成立。

**first_diagonal** 取 $M=4+k+\min(k,\lfloor\sqrt{4k+11}\rfloor-1)$，则 AllSizes M k 等价于恰好 3 人 M 件的普遍存在性。特别地，k=5 时任意人数至多 12 件已有保证，推进到 13 件只需且必须解决 3 人 13 件。即使这一点证明了，也还要处理 4 人 14 件以及更大的 n+10。

## 补偿条件下的联合计数

[FairReflow](../LeanSmallProblems/FairReflow.lean) 的 reflow_at 将原来的共同下界推广到目标预算向量 K 和保留件数向量。原有 reflow_rows 接口保留。无解时，取每个目标都留一件，得到同一组下界 f 和每人一份失败分配 Yⁱ。记 Bᵢ=Yⁱ(i)。每人的实际效用都达到下界。在 Yⁱ 中重新分配、保持其余人实际效用且留一件时，i 最多达到 fᵢ。留两件时严格低于 fᵢ。

[FairJointBudget](../LeanSmallProblems/FairJointBudget.lean) 的 joint_obstruction 在所有失败包中取 $s_i=|B_i|-K_i$ 最小的一个。设公共例外集 H 有 e 件，e≤每人预算。删掉例外后仍能留下 sᵢ 件，引发某位 q 的严格需求。假设 sᵢ≤t，而 $|B_q|\ge K_q+s_i$ 时能在 Yᑫ 中给 q 至少同样的效用，留一件且其他人不变差，就矛盾。于是所有 $|B_i|\ge K_i+t+1$。

接下来在任意一份 Yʲ 中，若有人拿到不含例外且至多 t 件的包，就试在他自己的失败分配中让他达到该包效用并留两件。若都能做到，则每个不含例外的包至少 t+1 件，含例外者至少一件。给每件普通物品权重 1、每件例外物品权重 t+1，总权重至多 m+te。每人占至少 t+1，主人 j 还多占 Kⱼ。于是无解必须满足

$$m+te\ \ge\ n(t+1)+K_j\qquad\text{对每个 }j.$$

[FairBudgetTests](../LeanSmallProblems/FairBudgetTests.lean) 的 flexible_budget 允许对每人每个短包独立选择直接比较或冲突补偿。前者要求对任意 $K_i+|A|$ 件包都有一个真子包不差于 A。后者沿用 [Substitutes](../LeanSmallProblems/FairConflict.lean) 的含义。任意两个不同的人，暂持的包 P、Q 都含冲突物品 x∉H，另有与两包均不相交的至少 c+b 件备选物品。至少有一方愿意放弃 x，换取其中至多 c 件而不变差。选择哪一方及哪几件可以随情形而变。personal_rates 还允许逐人指定 c、b。

### 补偿参数的完整算术范围

[FairRateRegion](../LeanSmallProblems/FairRateRegion.lean) 固定共同参数 c≥1、b≥0，记 $\beta=\max(b,1)$。充分判据为存在自然数 t 满足

$$ e\le k,\quad (c-1)t+\beta\le k,\quad m+te<n(t+1)+k.$$

* **Rate.region_iff** 给出所需最小 t。若 m<n+k，可取 0。否则需要 e<n，且最小 t 为 $\lfloor(m-n-k)/(n-e)\rfloor+1$。
* **Rate.supply_range** 在 c>1 时消去 t。要求 $e,\beta\le k$ 且
  $$m<n+k+\left\lfloor\frac{k-\beta}{c-1}\right\rfloor\max(n-e,0).$$
* **Rate.box** 对 $n\ge N,m\le M,k\ge K,e\le E,c\le C,b\le B$，只需在 $(N,M,K,E,C,B)$ 检查一次，连同一个 t 也能通用。每个实例仍须通过自己的补偿测试。
* **Rate.all_supplies** 固定 k、e、c、b，算术判据覆盖所有 n≥N 和所有 m 当且仅当 $e<N,\ e\le k,\ c=1,\ \beta\le k$。这里的必要性仅针对这套计数。此前 single_compensation 对 c=1 还可以直接避开全部例外，无须 e<N。

例如 e=0，c=2，b=1，三件备选中至少一方接受至多两件。**population_pairs** 保证 $m<(n+1)k$，旧 pair_compensation 保证 $m\le n+3k-3$。取 k=5，新保证为 $5n+4$。若要四件备选才行，取 b=2，仍可到 $4n+4$。这些都是有额外假设的结论。

## 各人的预算能否独立变化

### 指定一部分人，分别计算他们的贡献

[FairBudgetVector](../LeanSmallProblems/FairBudgetVector.lean) 的 **vector_budget** 给每个人独立的剩余件数目标 dᵢ，允许按目标包指定不同的例外集 Eᵢ。若有某个目标未达到，选 $K_i+d_i+1-|B_i|$ 最大的人。对索要者 q 和剩余包 A，这给出

$$|B_q|\ge\max(K_q+1,\ K_q+d_q+|A|-d_i).$$

Across 要求在此件数下可为 q 安排 A 的效用并留一件。矛盾迫使每个目标都达到。再任选不含 j 的人员子集 S，对 i∈S 证明达到下界须至少拿 pᵢ+1 件。其余人只需非空。于是只要

$$m<n+K_j+d_j+\sum_{i\in S}p_i$$

就保证有解。

**quota_extra** 指定一位 j 不受额外比较限制。对每位其他人 i，取 pᵢ≤Kᵢ，要求任意 Kᵢ+1 件包中都能删去一件，使剩下的包严格优于任意指定的 pᵢ 件包。此时 S 取 j 外的全体，dⱼ 可取所有 pᵢ 的共同下界，其他 dᵢ 取 0。这样比只加一次各人配额的 quota_bound 多出 dⱼ。**one_exempt_quota** 在公共 k、共同 p 时给出 $m<n(p+1)+k$。例如 k=5、n≥6、m≤n+10，除一人外只需对任意六件和任意指定单件，六件中能找到五件严格胜过该单件。

### 预算之间可以相互补足

[FairBudgetBalance](../LeanSmallProblems/FairBudgetBalance.lean) 的 **balanced_rates** 适用于任意有限 n、m。对 i≠q，要求 x∉Eᵢ 时，涉及 q 的冲突都能在 $1+b_{iq}$ 件备选中让至少一方接受一件补偿，且 $|E_i|\le K_i$。若存在非负整数 dᵢ 满足

$$d_i+\max(b_{iq},1)\le K_q+d_q\quad(i\ne q),$$

则每个 dᵢ 同加 m 不改变不等式。此时 vector_depth 迫使每个失败包都超过物品总数，矛盾。

当所有人共用 H，备选件数只依赖 q，记 $\beta_q=\max(b_q,1)$。**pair_potential** 精确消去 d，**pair_budgets** 给出相应存在性结论。只需

$$K_i\ge |H|,\qquad K_i+K_j\ge\beta_i+\beta_j\quad(i\ne j).$$

必要性对 d 的可行性而言，由两个方向相加得到。充分性直接取 $d_i=\max(\beta_i-K_i,0)$。共同 b=r≥1 时只需看最小的两份预算。**one_intact** 取 H 为空，给任意指定的 j 零预算，其余人 2r。所得分配中所有观察者看 j 的整包都不嫉妒。例如 r=1 须有两件备选时至少一方愿换一件。

**pair_projection** 刻画任意子集 S 的独立调节范围。给 S 中每人一个预算下限 Lᵢ。只要且只要这些下限满足上面的单人条件和 S 内所有两人条件，便能为外部人员选择固定下限，使判据同时覆盖 S 内所有 $K_i\ge L_i$ 的组合。**budget_box** 进一步指定外部预算。取 $z\ge0$ 覆盖 S 中所有 $\beta_i-L_i$，对每个外部人 j 取下限 $\max(|H|,\beta_j+z)$ 即可。在同一实例上，分配本身和每份包用的删除集都可固定。这个结论不声称所有可行分配都必须满足两两预算条件。

## 验证和后续

本轮新增 7 个模块，推广 FairReflow，保留旧接口。全仓 lake build 通过，已有 Erdos677 开放问题警告保留。8 个模块的 58 项公开定理和引理以独立 Lean 文件运行 #print axioms，依赖均为 propext、Classical.choice、Quot.sound。通过本地 lmcp 使用 lean_diagnostic_messages 和 lean_verify，重点核查 rim_box、uniform_population、first_diagonal、allBudget_bounds、vector_budget、Rate.supply_range、one_intact。专题无 sorry 或 native_decide，未枚举。陈述与证明自写，模型 GPT-6（OpenAI Codex）。未存档，待独立 AI 复核、人工核对及进一步查重，不主张首创或真实阈值最优。

下一步可将 [同一批失败分配上所有外部物品的需求](fair-layer.md) 用于 Across。当前 RateMatrix 要求每个方向上所有局部冲突都可处理。无条件证明需要用实际可能同时出现的冲突取代这个全称条件，特别要检查两方向补偿都失败时是否还能找到共同的替代分配。三人十三件也是检验该方法的首个具体规模。
