# 两份不交的替代包、任意重分配与共同 Hall 缺口

[上一轮的共同下界](fair-owner.md) · [定义](../LeanSmallProblems/FairMany.lean) · [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) · [Hosseini 等的 sEF1](https://arxiv.org/abs/1907.02583) · [已有文献对照](fair-literature.md)

后续见[单层替换与共同补偿](fair-layer.md)，给出一般 k 的单层替换序保证和无排序的反例必要条件。

有限 n≥1 人、m 件不可分物品、正整数 k。每人对包的效用取值于线性序，对真包含严格递增，不可比的包允许同价。结论均为存在完整分配，同时满足统一 EFk 和全局帕累托最优（PO）。每个目标包选至多 k 件，仅在比较时删掉，所有观察者共用这一选择。PO 也排除来自不完整分配的改善。k=1 时统一 EF1 即 sEF1。未要求加性。

**任意人数的无条件 n+10 仍开放。** 这里的 n+10 专指 m≤n+10 且 k=5。下列四行任一项单独成立即足够，严格递增始终保留。

| n+10 的充分条件 | Lean 定理 |
|---|---|
| 可任意指定一人不受以下约束，其余每人都认为任一六件包严格胜过任一三件包 | [exempt_owner](../LeanSmallProblems/FairTwin.lean)，取 a=3 |
| 每人都认为六件严格胜过一件、七件严格胜过两件、八件严格胜过三件，包可交叠 | [ten_margin](../LeanSmallProblems/FairTwin.lean) |
| 对每人，把能严格胜过某个至少多四件的包的非空包标出来。没有两个标出的包互不相交且合计至多七件 | [ten_inversions](../LeanSmallProblems/FairBand.lean) |
| 对所有至多三件的包，各人的严格比较有一个共同的排序扩张。四件及以上的比较任意 | [ten_small_order](../LeanSmallProblems/FairPairOrder.lean) |

表中用固定件数表述前两行，能选出所需大小的包时由真包含的单调性得到向较大包和较小包的延伸。物品不足六件时 k=5 的结论由已有范围直接覆盖。各行无需同时满足。

## 把失败包、替代包和 Hall 缺口放在一起

[FairReturn](../LeanSmallProblems/FairReturn.lean) · [FairTwin](../LeanSmallProblems/FairTwin.lean) · [FairTwinHall](../LeanSmallProblems/FairTwinHall.lean)

取 t 满足 m+1≤n+k+t。假设无解。**twin_hall** 给出同一组下界 f。任意指定要避开的人 j，仍能选到一个 i≠j，并得到下面全部见证。因此至少两位不同的主人有此性质，各自的分配可以不同。

* 完整 PO 分配 Y 使人人达到各自下界，i 严格超过下界。B=Y(i) 统一删除失败，|B|>k。其每个真子包对 i 价值至多 fᵢ。
* 存在不交非空包 X、Z，合计至多 t+1 件，且 fᵢ≤uᵢ(Z)<uᵢ(X)。它们来自另一份分配里的同一次索要，无须与 B 不交，也不主张可以同时授予两位不同的人。
* 对每个满足 |A|=|B|−k 的 A⊆B，都有某个 q≠i 严格偏好 A 胜过自己的 C=Y(q)。对每个这样的 q、A，记 D=B∖A。均有 uᵢ(D∪C)≤fᵢ。即使 i 留下所有 k 件再拿走对方的整份包，也至多追平下界。
* 对任一这样的 q，设目标为 i 严格超过 fᵢ，q 严格超过 u_q(C)，其余人各自不低于 Y 中的效用。任意部分分配配上任意一份互不相交的闲置补包菜单，都存在 Hall 缺口。对这一目标，任何对所有部分分配和菜单都出现缺口的人群，必须同时含 i 和 q。随菜单改变的具体缺口子集无需包含这两人。

对最后一条，若遗漏 q，原分配即让人群全体达标。若遗漏 i，让 q 拿 A，i 暂时拿空集，其余人不动即可。反过来，全体达标的重组将违反下述极大性。使用 [commonGap_iff](../LeanSmallProblems/FairAllMenus.lean) 得到对任意部分分配的结论。目标随 q 改变，Y、i、X、Z 和 f 在所有索要中固定。

### 为什么没有闲置物品也能提高下界

以包 Fᵢ 表示效用 fᵢ，F 本身不要求可行。Paid 要求每人的下界至少与某个超过 k 件的包的全部真子集一样高。k>0 时达标者必非空。用上一轮 owner_floors 的各人见证可知，所有人取各自满足 Paid 的最低值能同时达到。

可以事先用任意规则给每个失败包选出一组索要，唯一要求是每个达标的完整 PO 失败实例上都至少选一个。主人可以直接拿 B 的真子集，也可以拿选中索要的 D∪C，或使用任意可行重组给他的包，只要选中的索要者严格改善、主人以外的其余人不比 Y 差。要求对下界之上的每份完整 PO 分配、每个失败包，都有至少一种这样的办法让主人保住下界。初始最低值满足要求，因为可直接选价值最高的真子集。

取满足这一要求、Paid 且可同时达到的逐坐标极大下界。称能在全体达标时严格超过自身下界的人为可提升者。每个失败包都有一个被选中的可提升索要者。直接缩包时可把省下的一件给任一被选者。整包交换时 q 拿 A 已经严格改善。任意重组时由定义也有被选者严格改善。因此可提升者非空。

对每个可提升者 i，只把 fᵢ 提高到下一个效用层仍可行，却必定破坏上述要求。失败见证的主人只能是 i，其他人所需的下界没有变。这给出一份 Y，其中 i 严格超过旧下界，所有允许的返回方式都至多给 i 旧下界。此为 return_rows。用所有索要时，从每个可提升者的见证向一位可提升索要者连边，没有自环。取一条边，若终点恰是要避开的 j，再走一步。入边的 A、C 就是终点的 X、Z。它们合计至多 m−k−(n−2) 件，因为另有 k 件留给原主人，其余 n−2 人各至少一件。

## 任意排序与不同人的件数门槛

**uniform_twins** 允许对每个人的有序包对随意打分 wᵢ(X,Z)，不要求和效用保序。无解则存在同一个 Y 和失败主人 i，使每个索要 q、A 都能找到满足以下条件的 X、Z。

1. 两包非空、不交，合计至多 t+1 件，且 wᵢ(X,Z)≤w_q(A,C)。
2. uᵢ(X)>uᵢ(Z)，Z 对 i 不差于 B 的任意真子集，也不差于 D∪C。

这次 X、Z 可以随索要改变。若每份分配的每个失败包都有不满足结论的索要，只选择这类索要。在可提升者的所有达标包对中取分数最小者，条件为较弱包达到下界、较强包严格更好、两包非空不交且总件数合格。由入边知候选非空。对最小者的主人用 return_rows，再找一个选中的可提升索要者，其 A、C 也在候选中，得到矛盾。agent_twin_test 把这个结论化为局部检验。

**variable_margin** 取 t=2a。给每人自然数 bᵢ，任意两位不同的人满足 bᵢ+b_q≤2k+1。对每个人，只要 |X|≤a 且 |Y|≥|X|+bᵢ 时有 uᵢ(X)<uᵢ(Y)，就保证有解。证明取分数 2 min(|X|,|Z|)+bᵢ。令短者大小为 p，则 p≤a 且 p+bᵢ≤|C|+k。短者严格输给 D∪C，与第二条冲突。全部 bᵢ=k 得 size_margin，取 a=m 可不限制 m。exempt_owner 则对豁免者打 1 分，对其他人打 0 分。因为 q≠i，选到的主人绝不可能是豁免者。D∪C 至少有 k+1 件即可完成比较。

### 允许个人例外和排序颠倒

[FairBand](../LeanSmallProblems/FairBand.lean) 的 **variable_inversions** 也允许 bᵢ+b_q≤2k+1。若某个 Y 满足 |Y|+1≥|X|+bᵢ 且 uᵢ(Y)<uᵢ(X)，就标记 X。只要每人都没有两份不交、非空、合计至多 t+1 件的标记包，就保证有解。

令 R(X,Z)=max(|X|−1,|Z|)，取分数 2R(X,Z)+bᵢ。于是 R(X,Z)+bᵢ≤R(A,C)+k。比较 B 删一件和 D∪C，较大者 Y 至少有 R(A,C)+k 件。两者都不优于 Z。因 X 严格胜过 Z，Y 足以标记 X。从 Y 再删一件，价值严格低于 Z，足以标记 Z。矛盾。

全部 bᵢ=k 且 t=m+1 得到 **personal_band** 的适用情形。每人可指定一个两两相交的例外族 Eᵢ。对族外的 X，任何比 X 至少多 k−1 件的 Y 都不得严格输给 X。只要保持这个条件和真包含严格递增，各人的排序可以不同。比如 k=5 时，每人可选不同的特殊三件，包含其中至少两件的包可获得任意正加分。基础效用可取件数加上因人因包而异的 [0,3] 内扰动，限定最终效用严格递增。非例外包与多四件的包一定满足条件，例外族两两相交，故任意 n、m 有解。此处的加分可以依赖整份包。

## 任意人数和件数的统一 EF1

[FairDisagreement](../LeanSmallProblems/FairDisagreement.lean) · [FairPrivate](../LeanSmallProblems/FairPrivate.lean) · [FairConsensus](../LeanSmallProblems/FairConsensus.lean)

**uniform_gaps** 允许把每个人的效用分别映到共同线性序 v，保留全部弱比较，包括同价。若无解，就有一个达标的完整 PO 分配 Y 和一个失败主人 i，使其每个索要 q、A 都满足

$$v_i(P)\le v_q(C)<v_q(A)\quad(P\subsetneq B),\qquad v_i(C\cup D)\le v_q(C).$$

证明也只选择违反结论的索要，这次在可提升者中最小化 vᵢ(Fᵢ)。被选中的可提升索要者 q 满足 vᵢ(Fᵢ)≤v_q(F_q)≤v_q(C)，极大下界的返回性质给出矛盾。因 D 非空，两个不交非空包 A、C 都满足 vᵢ<v_q。

* **intersecting_scores** 取 k=1。对每个有序对 i≠q，若满足 vᵢ<v_q 的非空包两两相交，就保证 sEF1 和 PO。bonus_one 允许每人从共同评分出发，只在自己的两两相交族上加分。discount_one 允许全体都改为减分。各人例外族不必相同，族内也不必有一件公共物品。
* **personal_cover** 对任意 k 生效。每人选 Hᵢ，大小至多 k。每个有序对再选可空的单件集 Pᵢq。要求每个 vᵢ<v_q 的包接触 Hᵢ∪Pᵢq。若 Hᵢ 中的物品在 i 手上，就标记它本身。若在 q 手上，就标记 Pᵢq 中的物品（若有）。标记至多 k 件。删去全部包内标记，再补删至 k 件。此时 A 若仍被索要，就得含 Pᵢq 的那件。与它不交的 C 也有同方向差异，故 C 含 Hᵢ 的物品，那件 Pᵢq 物品已被标记，矛盾。cover_disagreements 允许按整份分配选择这样的覆盖。
* **signed_private** 从共同基准 w 出发，允许每人只在接触个人至多 k 件指定物品时减分，只在接触个人另一指定物品时加分。两种条件同时成立时方向自由。只需令 Pᵢq 为 q 的加分物品。k=1 时每人可以有一件加分物品和一件减分物品。
* **Consensus.align** 只需全体在某个包族 H 内有相同弱序。对效用 x，先数 H 中严格低于 x 的包数，再将这个计数乘以 (N+1)，其中 N 是全部包的数量。若 x 在 H 中出现，末位取 N，否则取全体包中严格低于 x 的数量。这保留个人弱序，并使同一 H 内的包在不同人处有相同分数。若两个效用层的前一项相同，较低层不会在 H 中出现，所以末位仍能严格分开两层。
* **Consensus.obstruction** 给出 H 外的 C，及与之不交的 B，后者任删 k 件都落在 H 外。并有 |B|+|C|+n≤m+2。short_consensus 取 H 为至多 a 件的包，得到 m+1≤n+k+2a 的保证，包括 k=1。
* **exceptional_goods** 取正整数 r，指定公共物品集 K，|K|≤k+2r−1。只需大家对含 K 中少于 r 件的所有包有相同弱序。否则 C 至少拿走 r 件，B 中至多剩 k+r−1 件特殊物品，优先删除特殊物品即可矛盾。k=1 时，r=1 允许两个公共特殊物品，r=2 允许四个。后一情形中各人对含至少两件特殊物品的包可以自由调整，只要保持严格递增。

## 保留空位的重分配和短包比较

[FairReflow](../LeanSmallProblems/FairReflow.lean) · [FairChainCut](../LeanSmallProblems/FairChainCut.lean) · [FairBetween](../LeanSmallProblems/FairBetween.lean)

另一种选择下界的方法允许每个主人自定要保留的闲置数 1≤rᵢ≤k+1。**reflow_rows** 允许重组所有人的包，主人之外每人保住该分配中的效用。任一失败包都能通过这种重组在留出 rᵢ 件时保住主人下界。从空包下界开始，在可行范围内极大化。因为一定有闲置物品，每个人都可提升，因而每个人 i 对应一份失败分配 Yⁱ，保留 rᵢ 件时能给 i 的最佳效用恰为 fᵢ。多留一件时严格低于 fᵢ。这里和前面的 return_rows 分别选择极大对象，不能认定见证相同。

**OwnerRow.chain_cut** 从 i 按下界接手别人的整包开始，随后按实际效用继续换手。每位可达者都严格拒绝 B 内任何件数加 rᵢ 仍小于 |B| 的包。否则填好最后的空位会多留一件。rᵢ<k 时每个残余包的索要者都在可达集之外。**Schedule.challenge** 取 rᵢ=1、k≥2。任何索要 q、A 都有 uᵢ(C)<fᵢ，因为把 A 交给 q 并给 i 留 C 可空出 k 件。若另一份分配给 i 的包 E 落在 B∪C 中，且 |E∩B|≤k−2，则 E 必交 A，否则同样可多空出一件。

[FairResidualRank](../LeanSmallProblems/FairResidualRank.lean) · [FairDouble](../LeanSmallProblems/FairDouble.lean) · [FairPairOrder](../LeanSmallProblems/FairPairOrder.lean) · [FairSparseOrder](../LeanSmallProblems/FairSparseOrder.lean)

取真子群 S，对每位成员用[上一轮的 Quota](fair-owner.md) 给出 pᵢ≥t。假设 m+1≤n+k+Σᵢ∈S pᵢ+t。对 S 外的失败主人，残余包至多 t 件，索要者 q 在 S 外，且 |A|+|C|≤t+1。因为 S 内各人每份分配都要拿至少 pᵢ+1 件。此时 A 和 C 在 i 处都严格低于下界，在 q 处都达到下界。ranked_residuals 可以直接按残余包排序下降。pair_bound 允许按包对下降。若 t≤2a，每对至少一个包至多 a 件，只看这个包即可，因此 short_order 只要求 S 外各人在至多 a 件包上的严格比较可由同一个序扩张。与 Consensus 不同，这种做法允许某人同价而另一人严格区分，要求 k≥2。

one_quota 取 k≥3、m≤n+2k，只需一人通过 p=k−1 的 Quota，其余人有共同单件排序扩张。sparse_inversions 取 t=1，甚至允许群外每个人对每件 x 有至多 k 件 y 在公共排序中不低于 x 而在他自己看来严格较差。n+10 时可选两位分别通过 p=3 和 p=2 的人，其余人只查这种单件比较。

## 验证和后续

新增 14 个模块，全仓 lake build 通过，保留原 Erdos677 警告。逐项 #print axioms 检查 71 项公开定理和引理，只依赖 propext、Classical.choice、Quot.sound。Lean MCP 用于诊断及核查，twin_hall 返回标准信任级别。专题无 sorry、无 native_decide，未枚举。陈述与证明自写，GPT-6（OpenAI Codex）。未存档，待独立 AI 复核、人工核对及进一步查重，不主张首创或最优。

下一步可在 twin_hall 固定的 Y 中研究两个替代包分别被哪些人占用。若能让主人拿严格超过下界的 X，同时使一个索要者改善并使其余人不变差，就排除了该见证。困难在于 X 可能切开多人的包，两份替代包也可能都碰到索要者想拿的部分。当前结论不能把来自不同主人的替代包视为同时可用。
