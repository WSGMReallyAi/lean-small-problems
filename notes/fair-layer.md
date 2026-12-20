# 只比较一层包的替换方向，以及冲突补偿的充分条件

[Teh 的多人问题](https://arxiv.org/abs/2607.23367v1) · [Hosseini 等的 sEF1](https://arxiv.org/abs/1907.02583) · [定义](../LeanSmallProblems/FairMany.lean) · [上一步的重分配](fair-twins.md) · [无条件范围](fair-descent.md) · [文献对照](fair-literature.md)

后续见[逐包预算和联合范围](fair-budget.md)，对整个人群同时计数并给出不加估值条件的区间判据。

有限 n≥1 人、m 件不可分物品。各人的效用取值于线性序，随真包含严格递增，不可比的包可以同价，无加性要求。目标为完整分配、统一 EFk 与全局帕累托最优（PO）同时成立。对每个目标包，所有观察者共用同一组至多 k 件的删除集。只在比较时删除。PO 的比较对象包括不完整分配。k=1 即 sEF1 与 PO。

**任意人数的无条件 n+10 仍未解决。** 下面的单层替换、整包排序、局部补偿是三条可以分别使用的充分条件。结论没有断言阈值最佳。

## 只需在恰好 k 件的包里同意替换方向

[FairOneLayer](../LeanSmallProblems/FairOneLayer.lean) 中的 **twice_one_layer** 设 k≥1，m≤n+2k。假设有一个公共物品评分 w，使得对每人 i、任意 k−1 件的背景包 P 和任意不在 P 中的 x、y，

$$w(x)\le w(y)\quad\Longrightarrow\quad u_i(P\cup\{x\})\le u_i(P\cup\{y\}).$$

则目标成立。评分允许并列，评分相等的两件在这些替换中必须等价。k=1 已有无条件保证。**ten_one_layer** 取 k=5，所以只须测试四件背景包。即使 m=n+10 也不要求六件包的比较。

* **one_layer** 取 2≤d≤k，m≤n+k+d 时，测试 d 件层即可。**mixed_layers** 进一步允许每人各选一层 pᵢ，d≤pᵢ≤k，仍使用同一个 w。
* 这允许单件偏好彼此冲突，也允许两个五件包的比较相反。例如用件数作效用的第一排序依据，五件层的第二依据分别取物品排名之和、排名平方之和，其他层各自任意排序。固定三件共同物品，另两件的排名分别为 {1,7} 和 {4,5} 时，二人对这两个五件包的排序相反，但都接受排名升高的单件替换。这个例子仅用于区分假设。
* [FairPackageOrder](../LeanSmallProblems/FairPackageOrder.lean) 的 **package_order** 允许另一种偏好。只要 d 件层所有人的严格比较有共同排序扩张即可。同一对物品的替换方向可以随背景而变。**package_test** 只要求当 X 严格胜过某个 k+1 件包 B 的所有真子包时，公共包评分把 X 排在 B 的每个 d 件子包之前，这里 |X|=d。**same_size**、**ten_packages** 分别取 d=k 和 d=k=5。

## 为什么在等号处也够用

以无解为反设。[FairBetween](../LeanSmallProblems/FairBetween.lean) 的 schedule_exists 给出同时适用于所有人的效用下界 f，以及每人 i 对应的一份完整 PO 分配 Yⁱ。每份分配中人人达到相应下界。记 Bᵢ=Yⁱ(i)，它统一删除失败、件数大于 k，且每个真子包对 i 价值至多 fᵢ。每人都拿到非空包。下称有某人 q 满足 u_q(A)>f_q 的包 A 为有需求的包。所有人的下界都达到时，失败包任删 k 件，剩下的包必有需求。

### 任意 k+d+1 件中都有一个有需求的 d 件包

[FairSafeCore](../LeanSmallProblems/FairSafeCore.lean) 的 **Schedule.no_core** 与 **Schedule.hot_owner** 不假设任何公共排序。设 2≤d≤k，m≤n+k+d。若某个 k+d+1 件的 P 没有这样的子包，单调性给出 P 内任何至多 d 件的包都不超过各人下界。特别地，任何一份 Yʲ 中的单件持有人都只能在 P 外取物品，否则给他在 P 内再加一件便矛盾。

给 P 内物品权重 1，外面权重 2，则每人收到的权重至少是 2。扣掉其他 n−1 人，得到

$$|B_j|+|B_j\setminus P|\le 2m-|P|-2(n-1)\le k+d+1.$$

写 |Bⱼ|=k+s。如果 s≤d，则 P 外至多 d+1−s≤k 件，可以删到只留下 P 中 s 件，矛盾。所以 s=d+1 且 Bⱼ=P，对每个人 j 都一样。此时 P 的每个真子包都不超过任何人的下界，又与失败矛盾。

因此每个 Bᵢ 都含有一个有需求的 d 件包。较小的 Bᵢ 直接删到 d 件，较大的用上述引理。整包排序定理由此立刻得到。取所有有需求的 d 件包中评分最低的 X，设 q 想要它。B_q 内也有这样的包 C，把 C 在 B_q 内扩充到 k+1 件。这个扩充包的每个真子包对 q 都严格不如 X，强制 C 的评分更低。

### 不用公共排名也成立的反例结构

[FairOutside](../LeanSmallProblems/FairOutside.lean) 的 **maximal_quiet** 和 **Schedule.outside** 把前面的计数接到重分配上。称 P 满足 Quiet，若其中至多 d 件的每个子包都不超过各人下界，而且 P 内每个单件都严格低于各人下界。第二项在 P 只有一件时也需要。

若无解，可在同一组下界和同一批 Yⁱ 上取一个按包含极大的 Quiet 集 P。则 |P|≤k+d，且每个 Bᵢ 都有物品在 P 外。对**每一件** x∉P，下面至少一种情况发生。

1. 有人 q 的 B_q 在 P 外至少有 k+1 件。并且，要么存在含 x 的至多 d 件包 A⊆P∪{x}，使 u_q(A)>f_q，要么 x∉B_q 且 u_q({x})≥f_q。
2. 有两个不同的人 l、j，单件 x 对两人都达到各自下界。他们各自的失败包都有 k+d+1 件，均含整个 P，均不含 x，均有 P 外物品。

证明只需 P 满足 Quiet 而加入 x 后失效。若 |Bᵢ|=k+s 且 s≤d，则其中在 P 外至少有 k+1 件，否则可删到只剩 P 中的 s 件。更大的 Bᵢ 只能有 k+d+1 件，迫使其他人都拿单件，所以 P⊆Bᵢ。若加入 x 后有 A 超过 q 的下界而 q 属于这种更大的情形，则 x 必在 B_q 外，因而被另一人单独持有。若失效的是单件的严格不等式，则直接有人拿 x 即可达到下界。对每位拿 x 就能达标的人 l，x 必在 B_l 外，否则将它扩充为真子包就严格越过下界。若第一种情况始终不发生，B_l 只能有 k+d+1 件，x 又单独落到另一人手中，得到第二种情况。

**Schedule.shared_stock** 给出第二种情况与补偿的连接。取 S=B_l∩B_j，两包都避开 x，于是

$$|S|\ge\max\{|P|,\,2(k+d)+3-m\}.$$

从 S 取少于 k+d 件给任一人都严格不如单件 x，因为可以在其失败包内再加一件而仍是真子包。故只要 c<k+d 且 c+b 不超过上述下界，就得到同一个 S 上的 Blocked 见证。k=d=5 时下界为 max(|P|,23−m)，两人都拒绝至多九件的补偿。下界可能很小，不能由此推断 S 一定有九件。

### 物品排名与两位不同的单件持有人

**cut_with_exceptions** 用到的两个条件比逐项替换更灵活。

1. 对每人 i，若 |A|≤d、|C|=k+1，且 A 中每件的评分都不高于 C 中每件，则 C 有一个真子包 D 使 uᵢ(D)≥uᵢ(A)。
2. 对每件 x，至多一位 i 有如下见证 B。它有 k+d+1 件，不含 x，含一件排名不低于 x 的物品，且对 i 来说所有真子包都不比单件 x 更好。不同物品可以有不同的例外者。只在 m=n+k+d 的分支用到这个条件。

这次在所有满足 Quiet 且排名不高于集合外任何物品的 P 中按包含取极大者。取外部排名最低的 x。加入 x 后排名条件仍成立，故 Quiet 必定失效，可以调用 Schedule.outside。

* 在第一种情况中，取 B_q 内 P 外的 k+1 件作为 C。若有 A 严格超出下界，条件 1 直接矛盾。若仅有单件 x 达到下界，取 C 中最低的 y。此时 x∉C，条件 1 用于 {x,y} 和 C，就会给出 B_q 的真子包严格胜过单件 x，仍然矛盾。
* 第二种情况中的两人各有一个失败包，包中有 P 外物品，排名不低于 x。这违反条件 2 的人数限制。

[FairRankCut](../LeanSmallProblems/FairRankCut.lean) 处理并列及多次单件替换。[FairFixedLayer](../LeanSmallProblems/FairFixedLayer.lean) 的 **OnLayer.separated** 将 A 补到指定层，从高排名包中选同样件数，保留补齐后共有的物品，逐件替换即可证明条件 1。条件 2 甚至无需例外者。若 y 在 B 中且评分不低于 x，取含 y 的 pᵢ 件子包，把 y 换成 x。换后仍严格胜过单件 x，故换前也严格胜过它。

另一路 [FairReturn](../LeanSmallProblems/FairReturn.lean) 的 **filtered_rows** 可使用任意索要筛选条件，包括不选任何索要。[FairExtraFloor](../LeanSmallProblems/FairExtraFloor.lean) 只选 k+1 件包中最低排名的单件，用换包给每位主人找一个价值不高于下界的 k+1 件包。[FairResponsive](../LeanSmallProblems/FairResponsive.lean) 的 **layer_bound** 配合条件 1（d=k），在 m=n+2k 时另要求全局最低的 k+1 件包在这一层最差。它无需条件 2。该路线的 fixed_layer、ten_layer 是保留额外底层比较的中间结果。

## 任意规模的补偿判据

[FairConflict](../LeanSmallProblems/FairConflict.lean) 允许临时把同一物品 x 给两个人。设二人的包为 P、Q，二者都含 x，另有与两包都不交、至少 c+b 件的公共备选集 S。若有一方愿意放弃 x，换取 S 中至多 c 件而不变差，则可以解除这一次冲突。**Substitutes u H c b** 要求在 x∉H 时，任意两个不同的人、任意上述两包和 S 都有一方愿意。可以只测试恰好 c+b 件的 S、恰好 c 件的补偿，见 substitutes_of_fixed。**Blocked u i x c b** 表示存在涉及 i 的见证，使双方连同一备选集中的所有允许补偿都拒绝。

**SharedAt.resolve** 假设每次重复持有都涉及同一指定者 i，冲突物品包含于 T，闲置至少 c|T|+b 件。允许任意重组，要求每人至少达到临时分配的效用。把仍可能冲突的集合按包含极小化，并按其大小保留预算。若无法消除全部冲突并留出 b 件，就得到 T 中一件涉及 i 的 Blocked 物品。重组后的另一方和包都可以变化。

[FairCompensate](../LeanSmallProblems/FairCompensate.lean) 的 **least_conflicts** 在同一组下界上选择件数最少的 Bᵢ。写 |Bᵢ|=k+s。若 q 想要删后留下的 s 件包 A，严格胜过自己在 Yⁱ 中的包 C，就在 Yᑫ 中分别试给 q 安装 A 或 C。A 严格超过下界，留出一件就矛盾。C 可能刚好达到下界，需要留两件。所有 B_q 都有至少 k+s 件，因此得到对所有索要同时有效的限制。

| 条件 | 保证 | Lean 定理 |
|---|---|---|
| 至多 k 件公共例外，其余冲突在 k+1 件备选中有一方愿意换一件 | 任意 n、m，k≥1 | single_compensation |
| 每人涉及的 Blocked 物品至多一件，取 c=1、b=min(k−1,2)，不同人可以不同 | 任意 n、m，k≥1 | [one_conflict](../LeanSmallProblems/FairDemandCut.lean) |
| b≥1，任何冲突在 b+2 件备选中有一方愿换两件 | m+2b<n+3k | [pair_compensation](../LeanSmallProblems/FairRates.lean) |
| 四件备选中有一方愿换两件 | k=5，m≤n+10 | ten_compensation |

[FairDemandCut](../LeanSmallProblems/FairDemandCut.lean) 的 **necessary_boundary** 还在 Yⁱ 直接试给 q 复制 A 并释放 C。如果 |C|≥s+k−1，原分配的 PO 迫使 A 中有一件在 i 处出现 Blocked，参数为 (1,k−1)。否则回到 Yᑫ，A 内与 C 内各有一件在 q 处出现 Blocked，参数分别为 (1,k) 和 (1,2)。上述两类物品在 Bᵢ 中合计至少 k+1 件，否则删掉它们即可避开全部冲突。前后两个 Blocked 的见证不必相同。

[FairRates](../LeanSmallProblems/FairRates.lean) 的 **rate_obstruction** 给出一般 c≥1 的预算限制。设 t=|C|，没有公共例外且补偿条件成立。若无解，则存在正整数 s、t 同时满足

$$s+t+k+n\le m+2,\qquad k+s<cs+\max(b,1),\qquad k+s<ct+\max(b,2).$$

取 c=2 即得表中第三行。比如 b=1 时保证 m≤n+3k−3，k=5 时达到 n+12，但要求从三件备选中就能完成补偿。

## 验证与下一步

本轮新增 12 个模块并推广 FairReturn。全仓 lake build 通过，原有 Erdos677 警告保留。对上述 13 个模块的 58 项公开定理和引理运行 #print axioms，依赖仅有 propext、Classical.choice、Quot.sound。使用 Lean MCP 诊断并核查 package_test、ten_one_layer、cut_with_exceptions、maximal_quiet。专题无 sorry 或 native_decide，未枚举。形式化陈述与证明自写，模型 GPT-6（OpenAI Codex）。未存档，待独立 AI 复核、人工核对和进一步查重，不主张首创或最优。

下一步可对 maximal_quiet 的第一种情况使用 least_conflicts 的安装方法。需要处理的问题是最大 Quiet 集给出的 A 只保证超过下界，不保证严格胜过另一份分配中 q 的实际包。第二种情况已有共同备选集，但尚需保证它足够大或能够跨物品共用。尚未推出无条件结论。
