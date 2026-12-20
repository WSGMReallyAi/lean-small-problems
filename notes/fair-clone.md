# 两类偏好的递推反例与人均上界 2k

[问题定义与文献](fair-source.md) · [两人精确阈值](efk-threshold.md) · [人均极限](fair-join.md) · [上一轮的取等判据](fair-reserve.md) · [Lean 公理检查](../scripts/fair/CheckClone.lean)

## 本轮改进，一次扩展任意人数

[deck_iff](../LeanSmallProblems/FairCloneInterval.lean) · [direct_build、direct_upper、one_upper](../LeanSmallProblems/FairCloneDirect.lean) · [direct_two_types](../LeanSmallProblems/FairCloneTypes.lean) · [删除预算压缩](fair-deletion.md)

设 $n\ge2,\ k\ge1$。首次失败件数满足

$$
 B_k(n)\le D_k(n)=2kn+4+
 \begin{cases}
 0 & n=2,\\
 1 & n\ge3\text{ 且 }(k=1\text{ 或 } n=3),\\
 0 & n\ge4,\ k\ge2.
 \end{cases}
$$

任意 $m\ge D_k(n)$ 都可以先选好两种严格递增、归一化、自然数值、边际递减效用，随后任选一人作特殊参与者，其余共用另一种效用，排除普通 EFk 与 PO 同时成立。特别地，$k=1$ 时附加项至多一件，与人数无关。14 人的上界由 34 降至 33，100 人由 207 降至 205。两人沿用精确值 $4k+4$。这些是反例上界，未对三人以上给出精确值。

**压缩复用向量。** 旧物品 $g$ 件，新增 $s\ge1$ 人、$h$ 件物品。第 $i$ 块用 $r_i$ 件旧物品，另用 $t_i$ 件新物品，指定一块 $a$ 为全新大块。每块至少含 $k+1$ 件新物品，至多含 $2k+1$ 件物品，只有 $a$ 必须达到该上限。仍要求块两两不交、覆盖全部新物品且 $h\ge 2ks$。存在这样的布局且能实现指定向量，当且仅当

$$
 r_a=0,\quad \max_i r_i\le k,\quad R=\sum_i r_i\le g,\qquad
 \max(2ks,s(k+1)+k)\le h\le s(2k+1)-R .
$$

证明对 $t_i$ 给出独立整数区间 $[k+1+k\mathbf1_{i=a},\,2k+1-r_i]$。从所有下端点开始逐次加一，直到总数达到 $h$。按各自件数切分新旧物品即可。判断可行性只用首项、最大值和总和，构造时仍能保留每个指定坐标。若不指定复用量，取全零向量即覆盖整个允许区间。

**为什么能缩短。** 多数仍要求至少 $k+1$ 件。一块不能产生两个多数，完整档只由拥有一个大小恰为 $2k+1$ 的整块触发。原帕累托改善最多需把一名多数持有人提到完整档，其他人只需保住多数。因而一块全新大块已足够。短块即使全部到手也不触发完整档。下文等长构造仍是特例。

从两人出发，取 $s=n-2>0$，$r_i=0$，直接取 $h$ 的下端点。$k=1$ 时为 $2s+1$，一块三件，其余每块两件。$k\ge2$ 且 $s\ge2$ 时为 $2ks$，$s=1$ 时为 $2k+1$。这解释了上式全部分支。$k=1$ 多出的一件是这套布局条件的必要代价，能否从市场反例中去掉仍待证明。

Lean 提交 49c7559。全仓构建通过。[本轮清单](../scripts/fair/CheckDemand.lean) 70 项与原清单 59 项只用标准公理或无公理。

## 原等长块构造与人均极限

固定正整数 $k$，人数 $n\ge2$，物品数 $m$，均有限。分配完整，检验帕累托最优（PO）时允许不分完物品的竞争方案。效用在真包含下严格递增。普通 EFk 对每名观察者和每个包分别允许删至多 $k$ 件。统一 EFk 要求同一包对全体观察者使用同一删除集。

$B_k(n)$ 是统一 EFk 与 PO 首次无法普遍保证的物品数。最大保证件数为 $B_k(n)-1$。定义

$$
 T(n)=\min\{t\in\mathbb N:2n+5\le9\cdot 3^t\},\qquad
 U_k(n)=2kn+4+
 \begin{cases}
 T(n)&k=1,\\
 1&k\ge2,\ n=3,\\
 0&k\ge2,\ n\ne3.
 \end{cases}
$$

[clone_upper、clone_flat、Ordinary.clone_counterexample](../LeanSmallProblems/FairCloneUpper.lean) 给出
$$
 B_k(n)\le \min\left\{U_k(n),\
 \lfloor n/2\rfloor(4k+3)+1+(n\bmod2)(3k+1)\right\}.
$$
每个 $m\ge U_k(n)$ 都有归一化、自然数值、严格递增、边际收益递减的反例，连普通 EFk 与 PO 都无法兼得。另一项沿用此前的反例，小人数有时更紧。没有要求可加性。

**两种效用足够。** [two_types](../LeanSmallProblems/FairCloneTypes.lean) 进一步证明，固定 $n\ge2$、$k\ge1$ 和 $m\ge U_k(n)$ 后，在指定物品集上先选好两种归一化、严格递增、自然数值、边际收益递减的效用，再任意指定一名参与者使用第一种，其余 $n-1$ 人全部使用第二种，仍然没有普通 EFk 与 PO 兼得的分配。多余物品只用于打破原分配同价的平局。最后对两种偏好各自做一次等序表示，不依赖谁是特殊参与者。

| $k$ | $n$ | 此前上界 | $U_k(n)$ | 取小 |
|---|---|---|---|---|
| 1 | 4 | 15 | 13 | 13 |
| 1 | 10 | 36 | 25 | 25 |
| 1 | 14 | 50 | 34 | 34 |
| 1 | 100 | 351 | 207 | 207 |
| 2 | 4 | 23 | 20 | 20 |
| 2 | 10 | 56 | 44 | 44 |

**上一轮的取等问题已解决。** 对任意正预算，十人时首次失败至多 $20k+5$。取 $g=5$，上一轮取等所需的 $g(4k+3)-1=20k+14$ 件已不能普遍保证，见 [ten_witness](../LeanSmallProblems/FairCloneUpper.lean)。更强地，[density_clone、density_reserve_strict](../LeanSmallProblems/FairCloneDensity.lean) 给出

$$
 \rho_k=\lim_{n\to\infty} B_k(n)/n
 =\inf_{n\ge2} B_k(n)/n
 \ \le\ 2k\ <\ 2k+3/2.
$$

证明只需看 $n=t^2+2$，此时 $2n+5\le9\cdot3^t$，所以初始的四件和最多 $t$ 件额外开销除以 $n$ 趋于零。Lean 中直接用阿基米德性质反证。没有对无限市场作结论。

新的取等判据 [density_clone_iff](../LeanSmallProblems/FairCloneDensity.lean) 为
$$
 \rho_k=2k\quad\Longleftrightarrow\quad
 \text{对每个 } n\ge2,\ 2kn-1\text{ 件时统一 EFk 与 PO 总能兼得。}
$$
若 $k\ge2$，取等会使所有 $n\ge4$ 的首次失败都落在 $[2kn,2kn+4]$。若严格小于，则存在固定 $\delta>0$ 使所有充分大的 $n$ 满足 $B_k(n)<(2k-\delta)n$。两种可能仍待区分。

## 递推中需要保留什么

[Seed、Deck](../LeanSmallProblems/FairCloneRank.lean) · [字典序编码](../LeanSmallProblems/FairCloneScore.lean) · [起点](../LeanSmallProblems/FairCloneSeed.lean)

设原来有 $a\ge2$ 人，原物品集合为 $G$。有一名特殊参与者 $b$，其余 $a-1$ 人有同一偏好。为了递推，保留以下性质。

- $|G|\ge2ka+4$。对任意这两类人的命名，普通 EFk 与 PO 无解。
- 两种效用均严格递增，同价包件数相同。可用自然数编码且有共同的严格上界。
- 对普通类型，至多 $k$ 件的包严格不如任何超过 $ak$ 件的包。这个条件允许对物品种类有很强的偏好。

起点为两人 $4k+4$ 件，采用[上轮基本等级](fair-reserve.md)和总件数打破平局。至多 $k$ 件时等级为零。互相比较排除最高档，随后两人可同时严格改善。递推中的自然数编码只需保序。最后用等序表示取得归一化及边际收益递减。

## 可以同时指定哪些物品块

新增 $s\ge1$ 名普通类型参与者和新物品集合 $H$。指定 $s$ 个两两不交的块，每块 $2k+1$ 件。每块须有至少 $k+1$ 件新物品，至少有一块全部由新物品组成，所有新物品都要入块，且 $|H|\ge 2ks$。旧物品可以同时参与原偏好的评价和新块的评价，每件实物仍只归一人。

设第 $j$ 块复用 $r_j$ 件旧物品，指定一个全新块 $j_0$。布局要求等价于
$$
 r_{j_0}=0,\qquad 0\le r_j\le k,\qquad
 \sum_j r_j\le\min(|G|,s),\qquad
 |H|=2ks+s-\sum_jr_j.
$$
必要性由计数直接得到。[make_deck](../LeanSmallProblems/FairCloneDeck.lean) 形式化了充分性，对两类物品分别按目标数目分配再逐块取并。[Built.add](../LeanSmallProblems/FairCloneBuild.lean) 同时给出任意合法向量的反例递推。

新偏好仍只有两类。普通类型优先比较是否拥有完整块，其次看是否在某块中拿到多数，即至少 $k+1$ 件。两档都没有达到时，才看原物品上的原效用。特殊参与者直接看原效用。每档最后按总件数打破平局。多数和完整块的两档中不再另看原物品。

## 为什么反例能够传递

**第一步，排除完整块。** 令 $W$ 为拿到至少一块多数的普通类型参与者。每块至多给一人多数，所以 $|W|\le s$。普通类型有 $a+s-1>s$ 人。找一位不在 $W$ 的普通类型参与者，任何人若持有一整块，删 $k$ 件后仍保留多数，此人必然嫉妒。[wins_le](../LeanSmallProblems/FairClonePack.lean) · [no_full](../LeanSmallProblems/FairCloneTrial.lean)

**第二步，控制件数。** 令 $W$ 中每人在不同块中领取至少 $k+1$ 件新物品，其他人可保留其原物品，剩余物品任意补足请求件数。若一名多数持有人原包至少有 $2k+1$ 件，可将全新块给此人，其他人保住原效用和总件数，产生严格改善。因此多数持有人至多持有 $2k$ 件。若 $|W|<s$，还可将一位持有至少 $k+1$ 件的普通非多数者加入，故此时所有普通非多数者至多持有 $k$ 件。[pack](../LeanSmallProblems/FairClonePack.lean) · [promote](../LeanSmallProblems/FairCloneMove.lean)

**第三步，没有空缺。** 假设 $w=|W|<s$。普通类型合计至多有 $k(a+s-1+w)$ 件。由总供给下界可得
$$
 |X_b|\ \ge\ 2k(a+s)+4-k(a+s-1+w)\ \ge\ ak+2k+4.
$$
普通非多数者对 $b$ 的比较和原市场的小包条件给出 $|X_b\cap G|\le ak+k$。故有一件原物品不在 $b$ 手里。把它给 $b$，若原持有人为普通非多数者就让该人取得空缺的多数，否则任选一名普通非多数者取得多数。让 $b$ 只保留原物品并加这一件，因严格递增而改善，省下的件数足够给新多数者。原多数者只需新物品即可保持其档次，其余人保留原物品，按原件数补足。这个改善违反 PO。[excess、saturated](../LeanSmallProblems/FairCloneVacancy.lean)

**第四步，投影回原市场。** 现在恰有 $s$ 名多数持有人。他们合计至多拿走 $2ks\le|H|$ 件。若其中有人持有原物品，剩下的 $a$ 人中必有人持有新物品。将一件流失的原物品补给后者，让多数者改用新物品取得多数，保住所有人的件数，产生严格改善。因此原物品全部归其余 $a$ 人。[clean](../LeanSmallProblems/FairCloneClean.lean)

将其余 $a$ 人的分配限制在 $G$ 上，公平比较可以直接投影。任何原市场的帕累托改善都可保留新物品原有归属并搬回来。原效用同价时原件数相同，因而总件数也不会减少。这与原反例矛盾。[impossible](../LeanSmallProblems/FairCloneClose.lean)

**第五步，保持递推条件。** 普通类型至多 $k$ 件时不可能拿到多数。若另一个包没有多数，则每块至多贡献 $k$ 件新物品。若其总件数超过 $(a+s)k$，原物品数便超过 $ak$，原市场的小包条件适用。其余条件由编码和总量下界保留。[scattered、Seed.extend](../LeanSmallProblems/FairCloneStep.lean)

## 如何选择层数与复用量

- $k\ge2$ 时，一次增加两人或三人。留一个全新块，另一块复用两件，其余块各复用一件。总复用量为 $s$，新增物品恰为 $2ks$。从两人起可达所有 $n\ge4$，三人用一轮增加一人。
- $k\ge1$ 时都能留一个全新块，其余各复用一件。只需 $s\le|G|+1$，新增 $2ks+1$ 件。一轮可将 $a$ 人扩至任意介于 $a+1$ 和 $3a+5$ 之间的人数。迭代 $t$ 轮以内即可覆盖 $2n+5\le9\cdot3^t$。在 Lean 中 $T(n)$ 写成 $\operatorname{clog}_3(\lfloor(2n+13)/9\rfloor)$，内层等于 $\lceil(2n+5)/9\rceil$。

[Built.layer、Built.flat](../LeanSmallProblems/FairCloneBuild.lean) · [flat_range、layered、build_all](../LeanSmallProblems/FairCloneRange.lean)

尚未证明 $k=1$ 时对数项必要。这个开销来自每轮保留一个全新块并限制其余块各复用至多一件。进一步压低斜率可研究如何降低多数持有人的总件数上限，或直接尝试在 $2kn-1$ 件给出更小的反例。现有递推只保留一名特殊参与者，未同时指定此前模型的转移路线或异质检查族。

## 复验

全仓构建通过，既有 Erdos677 声明的 sorry 警告与本专题无关。Lean LSP MCP 使用 lean_diagnostic_messages 和 lean_verify，抽查 Ordinary.clone_counterexample 和 density_clone。独立导入复查 CheckClone 59 项（56 个定理或引理与 3 项定义）和 CheckReserve 97 项，仅标准公理或无公理。未枚举，未重新查重，未独立复核或人工核对。

```bash
lake build
lake env lean scripts/fair/CheckClone.lean
lake env lean scripts/fair/CheckReserve.lean
```
