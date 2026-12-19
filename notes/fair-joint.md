# 替代包和空位的联合重组

[主定理与参数界](../LeanSmallProblems/FairSingle.lean) · [前一轮多人归约](fair-detach.md) · [乘积边界](fair-frontier.md) · [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1)

后续的[多单件匹配与循环交换](fair-routes.md) 允许任意多个单件，给出 n+8 的三组判据和两个例外包的必要结构。

## 结论

有限 n 人、m 件不可分物品，k≥1。每人对物品集合的估值随真包含严格增加，不可比的集合可同价，不要求可加。分配完整，帕累托最优性对所有可行分配成立。统一 EFk 指每份包可在比较时删去至多 k 件，删后所有人都不嫉妒该份。删除集可因包而异，同一份对所有观察者使用同一删除集。

**four_twelve** 证明四人 m≤12 时统一 EF4 与 PO 同时成立。没有附加单件排序条件。

**single_product** 设 n≥4，d≤k，m≤n+k+d。对一切自然数 a≤n、b≥2、a+b≤d+2，若

    ab ≤ k+b+2，且等号只在 a≥n−1 时可能出现，

则有完整的统一 EFk 与 PO 分配。原来的 frontier_product 要求等号只在 a=n 时出现。这里 a 是计数证书中的参数，不能事先认定为原多件包数。

**single_surplus** 给出不需检查 a、b 的版本。当 n≥4 且 (n−2)²≤k+2 时，充分界为

    m ≤ n+k+min(k, ⌊√(4k+11)⌋−1)。

取 d=⌊√(4k+11)⌋−1。有 a≥1 时令 q=a−1，则 4qb≤(q+b)²≤4k+11，故 qb≤k+2。等号时 (q−b)²≤3，两因子至多差 1。若 q<n−2，则 (q+1)²≤k+2=qb，强迫 b≥q+2，矛盾。a=0 时原不等式严格成立。

**single_guarantee** 取上述新界和 [frontierGuarantee](fair-frontier.md) 的较大者，新界范围外沿用旧界。**single_weak** 对一般单调估值给出同一范围的统一 EFk 与弱 PO（不存在所有人都严格改善的可行分配）。**single_corners** 给出对应的[分离覆盖判据](fair-cover.md)。

## 哪些参数真正多了一件

令 p=n−2。**adjacent_maxima** 同时处理以下两族边界，统一写为 r∈{p,p+1}，p≥2，r≥3，k+2=pr，m=k+2p+r+1。

| r | 预算 k | 物品数 m | 例子 (n,k,m) |
|---|---|---|---|
| p | p²−2 | k+3p+1 | (5,7,17)、(6,14,27) |
| p+1 | p(p+1)−2 | k+3p+2 | (4,4,12)、(5,10,22)、(6,18,32) |

两族都把旧公式的 4k+7 换成 4k+11，整数平方根恰好多 1，且 min 的 k 上限不截掉这次增量。给出的是充分界，未证明最佳性。

为什么只需这两族？在 single_product 中取实际超额 t=max(0,m−n−k)。若 a=n−1=p+1 取等，令 b=r，则 pr=k+2。用 (a,b+1) 排除 a+b<t+2。用 (a−1,b+1) 的严格不等式得 p≤r。r=2 会使 p=2、k=2、t=3，与 t≤k 矛盾。再用 (a+1,b−1) 得 r≤p+1。其余情形交给原有 frontier_product。

## 联合重组

沿用 [Good 与 Best](fair-growing.md)。参考分配 Z 可不完整，Good 要求每人非空，任一多件包的所有真子集对所有人安全，且包内每件单独看严格低于所有人的参考效用。Best 在 Good 中效用向量帕累托极大，同价时多件包持有人集合按包含极小。Piece 是相对参考阈值满足上述包内条件的非空集合。

1. **迫出同一件物品。** 假设无解。[singleton_edge](../LeanSmallProblems/FairFrontier.lean) 对每个 Best 强制 h=p+1 个多件包、唯一单件 Zₜ={x}，并给出弱改善它的完整 PO 分配 Y。失败包 B=Yⱼ 大小 k+r，有 Y(w)={x}，其余 p 份各两件。t 和 w 可以不同。所有普通物品 y≠x 单独看都严格低于每人的参考效用。若有 Good 使所有人连 x 也严格压过，向上优化即得到全多件的 Best，矛盾。记这个障碍为 Stuck。
2. **只比较局部改动。** [LocalBest、parts_local](../LeanSmallProblems/FairReach.lean) 只需阻止用旧包或至多 r 件的新包做帕累托改善。给定一组原多件持有人 S，在单件换手可达条件下，若排除在外的人无法严格受益于可用的小块，B 中来自 S 原包或未分配物品的候选集合 V 必须满足 |V|<r|S|。否则每个位置可拼足 r 件，利用失败性和循环交换构造改善。[fill_caps](../LeanSmallProblems/FairSource.lean) 保证转移空位仍满足大小限制。[deny](../LeanSmallProblems/FairJoint.lean) 说明可达者不能用小块填空并留下 r 件普通物品，否则剩余 r 件会引出严格改善。
3. **有人愿接手 x。** 令 (d,c)=(j,w)，若 j=t 则交换二者，保证 d 是原多件持有人，c 能接受 x。若有 t 以外的人弱偏好 x 于自己的原包，Route.overlap 给 |B∩Z(d)|=r−1。上界来自 deny，下界用 parts_local 去掉 d，结合 h·r=k+r+2。预留整个 Z(d) 后仍有 k+1 件。
4. **同时安排另一个位置。** [Route.joint](../LeanSmallProblems/FairJoint.lean) 对任意双件持有人 i 和任意 V⊆B、|V|≥k+1、V 与 Z(d) 不交，给出 A⊆V，|A|≤r。i、c 之间一人接 x，另一人 b 接 A，二人均至少保持参考效用，且 A 是 Piece。若 b 同价，则 A 必须就是原来的 r 件整包。证明再次去掉一个原多件位置，用计数迫出严格改善或整包。这个结论让替代包绕开已经预留的物品，避免按顺序贪心选包的冲突。
5. **重建有大小上限的起点。** [Route.aim、shorten](../LeanSmallProblems/FairPatch.lean) 找 d 最喜欢的普通单件。若它在 B 内，直接配对。若在 Yᵢ 内，把 Yᵢ 给 d，同时用 joint 安置 i、c。若降低 d 的阈值会让 A 的某个真子集不安全，就把该真子集给 d，保留 Yᵢ。得到 Short，即 Good 中每份至多 r 件，且所有人都严格压过所有普通单件。这个起点允许改变原来的效用向量。

## 只有 t 愿意拿 x 时

此时 w=t，d=j。若上一步找出的最喜欢的普通物品落在 Yᵢ 中，并且无法重建 Short，[Route.reject](../LeanSmallProblems/FairStill.lean) 迫使 i、j 都不能把 B 内至多 r 件的任何 Piece 看得比所有普通单件更好。否则 j 可直接拿那一块，或者 i 拿那一块而 j 拿 Yᵢ，真子集冲突仍用上面的办法处理。

Z 没有闲置物品，否则给 t 加一件就让所有人都严格压过每个单件，违背 Stuck。由 [tight_two](../LeanSmallProblems/FairRelease.lean)，其余多件包都是 B 内的完整 r 件包，只有 i、j 的原包各有 r−1 件在 B 内。这里用到 [uncovered_slots](../LeanSmallProblems/FairShift.lean)，至少两个原多件包要伸到 B 外，所以这两个原包的大小也至少为 r。

此时 parts_local 迫使 t 严格喜欢 B 内某个至多 r 件的 Piece 胜过 x。若 i、j 中有人把 x 排在所有普通单件之上，可让他拿 x，另一人拿 Yᵢ，t 拿刚才的 Piece，得到 Short。故他们各有某个普通单件至少与 x 一样好。

**更一般的交换引理** [rotate](../LeanSmallProblems/FairRelease.lean) 适用于任意非空的一组多件持有人。设每人从所有原多件包的真子集中选出自己最喜欢的一份，严格好于每个单件，且来源包仍在组内。沿着“选择者指向来源包主人”的关系取环。把环上各人的选择同时交给他们，由于环上来源互异且每份都是真子集，至少释放一件物品。环上每人已拿到全体真子集中自己的最爱，所以交换后各包的真子集仍安全。再把闲置物品给唯一接受 x 的 t，与 Stuck 矛盾。此处组取 {i,j}。每个普通单件都能在其原包中扩成一个真子集，因为原多件包至少三件。故最爱严格胜过所有单件，且由 reject 不可能出自其他人的整包。这样排除了最后一个分支。

## 回到全局帕累托最优

[Short.pivot](../LeanSmallProblems/FairPivot.lean) 在有单件 {x} 的 Short 中按效用向量极大化，同价时最小化满 r 件的包数。Stuck 保证可以保留这样的单件并取得 LocalBest。由 m=(p+1)r+2p−1 至少还有 p 件闲置，故除 t 以外必有人愿接 x。选两人以外的每个人各加一件，再扩展到全局 PO。若恰有两个满包，就选它们的主人留作可能的平局。

若新分配仍有失败包 B，令 |B|=k+s。留下普通单件就安全，故 s≥2。按单件计权得 s+|B∩{x}|≤r。若 s<r，[wrong_size](../LeanSmallProblems/FairSingle.lean) 对 V=B∖{x} 用 parts_local，得

    pr−2+s−1 ≤ |V| < (p+1)s，故 p(r−s)<3。

只剩 p=2，r=3，s=2，且 x∈B。此时 V 有五件，deny 排除 j 接受 x，也迫使其原包与 B 至多相交一件。另有一人能接 x，故去掉 j 后仍可用 parts_local，剩下至少四件却必须少于 2×2 件，矛盾。

于是 s=r，x 单独成包，其余仍是双件。[Route.close](../LeanSmallProblems/FairClose.lean) 用 overlap 迫使 d 的原包正好达到上限，且只有一件落在 B 外，记其所在的双件为 Yᵢ。还原 d 的整包，再用 joint 安排 i、c。局部极大性强迫同价，因此第二个整包也被还原。其余份均不足 r 件，满包数的极小性说明原来恰好这两个满包。由于 n≥4，至少有一个不在 j、i、w 中的人保留了严格提升后的份，与局部极大性冲突。

## 验证与下一步

Lean MCP 对主文件诊断无报错，核查 four_twelve、single_guarantee 均只用标准公理。全仓 lake build 通过，原 Erdős #677 警告保留。对本轮涉及的 47 个引理与定理运行 #print axioms，仅涉及 propext、Classical.choice、Quot.sound。本专题无 sorry、无 native_decide，未枚举。陈述及证明为本仓库自写，独立 AI 复核、人工核对及进一步查重待做，未主张首创或最佳性。

k=d=4 时 (a,b)=(3,3)、(4,2) 都取等。n=5 时第一个已经超出 single_product。一般 n+8 与 n+2k 仍未证明。下一步可尝试把 joint 中的单件接手选择换成多件互异单件的匹配，要求留出指定原包后仍能覆盖其余空位。还需要控制匹配失败时的封闭人群是否满足 rotate 的真子集偏好条件。现有 rotate 本身允许任意组大小，仍以唯一特殊单件和无人接手为前提。
