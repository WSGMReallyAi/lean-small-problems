# 任意人数的 n+8 与一般删除预算的乘积界

[一般定理](../LeanSmallProblems/FairSurplus.lean) · [四件删除](../LeanSmallProblems/FairEightAll.lean) · [上一步的条件结论](fair-routes.md) · [Teh 的多人问题](https://arxiv.org/abs/2607.23367v1)

**后续进展**　[同时改变人数、预算与观察组](fair-shield.md) 给出任意 n≥3 的统一 EFk 与全局 PO 新下界 n+k+⌊(2k−2)/(2n−3)⌋，可与乘积界取较好者。任意观察组的整族保证对每组 k、d 至多剩一个人数未判定。

## 结论与范围

设 n≥1 人，m 件不可分物品，两者有限，删除预算 k 为正整数。每人的估值取值于线性序，随真包含严格递增。不可比的包允许同价，无加性要求。以下保证给出完整分配 Y，满足 [UniformEF 和 Efficient](../LeanSmallProblems/FairMany.lean)。即对每个包 Y(j) 能选定至多 k 件物品，删去后所有人都不再嫉妒它。同一个包对所有观察者使用同一删除集，不同包之间可以不同。仅在比较时删除。帕累托最优针对所有可行分配，包括不完整分配。

* **eight_all** 证明任意人数 m≤n+8 时统一 EF4 与全局 PO 并存。上一轮对单件排序、可达性和原包大小的附加条件全部去掉。**twice_four** 把 1≤k≤4 的情形合成 m≤n+2k。
* **rim_surplus** 对任意 k≥1 给出

  $$m\le n+k+\min\{k,\lfloor\sqrt{4k+11}\rfloor-1\}.$$

* **peak_surplus** 同时利用 n 和 k。给定 0≤d≤k，令 $t=\min\{n-1,\lfloor(d+1)/2\rfloor\}$。只要 $t(d+1-t)\le k+2$，就保证 m≤n+k+d。**rim_product** 的等价用法是对所有自然数 a≤n、b≥2、a+b≤d+2 验证 ab≤k+b+2。
* **rim_guarantee** 可以直接用 m≤rimGuarantee n k，取上述平方根界和 [frontierGuarantee](../LeanSmallProblems/FairFrontier.lean) 二者的较大者。特别保留 n≥3 且 (n−1)²≤k+2 时 m≤n+k+min(k,n−2+⌊(k+2)/(n−1)⌋) 的结论。另有 **rim_corners** 对应[分离覆盖判据](fair-cover.md)。**rim_weak** 对一般单调估值在同一范围保证统一 EFk 和弱 PO，即无法让每个人都严格改善。

### 哪一部分变强了

single_le_rim 对任意 n,k 证明新保证不低于 [singleGuarantee](../LeanSmallProblems/FairSingle.lean)。product_step 证明两族严格改进。设 p≥2，b=p 或 p+1，k+2=pb，k≥4，n≥p+3。此时旧保证加一恰好等于新保证 n+k+p+b−1。因为 (p+b)² 为 4k+8 或 4k+9，两个整数平方根分别是 p+b−1 和 p+b。下表是直接代入该定理的例子。

| k | k+2 | 严格改进适用人数 | 旧保证 | 新保证 |
|---|---|---|---|---|
| 4 | 2×3 | n≥5 | n+7 | n+8 |
| 7 | 3×3 | n≥6 | n+11 | n+12 |
| 10 | 3×4 | n≥6 | n+15 | n+16 |
| 14 | 4×4 | n≥7 | n+20 | n+21 |

product_peak 证明了乘积检验本身的精确化简。换成任意正预算 K，去掉 a=0 的平凡项，令 x=a−1。对 x≤t，x(d+1−x) 在这一段递增。若允许 x>t，则 t 已是中点向下取整，此时 x+t≥d+1，乘积不再增大。反向用 x=t 和 b=d+1−t，若 t=0 或 b≤1 则乘积至多 1。应用时取 K=k+2。中点可用时归入平方根界，人数先达到上限时归入固定人数界。

这只刻画了这套乘积判据的范围。比如 k=d=5，n≥4 允许 x=b=3，而 9>7。要证明这时的 n+10 仍有解，就得利用乘积估计以外的结构。不能由检验失败推出存在反例。两人的[专门定理](efk-threshold.md)仍有更强的保证。

## 证明核心

记 Z 为参考分配，h 为其中多件包数，f 为闲置物品数，Q 为所有多件包的并。Good 要求包两两不交，每人非空，各多件包的每个真子集对每人都不优于其参考包，包内的每件物品单独看都严格较差。参考分配可以不完整。以下只在反设不存在所求分配时推导失败结构。每次需要测试公平性时，都先扩展到全局 PO。

### 一次只需缩短一个包

[FairLimited](../LeanSmallProblems/FairLimited.lean) 的 Bench 允许在 Good 中与两类包组成的新分配比较。沿用旧包时可以任意换手，新做的包则最多 r 件。要求这样的比较不能严格帕累托改善，同效用时不能按包含关系严格缩小多件持有人集合。此性质既由无上限的 Best 满足，也由有上限的 Limited 满足。

[FairRotate](../LeanSmallProblems/FairRotate.lean) 的 Trim 允许重组后保留一个指定例外包，其余包都少于 d 件。每个人的新包只须严格胜过原单件物品以外的每件物品单独给他的价值，称为 High。允许降低参考效用很重要。任何新单件持有人只能拿原单件，所以新多件包数至少是 h。[FairDescent](../LeanSmallProblems/FairDescent.lean) 的 Trim.optimize 在保留这一例外的范围内向上优化，得到 r=d−1 的 Bench。互不相交保证至多一个 d 件包。反设失败却会要求两个这样的包，因而无需同时缩短两个例外包。

### 两种失败结构

设 m=n+k+d，5≤d≤k，(d+1)²≤4k+11，h+r≥d+2。[FairFork](../LeanSmallProblems/FairFork.lean) 的 Bench.fork 从 Bench 出发，利用 pool_or_access 选一群单件持有人 T。记 H 为群外单件物品的集合，P 为其补集。每个人的参考包至少与任意 P 中单件一样好，群外的人都严格更好。T 为空时有从原多件持有人沿可接受的原单件到达全体的性质。T 非空时有 |T|>f，先给其中 f 人各补一件闲置物品。再扩展到完整 PO 分配 Y，取其中一个统一删除失败的包 B=Y(j)，写 |B|=k+s，得 s≥2。

1. T 为空。利用局部最优性，把 B 中的普通物品分给可沿单件路径换手的起点，并尝试少用一个起点。parts_local 和 omit_local 的计数把失败压到 h+s=d+2，hs=k+s+2，s≤r。原单件仍以单件出现，B 外的多件包都是由普通物品组成的双件包。这给出 Relay。
2. T 非空。flexible_edge 给出 h+f+s=d+2，(h+f)s=k+s+2。恰有两个例外，其余原多件包都完整进入 B 且各有 s 件。B 中来自 Q 以外的物品恰为 2f 件，而 deficit 要求至少 fs 件。[FairRim](../LeanSmallProblems/FairRim.lean) 的 Rim.factors 从等号推出 s≥3，因此 f=0。

**两个例外必须各有 d 件。** balance_all 也能处理稍后的 s=2 情形。两个例外包合计 2d 件，分别向 B 贡献 s−1 件。B 以外的多件包只能是 Q 中的双件包。若某个例外包超过 d 件，其落在 B 外的每件物品都必须和另一个例外包的物品配对。否则一整个双件包来自同一个大包，再补一件仍为原包真子集，严格胜过当前双件包，违反 Good 及 Y 不降低参考效用。cross_count 据此给出从大包剩余物品到小包剩余物品的单射，矛盾。

### 匹配失败时转向循环

[FairServe](../LeanSmallProblems/FairServe.lean) 将 B 中不超过给定上限、能达到指定接收人 High 门槛且每个真子集对所有人都安全的包称为 Serve 的见证。沿单件路径移动空位，若终点有这样的包，可以重建受限 Good。Scene.fill 在终点取仍达标的极小子集，保证即使降低该人的门槛，也保住真子集条件。若终点拒绝所有此类包，就从外部取含其最爱普通物品的双件包，再为新的空位找第二条路径。Relay.supply 用上一轮的 reroute 取得第二个替代包，给出所有包至多 s 件、所有人都满足 High 的重组。

第二种结构未必有 reroute。若不能在 d−1 上限内重建，Scene.two_rejections 对两条路径可达集的并计数。原单件都能在并集中找回，两个不同的多件位置就要求至少两个原多件持有人。这两人都拒绝 B 内的替代包。完整进入 B 的原包能供其主人使用，因此拒绝者恰为两个例外包的主人。

Scene.shorten 让每位拒绝者从所有原多件包的真子集中选最爱。该选择严格胜过所有普通单件。例外包中的单件可多加一件仍为真子集。若最爱真子集只与 B 内某普通单件同价，给单件添上 B 内另一件即可得到被拒绝的替代包，矛盾。选择的来源只能是例外包，否则它本身也是可用替代包。把选择者指向来源，沿环同时替换。最爱性质保护了真子集条件，至少一个例外包被缩短，得到 Trim。

### 下降终止

rim_exact 从无上限 Best 出发，先取 r=d+2。两种结构都给出 Trim 且 h≥4。优化后只剩至多一个 d 件包，故再用 Bench.fork 只能得到 Relay。由 Relay.supply 重建上限 s 的 Good 并向上优化，多件包数不减，仍满足 h+s≥d+2。在所有满足此条件且上限小于 d 的 Limited 中选上限 r 最小的一个。下一次重建给出 s≤r。若 s=r，就能用 Relay.restore 还原旧包，推出 k+1<2s，与 Rim.factors 的 2s≤k+1 冲突。于是上限严格下降，违反最小性。

### k=d=4 时如何释放一个单件

等号此时允许 s=2 或 3。可达分支用上一轮的 no_relay 处理，包括 s=3 的同价问题。非空 T 分支仍有两个四件包。若 f=0，直接做上面的 Scene.shorten。若 f>0，则 s=2，h+f=4。以下是这一情形需要的额外论证。

1. [FairShelter](../LeanSmallProblems/FairShelter.lean) 选按包含极小的非空 T，记得到补物的人为 D，L=T∖D。相对于 P 中每个单件，弱胜称 Warm，严格胜称 Hot。此时 L 非空且 |Lᶜ|=|H|+4。凡使全体 Warm、L 外全体 Hot 的可行分配都不能闲置物品。否则再提升一人，扩展到 PO 后每包 C 都有 |C|+|C∩H|≤5，删至多四件即可只留安全单件或空集。六件失败包出现时，L 中每人必只拿 P 中一个单件。
2. Shelter.release 允许指定任意物品 x，给 L 重配时避开 x、H 和 Q。若 x 原在 T 内，从其持有人沿可接受的单件走到 D 或能接受闲置物品的人，沿路换手即可。走不到时从 T 中去掉可达集会得到更小的非空 Shelter，违反极小性。
3. [FairActive](../LeanSmallProblems/FairActive.lean) 从 j 出发，沿着能让当前人保持 Hot 的 Y 包移动空位。Active.deny 排除任何可达者能用一对物品达到 Hot，其中一件 w 在 B∩Q，另一件 x 在 P 且若属于 Q 就也在 B。若 x 属于 Q，保留 L 的原单件并闲置一件原闲置物品。否则释放 x，并从 B∩Q 留出另一件物品。两种都违反第一步的无闲置结论。
4. [FairUnwind](../LeanSmallProblems/FairUnwind.lean) 据此排除可达者属于 T 或持有已被 B 吸收的原双件包。每个可达者最爱的 P 中单件只可能在 Q∖B，其所在的外部双件包也可达。可达者原有的群外单件都在可达集内以单件找回，加上 j 和外部双件位置，迫使两个例外包的主人都可达。他们各自的最爱来自两个例外之一。沿环把来源包换成含最爱的双件包，保持所需门槛并释放物品，再次矛盾。

至此 Bench.force_four 同时给出 Trim 和两个四件包。首次从 Best 出发，第二次在 Trim.optimize 之后用 Bench.sheltered 得到非空 T，此时至多一个四件包，矛盾。m<n+8 由旧界覆盖。

后续见[多包换手与严格 Hall 条件](fair-crowd.md)，处理任意个例外包的一类失败，并给出一般 k 的单件排序判据。

## 验证与后续

全仓 lake build 通过，原有 Erdos677 警告保留。十个新增模块和 FairLimited、FairRelease 中共 68 项公开定理和引理经 #print axioms 核查，依赖均包含于 propext、Classical.choice、Quot.sound。使用 Lean MCP 做诊断和重点核查。本专题无 sorry 或 native_decide，未枚举。陈述与证明自写，模型 GPT-6（OpenAI Codex），尚待独立 AI 复核、人工核对及进一步查重，不主张首创或最佳性。

下一步可研究多于两个例外时的缩短。现有 two_rejections 保证两人拒绝，但若存在第三个例外，最爱真子集的来源可能落在两名拒绝者之外，无法直接在该集合上取环。需要扩大拒绝者集合，或处理路径以可接受替代包终止的情形。即使解决这一点，也要重新证明未达到计数等号时的结构。
