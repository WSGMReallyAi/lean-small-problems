# 任意多对共用一件物品与任意观察规则的预算判据

[问题和文献](fair-source.md) · [首次失败件数](fair-join.md) · [此前的个人认可模型](fair-access.md) · [Lean 复验](../scripts/fair/CheckReserve.lean)

人数和物品数均有限。每件物品只给一个人。要求完整分配，帕累托最优（PO）允许与任意可行的部分分配比较。每个人的效用在集合真包含下严格递增。以下反例与指定偏好都可以取归一化、自然数值、边际收益递减的效用，没有要求可加性。

**后续进展**　[两类偏好的递推反例](fair-clone.md) 已将所有正预算的人均极限上界降至 $2k$。十人反例排除了 $2k+3/2$ 取等。下文保留本阶段的结果。

[删除预算的联合实现与压缩](fair-deletion.md) 进一步覆盖任意偏好下固定 PO 分配的检查，区分可变市场与同一偏好下选分配的量词。

## 一般问题

令 $B_k(n)$ 为统一删除 EFk 与 PO 首次不能普遍保证的物品数，$F(n,k)=B_k(n)-1$。对 $n=2g+e\ge2$，$e\in\{0,1\}$，$k\ge0$，有

$$
 B_k(n)\le U=g(4k+3)+1+e(3k+1).
$$

[Ordinary.reserve_counterexample、reserve_upper](../LeanSmallProblems/FairReserveUpper.lean) 证明每个 $m\ge U$ 都有反例，甚至允许不同观察者对同一个包各删至多 $k$ 件也无法兼得。偶数时只检查配对中的双向比较就能得到反例。奇数时沿用加一人及 $3k+1$ 件的引理，再用限制引理覆盖更大的件数。两人正预算时与已知精确值相符。

对 $k\ge1$，相较个人认可模型，上界减少 $\lfloor 2kg/(4k+1)\rfloor$ 件。例子为 $k=1,n=14$，此前上界 52 件，现在 50 件。新构造允许组内标记充当共用品的替代物，并删去了同等级下按本组专属品数量比较的步骤。原模型关于认可集合的充要条件仍在原偏好下成立。

[reserve_savings、density_reserve、density_reserve_iff、reserve_alternatives](../LeanSmallProblems/FairReserveDensity.lean) 还给出

$$
 \rho_k=\lim_{n\to\infty}B_k(n)/n\le 2k+3/2.
$$

上界降低 $k/(4k+1)$，$k=1$ 时从 3.70 降至 3.50。等号成立当且仅当对每个 $g\ge1$，在 $2g$ 人、$g(4k+3)-1$ 件时统一 EFk 与 PO 总能兼得。正向用下确界，反向将任意可能打破斜率的反例复制两份，得到偶数人数的反例。于是恰有以下两种可能。

- 每个 $B_k(2g)$ 都在 $g(4k+3)$ 和 $g(4k+3)+1$ 这两个整数中。
- 存在固定 $\delta>0$，使所有充分大的 $n$ 都有 $B_k(n)<(2k+3/2-\delta)n$。

这没有判定哪种情况成立。极限讨论的是有限市场。

## 任意组大小的计数引理

[Ready、overloaded、bound](../LeanSmallProblems/FairReserveBound.lean) 允许任意有限多个非空组，组大小任意。个人比较先看单调等级，再看包的总件数。组 $j$ 有专属品 $M_j$，各组专属品互不相交，公共备用集合 $C$ 在所有专属品以外。对给定完整分配，假定每组分别满足两项条件。

1. 仅用本组专属品就能同时保住成员的等级，且每人所需件数不多于原包。
2. 用本组专属品和备用集合可以同时严格提高每位成员的等级。

记组数为 $g$。若分配是 PO，则每组的实际总件数严格小于 $|M_j\cup C|$，从而

$$
 m+g\le\sum_j |M_j\cup C|.
$$

否则对一组执行严格提升方案，其余组先用各自的专属品保级。再从全市场剩下的物品中补足其余每人的原件数。件数总和足够，各人等级单调，所以得到帕累托改善。此处从未假定原分配的专属品留在本组。若 $C=\{z\}$，不等式给出 $m\le\sum_j|M_j|$，与 $z$ 在各组之外矛盾。

## 怎样使每对人都满足两项条件

下文省去组下标。将 $M$ 划成两个标记块 $W_i,W_{\bar i}$ 和中央集合 $Z$。写 $T_i=M\setminus W_i$。每人任选非空 $F_i\subseteq W_{\bar i}$。目标 $i$ 的允许删除族 $\mathcal D_i$ 含空集，任何允许删除都不能覆盖 $W_i$，两边各取一个允许删除的并集不能覆盖 $Z$。基本等级按下列顺序取第一条满足的值。

| 等级 | 包 $A$ 满足的条件 |
|---|---|
| 3 | $T_{\bar i}\subseteq A$ |
| 2 | 有 $D\in\mathcal D_{\bar i}$ 使 $T_i\setminus D\subseteq A$ |
| 1 | 有整个 $W_i$，另有 $z$ 或 $F_i$ 中至少一件 |
| 0 | 其余 |

[Rank](../LeanSmallProblems/FairReserveRank.lean) · [Pair](../LeanSmallProblems/FairReservePair.lean) · [Market](../LeanSmallProblems/FairReserveMarket.lean)

同伴之间的公平比较排除第 3 级。若一人占有整套最高级所需物品，另一人的包达不到第 2 级，而观察前者的包在任何允许删除后仍能看到至少第 2 级。排除最高级后，至少一人等级为 0。两份第 2 级会争用中央物品，第 2 级与第 1 级会争用标记块，两份第 1 级无法同时取得额外触发物。

因此保级时只需照顾至多一位正等级者。第 2 级保留原包中属于 $T_i$ 的物品，第 1 级用一件本组认可标记替换公共物品。严格改善时把 $W_i$ 和 $z$ 给原来为 0 级的一人，其余专属品 $T_i$ 给同伴。前者至少升至 1 级，后者升至 3 级。每组都能单独这样做，计数引理只需实际改善其中一组。

### 同时指定预算、块大小和中央件数

[Sizes](../LeanSmallProblems/FairReserveSizes.lean) · [layout_iff、minimum_iff](../LeanSmallProblems/FairReserveRange.lean) · [matching、matrix](../LeanSmallProblems/FairReserveMatching.lean)

若按件数允许删除，目标预算为 $K_{ji}\ge0$，标记块大小为 $w_{ji}$，中央件数为 $t_j$，上述布局存在当且仅当

$$
 w_{ji}>K_{ji},\qquad t_j>K_{j+}+K_{j-},\qquad
 m\ge1+\sum_j(w_{j+}+w_{j-}+t_j).
$$

取最小整数得到该构造的最小件数 $1+\sum_j(2(K_{j+}+K_{j-})+3)$。一般市场只得到反例上界。给定任意完美匹配及有向预算矩阵 $B$，令 $K_{ji}$ 等于同伴观察该目标时的预算即可。可以在所有匹配中选择这个和最小的一组配对。

## 一套固定偏好同时判定所有观察规则

固定 $g,k\ge1$，取 $2g$ 人，$m=g(4k+3)+1$。每组两个标记块各 $k+1$ 件，中央集合 $2k+1$ 件。各组共用同一件 $z$。用预算 $k$ 定义上述基本等级。现在仅将第 0 级再分两档，持有本组全部中央物品者优先。最后仍以总件数打破同档平局。下述结论使用这个细化后的偏好。

[all_tests、all_matrices](../LeanSmallProblems/FairReserveTests.lean) 证明存在**同一套**满足前述要求的效用，对任意检查族 $\mathcal T$ 均有如下判据。检查 $(j,S,\ell)$ 要求从目标 $j$ 的包中删至多 $\ell$ 件，使观察者集合 $S$ 中所有人同时不嫉妒。不同检查可各选删除集。用 $p(j)$ 表示同伴。

$$
 \text{存在通过所有检查的完整 PO 分配}
 \iff \exists j\ \forall S,\ell,\quad
 ((j,S,\ell)\in\mathcal T\ \land\ p(j)\in S)\ \Longrightarrow\ \ell>k.
$$

右端只量化目标为该 $j$ 的检查。若该目标没有任何含其同伴的检查，条件自动成立。偏好在指定检查族前固定，分配可随所选目标改变。检查族可以包括任意多项，包括同一观察集合的多个不同预算。

- 对任意有向预算矩阵 $B$，每对观察者和目标分别检查，判据为 $\exists j,\ B_{p(j),j}>k$。所有非配对方向都可以是零预算。
- 对每个目标给定预算 $K_j$，无论全体统一删除或只检查同伴，判据均为 $\max_j K_j>k$。[universal_frontier](../LeanSmallProblems/FairReserveExact.lean) 覆盖全部非负向量，含只有一个非零坐标的情形。
- 对任意 $b\ge1$，若检查所有至多 $b$ 人的集合且预算相同，最小预算为 $k+1$。

**必要性。** 若每个目标都有含其同伴且预算至多 $k$ 的检查，抽取这些检查即可应用前面的计数证明。细化等级后，保级时为原 0 级者保留原有中央物品，另一人所需的中央物品仍来自自己的原包。其余论证不变。[bonus_ready](../LeanSmallProblems/FairReserveBonus.lean)

**充分性与实现。** 选出合格目标 $(a,h)$。给它 $T_{\bar h}$，给同伴 $W_{\bar h}$ 和 $z$。每个其他组把 $W_h$ 与一件 $F_h$ 中的标记给成员 $h$，整套中央物品给另一人，余下 $k$ 件标记全部交给选中目标的同伴。[任意映射分配](../LeanSmallProblems/FairReserveCycle.lean) · [按组拆分](../LeanSmallProblems/FairReserveMove.lean) · [集中分配](../LeanSmallProblems/FairReservePile.lean)

只有选中目标的同伴可能嫉妒它。涉及这一比较时，从目标包任删 $k+1$ 件即可，余下 $2k+1$ 件达不到第 2 级。其余比较无需删除。具体地，观察者的标记块或者被自己保留，或者被拆散，所以在别人的包里触发不了第 1 级。除所选目标外，凡含有观察者所在组中央物品的包都至多 $2k+1$ 件。尤其是接收大量余下标记的包没有任何中央物品，件数再多也不会引起嫉妒。[Pile.accept](../LeanSmallProblems/FairReserveExact.lean)

**PO。** 任何弱改善必须让选中目标保住最高级，它的同伴因此必须保住 $z$ 且无法升级。其他组中，持有标记的一方至少还需 $k+2$ 件，件数相同时不能升级。另一方因 $z$ 被占用而只能处于基本第 0 级，必须保住整套中央物品及原件数。每个人的件数都不能减少，合计迫使每人件数不变，从而无人严格改善。[Pile.efficient](../LeanSmallProblems/FairReservePilePO.lean)

前述偏好均先用字典序表达。[all_rules](../LeanSmallProblems/FairReserveFixed.lean) 通过保留全部包的弱序得到一套自然数值的严格递增 DR 效用，同时保持所有公平规则和 PO 的可解性。

## 基本偏好的独立结论和范围

没有细化第 0 级时，[Grades](../LeanSmallProblems/FairReserveGrades.lean)、[Plan](../LeanSmallProblems/FairReservePlan.lean)、[Efficient](../LeanSmallProblems/FairReserveEfficient.lean)、[Fair](../LeanSmallProblems/FairReserveFair.lean)、[Budget](../LeanSmallProblems/FairReserveBudget.lean) 与 [fixed_profile](../LeanSmallProblems/FairReserveFixed.lean) 已覆盖所有统一预算，以及每对至少一个正坐标的预算向量。[Scatter](../LeanSmallProblems/FairReserveScatter.lean)、[Lock](../LeanSmallProblems/FairReserveLock.lean) 与 [full_frontier](../LeanSmallProblems/FairReserveFrontier.lean) 通过轮换剩余标记，覆盖 $g\ne2$ 时的所有向量。两组时只剩一个未选组，无法在未选组间作无固定点置换。细化偏好解决了构造覆盖的问题。基本偏好下两组的稀疏预算情形未据此判定。

判据只针对所构造的偏好，不能推出任意偏好下的精确阈值。下一步可以直接针对 $2g$ 人、$g(4k+3)-1$ 件寻找普遍保证，或改变组结构构造在这一件数已失败的实例。后一方向只要对某个 $g$ 成功，就能严格降低相应 $k$ 的极限上界。

## 复验

全仓运行 `lake build` 通过，既有 Erdos677 声明含 `sorry` 的警告与本专题无关。独立运行以下命令检查新模块 97 项及此前模型 130 项，均仅依赖标准公理或无公理。

```bash
lake env lean scripts/fair/CheckReserve.lean
lake env lean scripts/fair/CheckAccess.lean
```

Lean LSP MCP 用于诊断及主定理抽查。没有做实例枚举，未独立复核、人工核对或重新查重。
