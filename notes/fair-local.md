# 不同严格递增偏好下的局部比较与不相交需求

**后续进展**　[三人定理](fair-triad.md) 已解决三人、任意正预算 k、m≤3+2k 的情形，包括三人 13 件预算 5。下文记录该轮证明时的范围。

[原问题](../LeanSmallProblems/FairMany.lean) · [前一轮的共同包络和相交族](fair-envelope.md) · [多人数量界](fair-weave.md) · [Lean 公理检查](../scripts/fair/CheckLocal.lean)

## 适用范围

任意有限正人数 $n$、有限物品数 $m$，整数 $k\ge1,d\ge3$，$m\le n+k+d$。每人对包的效用随真包含严格增加，允许不可比的包同价。目标是分完物品、全局 PO，并对每个目标包选一份至多 $k$ 件的公共删除集，令所有观察者同时不嫉妒。PO 与所有可行分配比较，包括部分分配。

本轮得到任意这类偏好的**反例必要条件**、几条**存在性充分条件**，以及区分这些条件的例子。没有得到任意不同偏好的无条件 $n+2k$ 定理。前一轮的精确等价仍限于共同包络模型。这一轮只借用相交和击中集的语言，证明依赖[共同下界与重组](../LeanSmallProblems/FairBetween.lean)，不假设跨人的效用可比。

## 1. 每份足够大的物品集合都必须蕴含需求

反设无解。[schedule_exists](../LeanSmallProblems/FairBetween.lean) 给出一组共同下界 $f_i=u_i(F_i)$ 和每人一行的完整 PO 分配 $Y^i$。每行人人至少达到自己的下界。该行目标 $B_i=Y^i_i$ 统一删除失败。任意重新分配若保住其他人在本行的效用且至少留一件空闲物品，则 $i$ 的新效用至多为 $f_i$。尤其 $B_i$ 的每个真子包都不超过这个下界。各行共用同一组 $f_i$，代表下界的各包 $F_i$ 不必互不相交。

称 $A$ 有需求，若存在 $q$ 使 $u_q(A)>f_q$。这句话不保证他在指定行愿意换包。称 $P$ 平静，若其中每个 $d$ 件包都没有需求。对 $|P|\ge d$，单调性也排除了其内部更小的需求。

[common_kernel、dense](../LeanSmallProblems/FairLocalStock.lean) 证明以下两条。

* 若存在平静的 $d+1$ 件集合，则所有平静的 $d+1$ 件集合都包含同一份 $d$ 件包。
* 任意 $d+2$ 件物品里都有一份有需求的 $d$ 件包。原先的 [no_core](../LeanSmallProblems/FairSafeCore.lean) 用 $k+d+1$ 件，并且要求 $d\le k$。

证明中，$k<|B_i|\le k+d+1$。上界来自其他人均非空。若每行都达到上界，所有非目标人都只持有一件。平静的 $d+1$ 件集合 $P$ 中的单件不可能达到任何人的下界，因为还可在 $P$ 内扩为 $d$ 件。因此 $P$ 在每行都包含于目标包，且是真子包。于是整份 $P$ 对所有人都安全，在任意行留下 $P$ 即可，矛盾。

固定一行 $j$ 满足 $|B_j|=k+s,\ 1\le s\le d$。平静的 $P$ 与 $B_j$ 至多重合 $s-1$ 件，否则留下其中 $s$ 件即可。若其他 $n-1$ 人每位都占用至少一件 $P$ 外的物品，则 $P$ 外至少有 $k+1+n-1$ 件，超过 $m-(d+1)$。故某位非目标人整包在 $P$ 中，且至少有 $d$ 件，否则可严格扩充至 $d$ 件。该行最多一位非目标人持有至少 $d$ 件，因为两位就需要至少 $(k+1)+2d+n-3>m$ 件。对所有 $P$ 都是同一位、同一包，取其中 $d$ 件即得。若有平静的 $d+2$ 件集合，分别删去共同包中的任意一件就会破坏这一性质。

## 2. 同时找任意多份

[two、packing](../LeanSmallProblems/FairLocalPacking.lean) 给出
$$
p\ge2,\quad |P|\ge pd+1
\quad\Longrightarrow\quad
P\ \text{中有 }p\text{ 份两两不交、各有 }d\text{ 件的需求。}
$$
这里用 $p$ 区分需求份数和共同改善的检查次数 $r$。需求者可以重复。没有断言 $pd+1$ 最小。

关键是 $p=2$。若所有需求两两相交，去掉任一份 $d$ 件需求后都可取到平静的 $d+1$ 件集合。这些集合含共同的 $d$ 件包 $L$，所以每份需求都避开 $L$。任选 $x\in L$，在 $P$ 内选 $d+1$ 件，避开 $x$ 并包含 $L$ 中另外两件。选出的集合缺少 $x$，必有一份 $d$ 件需求。该需求至少碰到 $L$ 中一件，矛盾。对更大的 $p$，每次先取一份需求，余下的规模仍满足归纳条件。

例如 $n=3,k=d=5,m=13$ 若无解，同一组下界下任意 7 件中都有 5 件需求，任意 11 件里都有两份互不相交的 5 件需求。这里只是必要条件。

## 3. 只在实际目标包上比较

取任意公共排序 $w$，允许并列，无须随包含单调。给定人 $i$、比较包 $X$ 和目标 $B$，写
$$
S(i,X,B)=\{A\subseteq B: |A|\le d,\ u_i(A)<u_i(X),\ w(X)\le w(A)\}.
$$
[at_contested](../LeanSmallProblems/FairLocalTest.lean) 只需检查下列情形。

1. $1\le|X|\le d$，$|B|>k$，且 $i$ 认为 $X$ 严格优于 $B$ 的每个真子包。
2. 存在完整 PO 分配 $Y$，$Y_i=B$。保住其他人本行效用并留至少一件空闲物品的任何重组，都让 $i$ 严格低于 $u_i(X)$。
3. 对每份大小 $|B|-k$ 的剩余包 $A\subseteq B$，同一个 $Y$ 中都有人 $q$ 满足 $u_q(Y_q)<u_q(A)$。若 $k\ge2$，还要求可选这样的 $q$ 使 $u_i(Y_q)<u_i(X)$。

对每个通过筛选的三元组，以下两项满足任意一项，就能保证原目标。

* 少于 $k$ 件即可击中 $S(i,X,B)$ 全族。
* 存在集合 $D$ 和整数 $p\ge2$，满足 $|D|+(p-1)d\le k$，且在避开 $D$ 的成员中找不到 $p$ 份两两不交的包。

所有三元组共用一个 $w$，但条件分支、$D$、$p$ 可各自选择。令 $d=k\ge3,p=2,D=\varnothing$，两两相交足以满足第二项。只要每一处都两两相交，就回到 $m\le n+2k$ 的存在性结论。[twice](../LeanSmallProblems/FairLocalTest.lean) 也给出了完全不检查 PO 点且在全部小包上要求相交的简化版。

证明见 [obstruction](../LeanSmallProblems/FairLocalRank.lean)。无解时，取所有至多 $d$ 件的需求中公共排序最低的 $X$，再取需求者 $i$ 的行。第 1、2 条来自下界，第 3 条来自失败及 [separate](../LeanSmallProblems/FairBetween.lean)。若 $|B_i|=k+s,\ s\le d$，全部 $s$ 件子包都有需求，且都落入 $S$。删掉 $D$ 仍够取 $p$ 份。若 $|B_i|=k+d+1$，每个有需求的 $d$ 件子包都落入 $S$。去掉少于 $k$ 件后仍有 $d+2$ 件，去掉第二项的 $D$ 后仍有 $pd+1$ 件，分别用前两节。两种情况均推翻筛选后的保证条件。

## 4. 去掉排序变量，并区分几种筛选

[rank_iff](../LeanSmallProblems/FairLocalPeel.lean) 针对只用第 1、2 条的 [at_point](../LeanSmallProblems/FairLocalTest.lean)。有合适的自然数排序，等价于对每个非空小包族 $T$ 都能抽出 $X\in T$，使每一处符合筛选的 $i,B$ 对族 $\{A\in T:A\subseteq B,\ u_i(A)<u_i(X)\}$ 通过同一个二选一检查。正向取最低者，反向逐个抽出并给余下排序加一。一般形式 [peel_iff](../LeanSmallProblems/FairLocalPeel.lean) 只需要检查性质随删去候选保持。这一等价刻画的是排序证书。

两个两人市场各有两块 $H_i$，每块 $k+1$ 件，$k\ge1$。令 $v_i(A)=|A|+(k+1)|A\cap H_i|$。

* [加性例](../LeanSmallProblems/FairLocalLimit.lean) 直接取 $v_i$。各拿自己的块已经无嫉妒且 PO。任何排序中，最低单件的拥有者都严格偏好它胜过对面块的真子包。对面块提供完整的单件逆序族，初版全局检查失败。然而第 2 条排除全部候选。只需给对方完整的自有块，自己留 $k$ 件自有物品，还空一件。
* [组合价值例](../LeanSmallProblems/FairLocalBarrier.lean) 取 $u_i(A)=v_{1-i}(A)+(v_{1-i}(G)+1)\mathbf1_{H_i\subseteq A}$。依旧严格递增，原样分块仍是无嫉妒的 PO 解。现在保住对方就得保住其整块，所以第 2 条可以成立。全部单件组成一个无法抽出任何成员的族，[stuck](../LeanSmallProblems/FairLocalBarrier.lean) 证明第 1、2 条合用的排序证书也可能不存在。[uncontested](../LeanSmallProblems/FairLocalBarrier.lean) 证明加入第 3 条排除了这个例子的全部候选。

下一步可研究在第 3 条下仍无法抽出的族。要利用跨行信息，须保留同一个人的下界和他在其他行持有的包。只用某一行中哪些包能被让出会遇到第二个例子。尚未证明加强后的检查对任意偏好都通过，也未证明其为必要条件。

## 5. 核验

[代码 a230402](https://github.com/WSGMReallyAi/lean-small-problems/commit/a2304029c5237d81c93b7a6b62df8ef43235287d)。Lean MCP 诊断及 lean_verify 抽查 packing、stuck，客户端退出时有事件循环清理异常。另行构建并联合导入入口中的 251 个 Fair 模块。CheckLocal 35 项、CheckEnvelope 38 项和 CheckWeave 53 项仅使用标准公理。未做全仓构建、枚举、独立 AI 复核、人工核对或新一轮文献查重。
