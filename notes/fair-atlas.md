# 整个帕累托前沿上的联合实现和跨点改善

[原问题](fair-source.md) · [同一效用向量](fair-scene.md) · [单表](fair-deletion.md) · [数值下界](fair-descent.md) · [反例上界](fair-clone.md) · [Lean 清单](../scripts/fair/CheckAtlas.lean)

固定 $n>0$ 人、$m\ge0$ 件不可分物品。效用在真包含下严格递增，不可比包允许同价。完整分配 $X$ 的帕累托最优性（PO）相对于所有可行分配检查，包括未分完的方案。记 $p^X_j(T)$ 为从 $X_j$ 删去多少件才能让 $T$ 中所有人同时不嫉妒剩余包的最小值。删除只用于比较。以下定理都在 FairMany.Atlas。

[后续的任意次共同改善定理](fair-joint-region.md) 已给出任意正预算和正检查次数的全人数精确分界。两次可到 n+4k+1，三次在 n+2k 已有同偏好反例。全员观察时需另行处理效用相同的重组。

## 只看一个群体时，可以省去哪些信息

设非空 $S$ 是恰好拿到非空包的人，$J\subseteq S$ 是要保护的人，$v_i$ 是任意效用下界。对固定偏好，[project、invariant](../LeanSmallProblems/FairAtlasProject.lean) 证明

$$
\begin{aligned}
 &\exists X\text{ 完整且 PO},\quad \operatorname{live}(X)=S,\quad
   \forall i\in J,\ u_i(X_i)\ge v_i\\
\iff{}&\exists (Z_i)_{i\in J}\text{ 两两不交且各非空},\quad
  \sum_{i\in J}|Z_i|+|S\setminus J|\le m,\quad
  \forall i\in J,\ u_i(Z_i)\ge v_i.
\end{aligned}
$$

所以只看 $J$ 的共同下界可达性，额外参与者只需记录人数。替换这些人、改变他们的偏好均不影响答案。严格下界也可用右边见证的实际效用作新下界。不能据此删去精确等值条件或预算表中的观察者身份。

证明从右向左先给其余每位参与者一件，再在保持其他人空包且不损害已有收益的条件下取极大值。若有全局改善，留在 $S$ 外的任意一件都能转给 $S$ 中某人产生严格改善。若没有留在外面的物品，改善已经发生在限制内。两种情况都矛盾。见 [extend_face、spent](../LeanSmallProblems/FairAtlasFaces.lean)。

**前沿中必有的点。** 对任意 $1\le r=|S|\le m$ 和 $i\in S$，可以让 $i$ 拿到在至多 $m-r+1$ 件内最喜欢的包。每个达到该最高效用的点都给 $i$ 恰好 $m-r+1$ 件，其他参与者各一件。若 $S$ 外有空包者，包含该人的每个观察组都要求删空目标包。因此这些组的需求向量必取到对应的件数向量。见 [peak](../LeanSmallProblems/FairAtlasProject.lean) 和 [peak_size、rest_size、mandatory](../LeanSmallProblems/FairAtlasPeak.lean)。

当 $r<m$，两个不同的人无法在同一向量同时达到该最高值。不同 $S$ 由效用是否超过空包值区分。[count](../LeanSmallProblems/FairAtlasCount.lean) 用指标集基数给出不同 PO 效用向量总数的下界。将指标按 $r$ 分组，手算得 $m>0$ 时至少

$$
\sum_{r=1}^{\min(n,m-1)}r\binom nr+\binom nm .
$$

取 $m>n$ 得 $n2^{n-1}$。这是每套偏好都满足的下界，未证明最优。$m=0$ 只有一个空分配，此时 Lean 的指标集为空。

## 跨点改善怎样用到删除问题

[protect、residual、two](../LeanSmallProblems/FairAtlasProtect.lean) 允许每个人从不同分配出发。当 $m=n+q$ 且起点都全员非空时，任何目标包至多有 $q+1$ 件。对 $r$ 位不同观察者，各选一个删去恰好 $k$ 件后他仍严格想要的包。只要选出的包两两不交，且

$$r\max(q-k,0)\le q,$$

就存在同一份全员非空的全局 PO 分配，每位观察者都严格超过各自起点的效用。实际所需条件可放宽到所选包的总件数至多 $q+r$。特别地，$q\le2k$ 时两人自动满足件数条件。$k=5,q=10$ 时两份剩余包分别至多六件。

**只知道个人比较时的精确保证。** 每人给定目标物品集 $A_i$ 和件数 $d_i$，令 $J=\{i:d_i>0\}\subseteq S$。已知 $i\in J$ 对 $A_i$ 中任意 $d_i$ 件的效用严格超过 $v_i$。所有满足这些比较的严格递增偏好和下界都能在参与集 $S$ 上同时严格改善 $J$，当且仅当

$$
\forall H\subseteq I,\quad \sum_{i\in H}d_i\le\left|\bigcup_{i\in H}A_i\right|,
\qquad
\sum_i d_i+|S\setminus J|\le m .
$$

[hall_gain、hall_gain_iff](../LeanSmallProblems/FairAtlasHall.lean) 正向取不交子包再用投影，适用于任意线性序。反向连自然数值偏好都足够。用 $u_i(B)=|B|+(m+1)\mathbf1_{|B\cap A_i|\ge d_i}$ 和 $v_i=m$，达到严格改善就必须满足件数要求。这里量化所有下界，若另有信息表明下界来自特定 PO 点，必要性不能照搬。

取 $d_i=|A_i|-k>0$ 对应某位固定观察者无论删哪 $k$ 件仍嫉妒。两位这样的观察者在 $q\le 2k$ 的全员非空起点，非平凡 Hall 条件化为 $|A_1\cap A_2|\le2k$。若失败，两包只能相等且均有 $2k+1$ 件，这是由件数上界直接得到的推论。统一删除失败允许观察者随删除集改变，不能直接改成个人失败。

## 两次统一删除失败可以同时改善

**[both](../LeanSmallProblems/FairAtlasBoth.lean)**　取任意 $k\ge1$ 和 $m\le n+2k$。在同一套严格递增偏好下，任取两份全员非空的可行分配 $X^0,X^1$，允许相同，起点无需 PO。分别选取目标 $j_b$ 和观察组 $O_b$，$b=0,1$。若两次都无法在目标包中删至多 $k$ 件令该组同时满意，则有**同一份全员非空的完整全局 PO 分配** $Y$ 满足

$$
\forall b\in\{0,1\},\quad \exists i\in O_b,\qquad u_i(Y_i)>u_i(X^b_i).
$$

两次的改善者可以相同，观察组可以交叠。没有要求某位固定观察者见证每种删除的失败。结论只保证这两次严格改善，未保证其余人不受损或 $Y$ 公平。

**任意多组。** [group_hall、coalesce](../LeanSmallProblems/FairAtlasGroups.lean) 允许任意有限多个检查 $t$。每组 $O_t\subseteq S$，给定目标物品集 $A_t$、剩余件数 $c_t+1$ 和分人门槛 $v^t_i$。若每个该大小的剩余包都有人严格想要，且

$$
\forall H,\quad \sum_{t\in H}(c_t+1)\le\left|\bigcup_{t\in H}A_t\right|,
\qquad
\sum_t c_t+|S|\le m,
$$

则恰有 $S$ 参与的某份完整 PO 分配让每个检查至少一位组员严格超过对应门槛。组版本证明了充分性。先按 Hall 选不交包，再为每个包选观察者。同一人若出现多次，保留他门槛最高的一次即可。丢掉其他包不会增加超出每人一件的总开销，再用投影定理。

**为什么两组无需附加条件。** 写 $q=m-n$，两个失败目标都介于 $k+1$ 件和 $q+1$ 件之间。因此两个 $c_b$ 之和至多 $2(q-k)\le q$。若两包交集至多 $2k$ 件，[pair_hall、pair](../LeanSmallProblems/FairAtlasPair.lean) 直接适用。否则 $q=2k$ 且两包恰为同一批 $2k+1$ 件。第一组有一人不是该目标的主人，他的起点包必为单件，且在大包外。从大包删去 $k$ 件，给此人原单件和删去的一件。第二组有人严格想要剩下的 $k+1$ 件。两个改善包互不相交，共花 $1+k\le2k$ 件额外物品，再用 coalesce 即可。

例如 $k=5,m=n+10$，每次失败时最多需要六件作为严格改善的见证。若两包都等于同一批十一件，直接改用两件和六件。这个结论对所有人数成立。

## 哪些分配、排序和预算表恰好构成整个前沿

上一轮允许出现其他 PO 效用向量。这一轮固定人和物品，还要求给定的清单 $P$ 恰好列出所有完整 PO 分配。每个 $X\in P$ 给出每人的序分数 $w_i(X)$。只指定比较和同价关系，分数的差值没有约束力。允许额外给一组严格比较 $E(X,i,A)$，表示 $i$ 严格偏好 $A$ 胜过 $X_i$。

[Ticket、Packs](../LeanSmallProblems/FairAtlasPack.lean) 在 $X,i$ 处只检查三种严格改善要求。

* 已指定的 $E(X,i,A)$。
* 在 $X_i$ 上添加任一新物品。
* 取清单中另一分配 $Y$ 的 $Y_i$，其中 $w_i(Y)>w_i(X)$。

[Complete](../LeanSmallProblems/FairAtlasExact.lean) 与 [complete_iff](../LeanSmallProblems/FairAtlasForced.lean) 给出充要条件。

1. 清单中每份分配都完整可行。
2. 分数向量间没有严格帕累托支配。
3. 对任一清单向量，逐人从清单里取与该人分数相同的本人包，若重组成完整分配，它也在清单中。
4. 对任意一群人，每人独立选择清单起点和一个上述要求。若要求的物品包两两不交，则清单中要有**同一个**点，使每位参加者严格超过自己的起点分数。空人群也要检查，故清单非空。

必要性通过把不交包分给相应的人再向全局 PO 改善得到。充分性的关键是定义强制比较 $F(X,i,A)$。若在某个 $w_i(Y)\ge w_i(X)$ 的清单点有一个要求包包含于 $A$，则 $F$ 成立。对任意可行分配，逐人从自己包中能容纳的要求中选起点分数最高者。条件 4 给出一个清单点，在那里无人被迫严格偏好这份可行分配中的本人包。由此得到[覆盖构造](fair-cover.md)所需的下闭集。条件 2 保证清单点本身不会引出错误的严格比较。条件 3 收回所有可能出现的等值重组。

[Complete.realize](../LeanSmallProblems/FairAtlasExact.lean) 构造同一套归一化、自然数值、边际收益递减偏好，使所有清单点相对于所有物品包的严格比较恰为 $F$。[forced_iff](../LeanSmallProblems/FairAtlasForced.lean) 因而给出哪些比较在每套实现里都成立。给定一套有限市场，个人的有限排序可先用自然数编码。

**同时指定全部预算表。** [tables_iff、normalize](../LeanSmallProblems/FairAtlasTables.lean) 证明，只需存在一组符合以上条件的 $E$，并对每个 $X,j,T$ 满足以下两条。

* 每种少于 $p^X_j(T)$ 件的删除都留下某个 $i\in T$ 在 $E$ 中严格想要的剩余包。
* 至少一种至多 $p^X_j(T)$ 件的删除，留下的包对 $T$ 中任何人都没有强制严格比较。

正向用同一套实现同时取到所有表。反向只收集低于真实需求时留下的严格嫉妒。不能分别选一套实现后把表拼起来。

## 多个严格比较能否合在一起

固定已可实现的 $P,w,E$。对一批新增严格比较，[local_iff、bounded_iff](../LeanSmallProblems/FairAtlasLocal.lean) 证明，只须考察每人至多一条、所要求的包两两不交的子批次，看每个子批次能否和原要求共同实现。若新增包均非空，任一不相容性都能由至多 $\min(n,m)$ 条新增比较见证。原因是条件 4 每次只调用这样的一批新要求，其余均出自原条件。

这带来一个不依赖件数的极值结论。固定任意观察者 $h$，收集关于他单独可实现的所有严格比较。同一子批次至多读其中一条，所以这些比较可同时加入。再取强制比较最少的实现。因为强制关系只沿同一人的比较传递，其他人仍是最少。[extreme、budget_extreme](../LeanSmallProblems/FairAtlasExtreme.lean) 证明，存在**同一套偏好** $v$，对每套满足原要求的偏好 $u$、每个 $X\in P$、每个目标 $j$ 都有

$$
p^{X,u}_j(\{h\})\le p^{X,v}_j(\{h\}),\qquad
h\notin T\Longrightarrow p^{X,v}_j(T)\le p^{X,u}_j(T).
$$

未断言含 $h$ 的多人组也能同时最大化。这里允许在保持前沿、排序和原要求的条件下调整偏好。

## 任意 n、m、k 的反例判据

[failure_iff、universal_iff](../LeanSmallProblems/FairAtlasFailure.lean) 适用于任意正人数、非负物品数和非负删除预算。统一 EFk 与全局 PO 的普遍保证失败，当且仅当能选出清单 $P$ 和清单上小于 $2^m$ 的非负整数序分数，给每个清单点指定一个超过 $k$ 件的目标，对它的每一种恰删 $k$ 件的方式指定一位仍嫉妒的观察者，把相应比较作为 $E$ 后满足上述四条条件。观察者可随删除集变化。只看恰删 $k$ 件足够，因为较小删除集可补到 $k$ 件。一般检查族也可逐点选择失败检查。

判据的相关数据都是有限的，清单外函数值可以忽略。它给出精确的组合条件，未给出多项式复杂度保证或 $B_k(n)$ 的闭式。一般 $n+10,k=5$ 仍开放。对每份全员非空的失败 PO 分配选一项失败检查。如果全员非空的公平解不存在且 $m\ge n$，整族检查不可能同时实现上述严格改善，否则改善后的 PO 分配也是某个起点，它无法严格超过自己。在 $1\le k, m\le n+2k$ 的范围，任意两个检查却都可同时改善。因此这样的障碍至少涉及三个起点。目前尚未把本问题的两两结论推到整族。相同效用向量的其他分配也可能改变删除表，这里只用了必要方向。


## 验证范围

Lean e656bfe、e07e0db 合并至 c53edfd，16 个 FairAtlas 模块。全仓 lake build 通过，既有 Erdos677.lean 第 64 行仍有 sorry 警告。专题无占位证明。[CheckAtlas](../scripts/fair/CheckAtlas.lean) 54 项和 [CheckScene](../scripts/fair/CheckScene.lean) 76 项仅标准公理或无公理。用 Lean LSP MCP 的 lean_diagnostic_messages 和 lean_verify 抽查。未枚举，未独立复核或重新查重。
