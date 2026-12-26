# 同一组下限下的联合可行域与共同 Hall 判据

[问题与模型](fair-ceiling.md) · [此前的最大空余](fair-space.md) · [Hall 判据](../LeanSmallProblems/FairDomainHall.lean) · [缺口](../LeanSmallProblems/FairDomainDefect.lean) · [联合可行域](../LeanSmallProblems/FairDomainJoint.lean) · [原问题](../LeanSmallProblems/FairDomainVector.lean)

## 同一选择要通过所有子群检查

$I,G$ 为有限人群、物品集，$m=|G|$。固定必须保留不用的物品集 $Z$，以及每人关于自己包的任意条件 $C_i(A)$。它可以非单调，也可以依赖预先固定的整份参照分配。把一个人允许的包按件数分开。对件数 $d_i$，列出包含极大的 $P_i\subseteq G\setminus Z$，要求 $|P_i|\ge d_i$ 且其中每个 $d_i$ 件子包都通过 $C_i$。所有允许的包都在这样的集合内，因为可从包本身扩张到极大。

**Domain.fits_iff 与 exact_iff**　能给每人不相交的合格包，留下 $Z$ 且总共至少空余 $s$ 件，当且仅当能给每人选定一项 $(d_i,P_i)$，使
$$
\sum_{i\in I} d_i+s\le m,\qquad
\forall B\subseteq I,\quad
\sum_{i\in B}d_i\le\left|\bigcup_{i\in B}P_i\right|.
$$
要求恰好空余 $s$ 时，把第一条改为等式。$s$ **包含** $Z$。必要性用每份包所在的极大集合。充分性用每人 $d_i$ 个位置的 Hall 匹配。所有 $B$ 必须使用同一选择。允许不同的 $B$ 各自换一组参数会丢失需求之间的冲突。极端情形 $P_i$ 可能只有 $d_i$ 件，定理不给出多项式时间界。

**Domain.defect_iff**　只保留个人条件、避开 $Z$ 和总件数限制，暂时允许物品重复占用。以
$$
\Delta(X)=\sum_i|X_i|-\left|\bigcup_iX_i\right|
$$
计重复次数。能把它压到 $t$ 以内，当且仅当存在同一选择使总件数合格且每条 Hall 不等式右侧加 $t$ 后成立。因而在两边都有候选时，最少重复次数等于所有选择中最小的最大 Hall 缺口。必要性用任一子群的重复不超过总重复。充分性在每个 $P_i$ 里加入同一批 $t$ 个虚位置，匹配后删掉虚位置，再在各自的 $P_i$ 里补足。总共至多补 $t$ 件。零缺口就是可行。

## 指定人群、指定严格提升名单和计数

固定 $f_i=u_i(F_i)$。$S$ 需要达标，其余人拿空包。若要所有人达标而只考察某群人，取 $S=I$，另用 $D$ 指定观察范围。$T$ 为要求严格超标的名单，$Z$ 为要保留的物品。记

* $L(S,T;Z)$ 为给 $S$ 达标、给 $T\subseteq S$ 严格超标且留下 $Z$ 时的最大空余件数。
* $H(S,D;Z,s)$ 为给 $S$ 达标、留下 $Z$ 和至少 $s$ 件总空余时，$S\cap D$ 中最多能同时严格超标的人数。

不可行时极值未定义，在 Lean 中极值谓词自带达到性。取 $S=D=I$、$T=Z=\varnothing$、$s=0$ 得到原来的两个极值。两者未必由同一份分配达到。

[Domain.joint_iff、floor_iff](../LeanSmallProblems/FairDomainJoint.lean) 同时支持附加的 $C_i$。要严格超标人数恰为 $h$、空余恰为 $s$，选一个大小为 $h$ 的 $T\subseteq S\cap D$，对观察范围内每人写入「严格超标当且仅当在 $T$ 中」，再用上面的同一选择和等式。两个指标只要求下界时，只强制 $T$ 中的人严格超标，改用总件数不等式。无附加条件时，[Height.formula](../LeanSmallProblems/FairDomainLevels.lean) 给出
$$
H(S,D;Z,s)\ge h
\quad\Longleftrightarrow\quad
\exists T\subseteq S\cap D,\quad |T|=h,\quad L(S,T;Z)\text{ 存在且 }\ge s.
$$

[严格递增时的比较](../LeanSmallProblems/FairDomainTrade.lean)　同一 $S,Z$ 且极值存在时，
$$
L(S,T;Z)\le L(S,E;Z)+|E\setminus T|.
$$
给新增名单上每个人一件未保护的空余物品就能使其严格超标。若 $|Z|\le s\le r$ 且 $H(s)<|S\cap D|$，则 $H(r)+r\le H(s)+s$。此时达到 $H(s)$ 的分配恰好余 $s$ 件，否则可再提升一人。没有假设次模性，也没有对带任意附加条件的分配使用加物品操作。

## 换包、实际嫉妒与统一删除

* [Domain.replace_iff](../LeanSmallProblems/FairDomainExchange.lean)　要指定一组人 $B$ 各拿固定的合格包，先检查这些包相互不交且避开 $Z$。记它们的并为 $R$。指定成功且仍余至少 $s$ 的充要条件是，去掉 $B$ 后给 $S\setminus B,T\setminus B$ 付款，同时留下 $Z\cup R$ 和至少 $s+|R|$ 件总空余。若去掉 $B$ 使最大空余增加超过 $|R|$，则这些新包的并一定碰到每份去掉 $B$ 后最大空余分配所用的物品（L.barrier）。
* [Domain.gap](../LeanSmallProblems/FairDomainGroup.lean)　从达到 $L(S,T;Z)$ 的分配出发，要求严格名单扩大到 $U\supseteq T$，只让 $B$ 中的人用旧包与未保护空余重组，组外已满足新要求。若重组可行，组内新包总件数至少是旧包总件数加 $L(S,T;Z)-L(S,U;Z)$。若总件数不增，两层的最大空余相等。
* [Domain.local_cut 与 claims_iff](../LeanSmallProblems/FairDomainLocal.lean)　组外包固定时，只需在组内原物品和未保护空余上做一次共同 Hall 检查。可以要求每个参与者 $q$ 的新包来自某份参照分配 $Y$ 上指定范围内某个目标 $j$，是删去 $K_j$ 件后的剩余包 $A$，并且 $u_q(A)>u_q(Y_q)$。参照 $Y$ 可与被重组的分配不同。失败当且仅当每项总件数合格的共同选择都有某个违反 Hall 的子群。
* [Domain.actual_iff、frontier_cuts、original_iff](../LeanSmallProblems/FairDomainVector.lean)　固定一整组效用 $v_i=u_i(V_i)$。要选择实际效用恰为 $v_i$ 的包，给目标 $j$ 的个人条件加入
$$
u_j(B)=v_j,\qquad
\exists A\subseteq B,\quad |A|\le K_j,\quad
\forall i\in O_j,\quad u_i(B\setminus A)\le v_i.
$$
同一目标所有观察者共用一次删除。与严格名单和空余联合使用时仍是上述判据。要再检查 PO，逐个 $i$ 检查以 $v$ 为下限、指定 $i$ 严格超标、**去掉公平和其他附加限制** 的可行性，要求每次都不可行。也就是每次每项总件数合格的选择都有缺口。取所有人观察、统一预算 $k$、总件数等于 $m$，就得到原问题的等价形式。代表 $V_i$ 可以相交，正向匹配保证了效用向量确实可达到。

以上把共同需求和原问题化成了同一类检验，但仍要找到同一组效用、件数与候选集。未证明 $m\le n+2k$ 就一定能通过检查。

## 核验

[84 项公理检查](../scripts/fair/CheckDomain.lean)。新增证明均写在 FairDomain 系列，未调用数值枚举。
代码 e11bfaa，公平分配 268 个入口构建、联合导入、84 项新增及 796 项既有公理检查通过，Lean MCP 核验 defect_iff、claims_iff、original_iff 仅使用标准公理。未做无关全仓构建，独立 AI 复核和人工核对待进行，未存档。
