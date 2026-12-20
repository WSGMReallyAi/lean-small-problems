# 个人认可集合、公平分配的反例上界与局部帕累托检验

[问题与定义](fair-source.md) · [首次失败件数与极限](fair-join.md) · [四人构造](fair-shared.md) · [全体认可模型](fair-pool.md) · [公理复验](../scripts/fair/CheckAccess.lean)

**后续进展**　[任意多对共用一件](fair-reserve.md) 改变组内偏好后，将一般问题的首次失败上界降至 $g(4k+3)+1+(n\bmod 2)(3k+1)$，其中 $g=\lfloor n/2\rfloor$。人均极限上界为 $2k+3/2$。下文保留原构造的结果。

## 一般问题的上界

固定正整数 $k$。对每个有限人数 $n\ge2$，记 $g=\lfloor n/2\rfloor$，$e=n\bmod 2$。令 $B_k(n)$ 为严格递增效用下，统一 EFk 与帕累托最优（PO）首次不能普遍保证的物品数。证明了

$$
 B_k(n)\ \le\ U_k(n)
 =g(4k+3)+\left\lfloor\frac{2kg}{4k+1}\right\rfloor+1+e(3k+1).
$$

对每个 $m\ge U_k(n)$，都存在归一化、自然数值、严格递增、边际收益递减的效用组，连**普通 EFk** 与 PO 也无法同时实现。普通 EFk 允许不同观察者对同一个包删不同的物品。要求分配完整，PO 比较允许不完整分配。见 [Ordinary.label_counterexample 与 label_upper](../LeanSmallProblems/FairLabelUpper.lean)。两人时恢复 $4k+4$，即最大保证件数 $4k+3$。一般人数的最大保证件数只得到上界 $U_k(n)-1$。

新上界对每个 $n$ 都不高于原先拼接四人反例的上界。原式中对应的额外件数为 $\lceil g/2\rceil$。例如 $k=1,n=14$，原上界 53 件，新上界 52 件。取 7 组，每组 7 件专属品，另有 3 件共用品，分别由 3、2、2 组认可。按下文公式 $H=1$，容量仅为 2，容不下全部 3 件。若只有 2 件共用品，每种个人认可方式都能在这个模型里实现统一 EF1 与 PO。

固定 $k$，已有极限 $\rho_k=\lim_{n\to\infty} B_k(n)/n=\inf_{n\ge2} B_k(n)/n$。这次得到

$$
 \rho_k\le 2k+\frac32+\frac{k}{4k+1}
 =2k+\frac74-\frac1{16k+4}.
$$

对每个正预算都严格改善。$k=1$ 时从 $3.75$ 降到 $3.70$。证明对所有正整数 $g$ 用 $\rho_k\le B_k(2g)/(2g)$，清分母后左边为固定系数乘 $g$，右边至多 $4k+1$。故该系数非正。见 [label_savings、density_labels、density_improves](../LeanSmallProblems/FairLabelDensity.lean)。这仍是有限市场的极限。没有确定 $\rho_k$ 的精确值，也没有推得无穷市场的分配。

## 生成反例的两人组模型

固定任意正整数 $g,k,s$。每组两人，专属品 $N=4k+3$ 件，组间互不相交。其余物品组成 $C$，$|C|=s$。每件物品只分给一个人。每人可独立指定任意 $E_i\subseteq C$，包括空集。即使无人认可一件物品，仍需把它分完。沿用[等级表](fair-pool.md#偏好与实现)，仅将第 3 级的条件改为拥有本人的完整标记块和至少一件 $E_i$ 中的物品。先按等级比较，再依次比较本组专属品件数和总件数。[FairAccessRank](../LeanSmallProblems/FairAccessRank.lean) 证明严格递增和单件、全体认可两种特化。反例转成自然数值且边际收益递减的效用时，另用已有的等序表示定理。

用 $\ell$ 表示实际允许的删除数，区分于构造参数 $k$。每个被比较的包对任意至多 $b$ 名观察者共用一个删除集，删除集可依赖该包和观察者集合。$b=1$ 是普通删除，$b\ge2g$ 是全体统一删除。

### 给定全部认可集合

任意 $b,\ell\ge1$，按下列顺序判定是否有公平且 PO 的完整分配。必要性只需单人观察，充分性给出全体共用的删除。见 [Supply.personal_iff](../LeanSmallProblems/FairAccessRange.lean)。

1. 有人不认可任何一件，则可做到零删除。把该人置于第 2 级，同组另一人达到第 4 级并接收全部共用品。其他组只分本组专属品。[构造与 PO](../LeanSmallProblems/FairAccessEmpty.lean)
2. 某一组两人能分别选出互不相同的认可物品，则一件删除已足够。将全部共用品给这一组，确保两人各有一件认可物品。从全体认可的构造缩小认可集合，原分配每人的自身评价不变，任何挑战包的评价只会降低。这也保住统一删除。[Supply.transfer、matched](../LeanSmallProblems/FairAccessPair.lean)
3. 剩下的情形必然是每组两人都只认可同一件。设 $c_x$ 为指定 $x$ 的组数，令
   $$H=\sum_{x\in C}(c_x-2)_+.$$
   若 $s\le2kH$，则零删除可行。否则最小预算恰为 $k+1$。下界排除普通 EFk，充分性把共用品全部给一位认可其中一件的人。[单件指定判据](../LeanSmallProblems/FairLabelRange.lean) · [较高预算的构造](../LeanSmallProblems/FairAccessPair.lean)

第二种情形下零删除的完整判据仍待证明。已知其最小预算为 0 或 1。[全体认可](fair-pool.md) 的奇偶公式仍适用于其原范围。

### 为什么每件要先扣掉两组

把某组两人的总件数记为 $m_j$。在第 3 种情形下，假设普通 EFk 与 PO 成立。固定指定同一件 $x$ 的所有组。

- 若有组持有超过 $N$ 件，必须有同类的某一组 $a$ 持有 $x$。否则可让超额组取回本组专属品和 $x$，其他人保住自己在意的物品后按件数补足，产生改善。
- 持有组满足 $m_a\le N$，放弃 $x$ 后能用至多 $\min(N,m_a+2k)$ 件本组专属品实现改善。小包情形需要额外证明。若持有人至多有 $k+1$ 件，其等级为零，可用等量专属品替换。否则当 $m_a<2k+3$ 时，同伴至多有 $k$ 件，能为持有人另取 $2k+2$ 件使其达到第 4 级。[释放成本](../LeanSmallProblems/FairLabelCost.lean)
- 与任何同类的另一组 $j$ 联合重排得到 $m_a+m_j\le2N$ 和 $m_j\le N+2k$。[交换界](../LeanSmallProblems/FairLabelLimit.lean) 因此有超额的类别中，先取持有组和一个超额组，合计不超过两组基数。其余每组至多多容纳 $2k$ 件。没有超额的类别也满足同一上界。

按类别求和得到 $gN+s\le gN+2kH$。[Supply.label_bound](../LeanSmallProblems/FairLabelBound.lean) 不要求专属品留在本组，也不限定挑战分配的转移路线。

反向构造取 $T=\{x:c_x\ge3\}$。对每个 $x\in T$ 选一个代表组，它保留两块标记物品，拿到 $x$，放出全部 $2k+1$ 件中央物品。其余同类组各可接收至多 $2k$ 件。其他类别只保留专属品。若 $a=\sum_{x\in T}c_x$，待放置的件数为 $s+2k|T|$，总空间为 $2k(a-|T|)$，正好给出 $s\le2kH$。[分配计划](../LeanSmallProblems/FairLabelPlan.lean) 同时处理所有类别。

为证明 PO，按每件物品 2 个单位、每件属于 $T$ 的物品另加 $4k-1$ 个单位计算每组费用。
$$
 2m_j+(4k-1)\,|T\cap(X_{j,+}\cup X_{j,-})|.
$$
[FairLabelPrice](../LeanSmallProblems/FairLabelPrice.lean) 证明弱改善不会降低组费用，费用不变时两人同价。可行分配的总费用不超过初始完整分配的费用，所以不存在严格改善。

### 同时指定所有认可次数与总剩余量

固定 $g,C$。任给非负整数向量 $(c_x)_{x\in C}$，它能由一次指定实现当且仅当 $\sum c_x=g$。为每件物品准备 $c_x$ 个位置，再与所有组建立双射。再要求同时实现公平和 PO 时，正预算下只需额外满足 $\ell>k$ 或 $s\le2kH$。[counts_iff、Supply.vector_iff](../LeanSmallProblems/FairLabelVector.lean) 把向量在 $C$ 外补零。

若只指定 $H$，可行整数恰为
$$
 \max(0,g-2s)\le H\le\max(0,g-2).
$$
任选 $z\in C$，给它 $\min(g,H+2)$ 组，剩余组放到其余物品，每件最多两组。两端和中间的每个整数都能实现。取最小值，再与前面的个人列表分类合并，得到 [Supply.all_lists](../LeanSmallProblems/FairLabelImage.lean)

$$
 \bigl(\forall (E_i),\ \exists\ \text{公平且 PO 的完整分配}\bigr)
 \quad\Longleftrightarrow\quad
 \ell>k\quad\text{或}\quad (4k+1)s\le 2kg .
$$

分配可以依赖认可集合。取 $\ell=k$，首次能构造失败的正整数 $s$ 为 $\lfloor 2kg/(4k+1)\rfloor+1$。这在该偏好族内精确。偶数人数直接使用此构造，奇数人数用[原有加人引理](../LeanSmallProblems/FairOrdinaryBound.lean) 增加一人和 $3k+1$ 件，再用限制引理覆盖更大的件数。

## 一般认可集合的局部 PO 检验

这里不再要求两人一组或采用等级偏好。取任意有限个人、组和物品。个人 $i$ 关心专属集合 $P_i$、认可集合 $E_i$ 和非负整数上限 $q_i$。不同组的专属集合不交，所有专属集合与所有认可集合不交。要求效用严格递增，且保留原包里属于 $P_i$ 的物品、截断认可数与总件数都不下降时，效用不降。记

$$
 d_i(Y)=\min(q_i,|Y_i\cap E_i|).
$$

**联合匹配。** 对任意非负整数需求向量 $a$，能同时给每人恰好 $a_i$ 件认可物品且无冲突，当且仅当对每个个人子集 $S$ 有
$$
 \sum_{i\in S}a_i\le\left|\bigcup_{i\in S}E_i\right|.
$$
[Access.hall_iff](../LeanSmallProblems/FairAccessHall.lean) 按需求复制位置，用 Hall 定理匹配。

**检验定义。** 固定完整分配 $X$。只允许选中的组更改提案 $Y_i$，组外沿用原包。要求提案的专属部分 $Y_i\cap P_i$ 两两不交，$d_i(Y)$ 满足全部 Hall 不等式，每人弱改善。检验要求提案总件数至少是原件数，且相等时没有严格改善。若提案总件数较少，可用余物严格改善。提案只要求上述信息，真正分配时允许对所有人的认可物品重匹配并补齐件数。因此这里限制的是更改提案的组数，最终实物易手可涉及其他组。

**两种最坏情形的紧界。** 这里 $s$ 只需计入被不同组共同认可的物品，$d$ 为每组 $\sum_i\min(q_i,|E_i|)$ 的上界。

- 一般情形检验至多 $s+1$ 组等价于 PO。把每人的 $P_i\cup E_i$ 作为要保留的集合，跨组冲突只可能来自这 $s$ 件物品。反向从匹配和补足得到真实挑战。[Access.efficient_iff](../LeanSmallProblems/FairAccessTest.lean)
- $d\le1$ 时两组足够。给定两套可行需求，若某人需求上升，或能直接增加一个单位，或有一名需求下降者可以与其双向交换一单位。对第一套向量取包含上升者的最小紧集，对第二套取不含此人的最大紧集。利用并集大小的次模性，在前者减后者中找到下降者。每组最多一人改变一个单位，所以可把全局挑战递归分成至多两组的提案。[交换引理](../LeanSmallProblems/FairAccessExchange.lean) · [拆分](../LeanSmallProblems/FairAccessPiece.lean) · [两组检验](../LeanSmallProblems/FairAccessUnit.lean) · [上限截断与一组不足](../LeanSmallProblems/FairAccessWidth.lean)
- $d=2$ 时，任意 $s\ge1$ 都有通过所有至多 $s$ 组检验、但可被帕累托改善的完整无嫉妒分配。每人最多认可一件跨组物品。效用可取归一化、自然数值、严格递增且边际收益递减。因此，即使固定 $d=2$，也不能只靠 $d$ 限制要检验的组数。[Path.sharp](../LeanSmallProblems/FairAccessSharp.lean)

紧例把 $s+1$ 组排成路径，第 $j$ 组两人记为 $L_j,R_j$。组内共用一个标记，$R_j,L_{j+1}$ 共同认可一件连接物品。每人还有个人专属物品。效用为总件数加两项奖励。拥有个人专属品加 4，拿到本组标记或认可的连接物品加 2，唯独末位 $R_s$ 的后一项奖励为 1。初始每人持个人专属品，各标记归右侧成员，各连接物品归后一组左侧成员，另有两件普通物品归首位 $L_0$。把标记改给左侧成员、连接物品改给前一组右侧成员、两件普通物品给末位，只有首位严格改善。反过来，要让总奖励增加，除末位外每个人都须获得第二项奖励。首位必取本组标记，迫使右侧成员取连接物品，依次传到末组。详见 [FairAccessChain](../LeanSmallProblems/FairAccessChain.lean)。取 $s=1$ 并把空认可集合的上限截为零，就给出 $d=1$ 时一组不足的例子。

这个紧例说明局部检验的限制，未排除同一市场存在别的公平且 PO 的分配。上文的一般反例上界独立地来自两人组模型。

## 核验与后续

新增 FairAccess、FairLabel 共 26 个 Lean 模块。两处已有交换引理分离了核心物品唯一性的假设，原接口保留。Lean MCP 使用 lean_diagnostic_messages 和 lean_verify，全仓用 lake build 构建。以下三项独立检查分别覆盖 130、73、120 条声明，依赖均限于 Lean 标准公理或不依赖公理。新增模块无 sorry 和 native_decide。未做计算枚举，未作独立 AI 复核或人工核对，本轮未核查文献优先权。

~~~bash
lake build
lake env lean scripts/fair/CheckAccess.lean
lake env lean scripts/fair/CheckFlow.lean
lake env lean scripts/fair/CheckPool.lean
~~~

下一步可研究成对选出不同物品时零删除的判据，特别是能否将全体认可情形的奇偶条件换成子集容量条件。若目标是继续降低一般上界，固定相同的两人组等级表并任意调整认可集合已达到该族的极限，须进一步改变可选偏好或组结构。任意指定多件认可集合及跨组转移矩阵的联合问题仍开放。
