# 任意物品数下的换包等式、阻挡集合与等号结构

[上一阶段](fair-retain.md) · [指定组与共同需求](fair-domain.md) · [原题系数域](fair-affine.md) · [主定理](../LeanSmallProblems/FairBalanceMain.lean)

仍用有限市场、真包含下效用严格递增、允许不可比的包并列、每个目标包一个共同删除集、完整分配和全局 PO 的原模型。以下计数不固定 $m$ 与 $n,k$ 的关系。记 $W$ 为旧的可行分配，人人非空，$\mathrm{Free}(W)$ 有 $r$ 件物品。$X$ 是任何不降低全体所得的可行分配，两者均可不完整。不要求 $W$ 是前沿点。

## 群体公式

写 $X(S)=\bigcup_{j\in S}X_j$，定义
$$
E(X,S)=|X(S)|-|S|,\qquad
C=E(W,D^c)+E(X,(D\cup T)\setminus S)+|\mathrm{Free}(X)|.
$$
设 $D,T$ 不交，$S\subseteq D\cup T$。将 $D$ 中的人退回旧包，给 $T$ 中的人指定新包 $P$，其余保留 $X$，若拼成可行分配 $Y$，则 [Plan.reserve](../LeanSmallProblems/FairBalancePlan.lean) 给出
$$
|\mathrm{Free}(Y)|+m+|S|+|P(T)|= |X(S)|+r+n+|T|+C.
$$
用 $W,X,Y$ 三份分配各数一次总件数即可。$C$ 三项非负。取 $S=\{i\},T=\{q\}$，设 $X_i$ 统一删除失败，$A\subseteq X_i$ 满足 $|A|=|X_i|-k$，且 $u_q(A)>u_q(X_q)$。将 $A$ 给 $q$。$q\ne i$，$i\in D$，剩余包大小消掉，得
$$
\boxed{|\mathrm{Free}(Y)|+m=n+k+r+C.}
$$
因此若 $W$ 是第 $r$ 层前沿点，必须有 $n+k+C<m$。若 $X$ 还是在某组人上优先的 PO 点，且更换保住了该组每人的实际效用，则 $Y$ 必用光全部物品，$q$ 必在优先组外。否则进而可严格改善某个优先者。见 [Plan.panel 和 panel_cut](../LeanSmallProblems/FairBalancePanel.lean)。

## 哪些物品阻挡了哪位需求者

指定目标 $i$，从他出发，若 $W_j$ 与 $X_l$ 有共同物品就可以从 $j$ 到 $l$。沿所有方向正确的边前进，但不进入 $T$ 中的人，最小可达集记为 $D_T$。定义
$$
P_T=X_i\cap W(D_T).
$$
指定 $q$ 要拿上述 $A$，其余每人可以任选自己的旧包或 $X$ 包。此问题可行当且仅当 $A\cap P_{\{q\}}=\varnothing$。理由是 $i$ 必须退回旧包，继而 $D_{\{q\}}$ 中的人也全部被迫退回，反向恰只退回这些人。见 [gate_iff、bypass](../LeanSmallProblems/FairBalanceGate.lean)。$P_{\{q\}}\subseteq P_\varnothing$ 且与 $W_q$ 不交。以下单次成功的计算都可取 $D=D_{\{q\}}$。这是对指定两套包选择的充要判据，更自由的重组仍有额外可能。

令 $D=D_\varnothing$，$P=P_\varnothing$。记 $J$ 为那些至少在一对实际需求 $q,A$ 中属于 $A\cap P_{\{q\}}$ 的物品。令
$$
\delta=E(W,D^c)+(|W(D)\setminus X_i|+1-|D|)+|P\setminus J|.
$$
中项非负，因为每个非起点要接收至少一件组内旧包物品，且各人接收不同物品。[traced_count 和 Blocked.threshold](../LeanSmallProblems/FairBalanceWall.lean) 给出
$$
m+1=n+r+|J|+\delta,\qquad
\text{全部实际需求都受阻}\ \Longrightarrow\ m\ge n+k+r+\delta.
$$
推导只需看 $|J|\le k$ 的话删掉 $J$ 再补足 $k$ 件，就必有一份实际需求避开 $J$。

## 把供给代回

[Retain.supply、improve、sharp](../LeanSmallProblems/FairBalanceMain.lean)。若不能完成一次保住 $W$、给某位实际需求者其想要的剩余包且至少空出 $h$ 件的换包，则全受阻，或存在不受阻的需求且**每一份**不受阻需求满足
$$
n+k+r+C<m+h.
$$
写 $m\le an+bk$ 时，第一支要求 $(a-1)n+(b-1)k\ge r+\delta$，第二支要求 $(a-1)n+(b-1)k>r+C-h$。这里的 $b$ 即旧文系数 $c$。实数系数对总和取整一次。一般的物品数充分条件是 $m<n+k+r$ 时每个失败目标都能完成一次换包且至少余 $n+k+r-m$ 件。无需逐个检查系数。

特别地 $m\le n+2k,r=k,h=1$，若不能完成上述换包，则 $m=n+2k$，并有下列两种可能。

* 全部受阻。$\delta=0$，组外旧包全是单件，$|P|=k+1$。非起点各恰收一件组内旧包物品，组内其他旧物品全进 $X_i$。这些转移在非起点上无环。否则取环内点集，首次进入时有一条环外边，违反唯一性。对每件 $a\in P$，剩余包 $(X_i\setminus P)\cup\{a\}$ 都有一位严格想要它的人 $q$，且 $a$ 落在 $P_{\{q\}}$，因而不属于 $W_q$。见 [tree_iff 和 no_cycle](../LeanSmallProblems/FairBalanceTree.lean)。
* 存在不受阻的需求。对每一份这样的需求，$C=0$，$X$ 完整，$D_{\{q\}}$ 外的旧包和 $D_{\{q\}}\setminus\{i\}$ 内的新包全是单件，$W_q,X_q$ 也都各一件。

这两个条件不能单凭一次失败导出矛盾。若一人把一批 $k+1$ 件指定物品视为不可替代，另一人严格想要其中每个单件胜过所有批外物品，就可让第一人取得整批、第二人取得其余 $k+1$ 件。按是否持齐整批、是否持有任一件分别给两人最高优先级，随后按件数排序。所得分配是 PO。旧分配仅把第二人缩到一件，留空 $k$ 件。第一人的实际失败完全受阻，因任何换包都会使他跌破旧效用。这个市场依旧可有公平 PO，例如两人各拿 $k+1$ 件、各含至少一件批内物品。第一人不可能在第二人保住优先级时集齐整批，第二人的优先级也已满足，故该分配 PO。两人都可以留下批外的一件作比较。

## 复盘和核验

上轮预期利用 $d=k$ 时用量等号。实际得到了两种等号限制及适用任意 $m$ 的精确式，没有消去所有临界分配。公式中的 $C,\delta$ 来自相应的换包，未将不同见证的最值相加。不能把上述充分条件直接说成原问题的可行域。[真实阈值的双向表达式](fair-affine.md)仍含未知首次失败数。

检查了三种思路。单次换包的等号可以真实出现。把门槛退到高空余层虽可保住其他人的实际效用，但失败主人只保住共同下限，难以拼成原分配的帕累托改善。另从整个效用前沿选择临界向量，尝试通过有限标号和组内优先性，迫使每个失败主人都能在同一组下限出现，并令每一行每一人的包都不可再削小后仍严格过线。这个目标有望同时约束不同失败主人的行，故优先验证。

Lean 369410f。公平分配 271 个入口构建与联合导入通过，[新增 49 项](../scripts/fair/CheckBalance.lean)与 1000 项回归公理检查通过，Lean MCP 抽查 Revert.balance、Blocked.saturated 和 sharp 仅用标准公理。未作枚举或无关全仓构建。独立 AI 复核、人工核对、存档待进行。
