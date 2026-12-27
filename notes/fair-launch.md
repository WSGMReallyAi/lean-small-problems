# 同一组效用下限下的物品用量差与失败主人

[原问题](https://arxiv.org/abs/2607.23367v1) · [跨层共同权重](fair-stock.md) · [指定组的全局选点](fair-face.md) · [联合结论](../LeanSmallProblems/FairLaunchFinal.lean) · [公理检查](../scripts/fair/CheckLaunch.lean)

## 条件和结论

人数 $n$ 和物品数 $m$ 有限，$n\ge1$，统一删除预算 $k\ge1$。估值取值于线性序，只要求随真包含严格增加，允许不可比的包同价。目标为同一份完整分配同时全局 PO 和统一 EFk。对每个目标包在比较时允许删除至多 $k$ 件，所有观察者共用删除集。PO 与全部可行分配比较。

反设无解。存在一组个人下限 $h_j$，每人都严格高于空包。在任一达标完整 PO 中，任选一名失败主人 $i$，可重分使他保住 $h_i$，其余人保住该 PO 中的实际所得，并空出至少 $k$ 件。称此性质为可恢复。下限由包代表，代表包无须互不相交。

**组用量差定理**　固定上述同一组 $h_j$。任选非空 $S\subseteq I$，$t=|S|$，任选 $t\le r\le k$。存在更高或相等的个人下限 $f_j$，组外 $f_j=h_j$。以下各项同时成立。记 $C(E)$ 为所有人保住 $h_j$ 且 $E$ 内每人严格超过 $f_j$ 所需的最少总件数，$E\subseteq S$。每次求最少都必须能同时分给这些人。

1. 存在整数 $s$ 满足 $r-t\le s<r$，$C(S)=m-s$。只要求全员达到 $f_j$ 时的最大空余介于 $r$ 和 $s+t$ 之间。
2. 对任意真子集 $E\subsetneq S$，$C(E)\le m-k$。取任意 $i\in S\setminus E$，有一份全局 PO $X^i$，所有人达到 $f_j$，全组严格超过 $f_j$，且 $i$ 失败。支付 $E$ 的见证可让所有 $j\ne i$ 保住 $u_j(X^i_j)$，包括组外人。放宽 $i$ 时承诺保住的是 $h_i$。若 $s+1<k$，则 $f_i>h_i$，恢复后 $i$ 必然低于 $f_i$。
3. 让所有达到 $h$ 且组内严格过线的完整 PO 自由变化。能出现的失败主人恰为 $S$。全体要求均能由同一个部分分配满足的任意索引族，其成员组有公共的人。该人可取延拓为 PO 后的任一失败主人。这里没有说同一份 PO 的所有组员都失败。

取 $r=t$ 后，$C(S)-C(E)\ge k-t+1$。用 $m\le an+bk$ 得 $C(E)\le\lfloor an+(b-1)k\rfloor$，右侧控制真子组。整组下界仍为 $m-t+1$，不能把 $m$ 的上界直接代入下界。在 $m=n+2k$，两人组必须至少用 $n+2k-1$ 件，放宽任一人后至多 $n+k$ 件即可。保留基本下限时，组外人仍被计费。此为反例的必要条件，未排除 $(1,2)$ 的所有反例。

对应 [group_rise](../LeanSmallProblems/FairLaunchSelect.lean)、[shadow](../LeanSmallProblems/FairLaunchLow.lean)、[Jump.cost](../LeanSmallProblems/FairLaunchCost.lean)、[Jump.drop](../LeanSmallProblems/FairLaunchBill.lean)、[Jump.possible、Jump.common](../LeanSmallProblems/FairLaunchMeet.lean) 与 [Jump.band](../LeanSmallProblems/FairLaunchBand.lean)。[all_jumps](../LeanSmallProblems/FairLaunchFinal.lean) 允许各人预算 $K_i$、可恢复件数 $r_i^0$ 不同，$1\le r_i^0\le K_i$，改用 $r\le\min_i r_i^0$ 和 $C(E)\le m-r_i^0$。若 $m\le n+k+d$ 且 $d\ge1$，[uniform_jumps](../LeanSmallProblems/FairLaunchFinal.lean) 同时保留[以前的物品池限制](fair-face.md)及全部组的共同权重结论。保证两类结论的 $h$ 相同，未要求其余各层下限或分配相同。

## 选点与三类物品池

以 $h$ 为准，在空余至少 $r$ 件的部分分配中，只对 $S$ 计入费用。给第 $j$ 人包 $A$ 的费用取 $w_j L^{|\{B:u_j(B)>u_j(A)\}|}$，$L>n$ 且 $L>1$。先取总费用最低的 $W$。从空余中给组内每人一件，延拓到完整全局 PO $X$。若失败主人权重为零，恢复到至少 $r$ 件空余后，所有正权者相较于 $W$ 都严格提升，矛盾。每种标号条件是有限个闭集的并，故由 [Scarf.common](../LeanSmallProblems/FairScarfLimit.lean) 可选共同权重和每个 $i\in S$ 各一对 $W^i,X^i$。正权者恰为 $S$。

组内取 $f_j=\min_{i\in S} u_j(W^i_j)$。若某个有 $r$ 件空余的分配使全组严格过线，其每人的费用至多为共同最小总费用的 $1/L$，相加即矛盾。反过来 $W^i$ 可把 $t$ 件分给全组，故 $s\ge r-t$。若组外失败，恢复后全组仍严格过线，矛盾。这也解释了 [Centre](../LeanSmallProblems/FairLaunchFamily.lean) 的判据。若一份可行分配能一并满足若干组各自的要求，而每组要求均不能与指定的空余数共存，则每一位能恢复该空余数的失败主人都在该组内。无需假设组之间独立或用量函数次模。

固定第 $i$ 行，$A\subseteq X^i_i$，$|A|+K_i=|X^i_i|$，$u_q(A)>u_q(X^i_q)$。令 $Y$ 为这行的恢复分配。对下面三个物品池中的任意一个 $P$，都有同一条限制
$$
B\subseteq P,\quad u_i(B)>f_i\quad\Longrightarrow\quad |P|-|B|\le s.
$$
三种 $P$ 分别为 $X^i_i$、$(X^i_q\cup X^i_i)\setminus A$ 和 $Y_i\cup\mathrm{Free}(Y)$。第二种先把 $A$ 给 $q$，腾出 $K_i+|X^i_q|$ 件，其余人照旧。第三种保持 $Y$ 的其他支付。见 [Jump.block、Jump.claim、Jump.reserve](../LeanSmallProblems/FairLaunchProtect.lean)。[Leaves.refill](../LeanSmallProblems/FairLaunchRefill.lean) 允许一组人同时拿互不相交的替代包，保留释放物品的身份。

另有不指定 $h$ 的版本。沿用[跨空余层费用](fair-stock.md)，在余 $r$ 件的最低费用点，选一名个人费用最高者 $j$，要求向全局 PO 延拓时至少严格改善 $j$。原来严格过线的名单至多能留出 $r$ 件，加入 $j$ 后恰为 $r-1$ 件。按包含极小缩小名单得 $T$，去掉其中任意一人恰好恢复至 $r$ 件。若 $n\le r\le\min K_i$，可使所有行共用 $T$，见 [Lead.values](../LeanSmallProblems/FairLaunchPivot.lean)、[critical_list](../LeanSmallProblems/FairLaunchCritical.lean)、[menu_all](../LeanSmallProblems/FairLaunchMenu.lean)。不同于上面的 $C(E)$，这一步连被去掉的人也必须保住中间下限。

## 对齐、查重与核验

* 上一步的路径总量估计在同一物品被多行使用时失效。本次改在同一个效用下限上研究每组的独立释放和共同支付。只取最终 PO 的坐标最小值时，[原有指定组估计](fair-face.md)加可恢复性也能给出类似用量差。本次另外保留了全组严格提升前、空余至少 $r$ 件的部分支付，把它和所有可能的失败主人及三类物品池联系起来。未扩大无条件数值范围。
* 从这个必要条件推到原目标，需要在某个组中同时重配，使组内严格过线仍留 $r$ 件，或排除一种必要的行结构。只知道各人便宜的选择不够，所有便宜包可能都需要同一件物品。计划改用实际需求触发的换包检验，核对换入包与被替代包的交集。另一条独立路线从先保证某人胜过所有至多 $m-n-k+1$ 件的包开始，此时该人至少用去 $m-n-k+2$ 件，余下每人非空使其余包至多 $k$ 件，可聚焦这一目标包。关键困难是给其他人保护时不能事先固定 PO 延拓后的包。
* 补查多组分配、带颜色的 KKM 及联合匹配。按 [McGinnis v2，定理 1.3 所引 Soberón 定理](https://arxiv.org/abs/2409.03026v2)，若有 $t$ 种独立的发放规则，每种都给出 $t-1$ 维单纯形的完整 KKM 覆盖，可以取一组权重，给每位失败主人匹配一种不同规则。这里每种规则若都要求给正权者严格提升、保持其余人，组用量证明中的覆盖检查仍成立。只得到某个排列，不能自行指定哪位主人与哪种规则配对，当前 Lean 仅用单个覆盖。[Aharoni 等 v2](https://arxiv.org/abs/2011.01053v2) 的分数平衡超图匹配结果需要分部结构，文首的三部例子也说明平衡的总次数未必能分解成完整匹配。没有据此断言原创性。

Lean 82ea118，276 个公平分配入口构建与联合导入通过，67 项新增公理检查和 1438 项回归仅用标准公理。Lean MCP 用 lean_diagnostic_messages、lean_verify 等核对 group_rise、uniform_jumps 等。未做全仓构建、独立 AI 复核、人工核对或存档。
