# 个人门槛与逐件加价的联合阈值

[Teh 的问题](https://arxiv.org/abs/2607.23367v1) · [前一轮单层判据](fair-hot.md) · [一般交换定理](../LeanSmallProblems/FairFeeMixed.lean) · [最优值与系数](../LeanSmallProblems/FairFeeFinal.lean) · [公理检查](../scripts/fair/CheckFee.lean)

有限非空人群 $I$ 和有限物品集 $G$，$n=|I|,m=|G|$，$k$ 为正整数。偏好对真包含严格递增，各人可不同，不可比的包可以并列。结论是同一份完整分配满足全局 PO 和统一 EFk。对每个目标包有一份共用于所有观察者、至多含 $k$ 件的删除集。

## 可直接使用的判据

称包 $A$ 对 $i$ 达标，若存在 $k+1$ 件包 $B$ 使 $u_i(A)\ge u_i(B)$。称 $A$ 对 $i$ 联合可用，若有一份物品互不相交的部分分配，所有人达标且 $i$ 拿到 $A$。以下只测试联合可用的包。

给人指定非负整数 $p_i$，给物品指定非负整数 $w_z$。若每个联合可用且 $|A|\le p_i$ 的包都含有某件 $z$ 满足 $w_z\ge p_i$，则令 $B=\sum_i p_i-\sum_z w_z$，有
$$
\boxed{\quad m<n+k+B+\mathbf 1_{\{B\le k\}}\quad\Longrightarrow\quad
\text{存在统一 EFk 且全局 PO 的完整分配}.\quad}
$$
用所有单独达标包测试也足够。[Tags.joint](../LeanSmallProblems/FairFeeValue.lean) 与 [Joint.test、Joint.affine](../LeanSmallProblems/FairFeeTest.lean)。取交叠层级时，$D_t=\{i:p_i\ge t\}$ 和 $U_t=\{z:w_z\ge t\}$ 分别随 $t$ 递减。上述条件等价于每层 $D_t$ 内至多 $t$ 件的联合可用包都要碰到 $U_t$。此时 $B=\sum_{t\ge1}(|D_t|-|U_t|)$。层与层不能在不满足嵌套时直接相加。若全体同一个正门槛，且 $w$ 只在一个集合上取该门槛，就得到前一轮的全组结论。真子组的单层结论在 $B>k$ 且取等时另有[更强的判据](fair-latch.md)。

### 允许多件合计补足门槛

记 $w(A)=\sum_{z\in A}w_z$，$U=\{z:w_z>0\}$。对非空包定义
$$
v_w(A)=
\begin{cases}
w(A)-1 & |A|=k+1,\ A\subseteq U,\\
|A|+w(A)-1 & |A|=1 \text{ 或 }w(A)=0,\\
|A|+w(A)-2 & \text{其余情形}.
\end{cases}
$$
[$v_w$](../LeanSmallProblems/FairFeeValue.lean) 同时至少是 $|A|-1$ 和各个单件的加价。只需要求 $p_i\le v_w(A)$，就有上面的结论。对此条件有一个 [Hall 充要判别](../LeanSmallProblems/FairFeeHall.lean)。先选一个可能付不足的人 $i$，限制该人可选的达标包还要满足 $v_w(A)<p_i$，其余人可选任意达标包。每人先选件数 $d_j$ 和一个极大的物品池 $P_j$，池中任意 $d_j$ 件都可选且池至少有这么多件。对每套这样的选择，都应存在一组 $T$ 使 $|\bigcup_{j\in T}P_j|<\sum_{j\in T}d_j$。各组测试必须使用同一套池。这个等价只针对费用条件。

对每个 $w$ 固定 $p_i(w)=\min_A v_w(A)$，其中最小值遍及本人联合可用包。如果没有共同达标分配，原题已由 [Ceiling.test](../LeanSmallProblems/FairCeilingTest.lean) 解决，空族最小值在这里约定为零。各人取到最小值时的分配可以不同。定义
$$
B_*=\max_{w\in\mathbb N^G}\Big(\sum_i p_i(w)-\sum_{z\in G}w_z\Big).
$$
非负性来自 $w=0$。最优值可取到，虽然价格无上界。令 $L$ 是一份共同达标分配 $Y$ 的空余件数，取**同一组最优价格**，有
$$
m=n+B_*+L+w(\mathrm{Free}(Y))
  +\sum_i\big(|Y_i|+w(Y_i)-p_i(w)-1\big).
$$
尾项逐一非负。先对每套价格使用相应净值就得到上界，整数性再给出取到性，见 [Best](../LeanSmallProblems/FairFeeBest.lean) 与 [Optimal.loss](../LeanSmallProblems/FairFeeLoss.lean)。这是对每份 $Y$ 都成立的等式，没有把不同分配的最值拼起来。

因此 $m\le an+bk$ 时，可以直接检验
$$
(a-1)n+(b-1)k < B_*+\mathbf1_{\{B_*\le k\}}.
$$
实数上界总共取整一次。这个半平面依赖实例。$m\le n+2k$ 的任何反例都要求 $B_*<m-n-k$，对每套价格同时成立。若固定预算或人数，要从这些结论得到普遍系数，仍须在所有允许偏好上补缺。

## 为什么有严格推进

下面是直接的数学构造，尚未把这族偏好的例子写成 Lean。任选 $t\ge2$ 对人，第 $j$ 对的正整数 $b_j$ 不全相等。取 $n=2t$、$k=\sum b_j$、$m=n+2k$。给每对设置一个专属物品 $z_j$ 和一个专属的 $b_j+1$ 件包 $A_j$。以上物品全不交，另有 $k$ 件普通物品。该对两人都按
$$
u(B)=|B|+(m+1)\mathbf1_{\{z_j\in B\ \text{或}\ A_j\subseteq B\}}
$$
估值。效用严格递增。用普通物品和其他对的一件专属物品即可组成没有加分的 $k+1$ 件包，所以小于等于 $k$ 件的达标包必含专属物品或整份专属包。按对分发单件和大包即可共同达标，两人可互换，故逐人最少用量全是 1。

单层检验如选定 $r\ge1$ 和任意人群 $D$，每个涉及的对都必须命中其专属单件。当 $b_j<r$ 时还必须命中整份专属包，两项要求来自实际可共同达标的分配。因此
$$
r(|D|-|U|)\le r\,|\{j:b_j\ge r\}|<k.
$$
最后一个严格不等号来自各 $b_j$ 不全相等。新检验可让该对两人各计 $p_i=b_j$，其专属单件加价 $b_j$，其余物品不加价。净值为 $2k-k=k$。上述分配恰余 $k$ 件，因此 $B_*=k$。这同时越过旧的逐人最少件数与所有单层命中集判据。例如两对取 $2,3$ 就是 $n=4,k=5,m=14$。这里的严格改进指这几套判据的覆盖范围，没有排除其他解法也能处理这些实例。

## 等号证明要点

1. 假设无解，取共同下限 $F$，全员同时能达到，任何给定其他人已达标后仍可留出的 $k+1$ 件都能支付本人的下限。达到该下限的包都达到了前文的基准。这一步沿用 [Binding](../LeanSmallProblems/FairCeilingTest.lean)。通用版本 [Rule](../LeanSmallProblems/FairFeeRule.lean) 只需对能同时满足该下限的包收费。
2. 记 $S$ 是全部最低门槛者。对任意达标 $W$，仅要求 $S$ 的实际效用不降，其他人保底，先在 $S$ 上取极大再延拓为全局 PO，得 $X$。如果失败主人 $i\notin S$，他的包至多有 $k+1$ 件，否则能腾出一件提高 $S$ 中某人。故恰有 $k+1$ 件，每个单件都有人严格想要。把单件给该人，用他的旧包加其余 $k$ 件支付主人，所得分配仍达标。该人必在 $S$ 外，因而有正门槛。这迫使主人每件物品都有加价。由 $v_w$ 第一种情形，整包费用严格超过 $p_i+1+k$，与[总量](../LeanSmallProblems/FairFeeBudget.lean)矛盾。见 [inside](../LeanSmallProblems/FairFeeInside.lean)。
3. 所以 $i\in S$。任删 $k$ 件，剩余包都被某人实际严格要求，费用至少是 $p_i+1$。总量迫使每一步取等。可以把任意一件放进删除集，因此 $X_i$ 无加价物品且恰有 $k+p_i+1$ 件。实际需求者全部在 $S$。其他人的包恰好花 $p_j+1$，只能是 $p_j+1$ 件不加价的物品或一个加价为 $p_j$ 的单件。见 [shape](../LeanSmallProblems/FairFeeShape.lean) 和 [next](../LeanSmallProblems/FairFeePriority.lean)。这里已经证明了严格不等式部分。
4. 取等时 $m\le n+2k$。把恰好付费且符合上述形状的包称为合规。先只允许一人 $q$ 例外，在所有同时支付下限的分配中对 $S\setminus\{q\}$ 取极大。从主人沿旧包碰到新包的边前进，若能到 $q$，在他之前截断。与前轮一样，截断后拼接使所有加价物品仍被使用，留下 $k+p_q+1$ 件。[exits](../LeanSmallProblems/FairFeeEdge.lean) 计入每个被到达的出口，除掉此前对 $p_q>0$ 的依赖。按[门口计数](../LeanSmallProblems/FairFeeBlank.lean)，可在空余中找到一份实际需求。若让 $q$ 得到它就全部合规。若给别人，因 $p_i\le p_q$，这份需求加上交出的旧包仍留给 $q$ 至少 $k+1$ 件，违反极大性。由此得到全部合规的分配和[恰余 $k$ 件的优先极大点](../LeanSmallProblems/FairFeeOpt.lean)。
5. 若最低门槛为正，在可达组与 $S$ 的并集内求[闭合类](../LeanSmallProblems/FairFeeSink.lean)。每份提议都要符合接收人的费率，还允许从旧包取子包。若闭合类完全在可达组外，则都是 $S$ 中的加价单件，给一人补一件并重新选 PO。这些单件在新行仍由同费率者持有，闭合性和单射性与严格改善冲突。若有组内人，沿[饱和树](../LeanSmallProblems/FairFeeTree.lean)前进，不可能永远有后继。终端的整个旧包进了主人包，从中可取 $p_i+1$ 件得到严格提议，仍矛盾。
6. 若最低门槛为零，在所有能让 $S$ 各得未加价单件、其他人保持下限的分配里对 $S$ 取极大。重新选 PO，主人拿到 $k+1$ 件，$S$ 中其他人拿到未加价单件。匹配的[交替路端点](../LeanSmallProblems/FairFeeEndpoint.lean)可以限定在未加价物品中。若要从组外人处取回端点，只需这个人至少有两件。若他只有一件，它就带加价，故不可能。沿路径轮换并补偿该人后，能在主人包内留出一件供所有 $S$ 比较都不嫉妒的物品，矛盾。见 [survivor](../LeanSmallProblems/FairFeeZero.lean) 与 [Rule.solve](../LeanSmallProblems/FairFeeMixed.lean)。

## 对齐、方向与核验

* 以前的全组命中集只看一个尺度。现已在同一最优值下兼容所有个人门槛和逐件加价，取等分支包括零门槛，允许多人、多件共同计费。上述构造显示某些旧判据留下的实例现在得到无条件的原问题结论。对任意偏好的纯数值范围没有提高，$(1,2)$ 仍未无条件证明。
* 不能希望 $B_*\ge k$ 对所有 $m=n+2k$ 的偏好都成立。若每人有各自不同的高价单件并且都把它放在最差的 $k+1$ 件包之上，便可同时空出 $2k$ 件，等式迫使 $B_*=0$。故下一条缺失的桥梁是只对可能的失败行和实际需求定价，检验能否在不限制其他低用量分配的条件下重复交换证明。原证明中小包转移时依赖全局价格的步骤只有失败形状的推导，后续交换只需能在保住最低组效用时继续找这种形状的行。
* 另试推改用总用量极小值。它能绕过个人门槛不能同时取到的问题，但用量约束不一定在不同可行分配的局部拼接下保持，必须控制被替换群体的实际件数差。第三条路线从部分分配极大点出发，强制选择最小可达组之外的其余成员也保留旧包。这样可能节约费用，但有些人会被实际需求占用的物品反向迫使换回新包。下一步先检验缩小收费对象能否把这一问题归约为对同一组的要求。
* 对照 [Cui、Wang、Wei](https://arxiv.org/abs/2612.20620) 定理 1 和引理 3、4，他们用允许暂时重叠的辅助匹配处理 $m\le n+4$ 的单调 EFX，另有 [Lean 代码](https://github.com/ASI2Lab/MonoEFX)。保留单件持有者和比较替代边的思想有参考价值，没有全局 PO 要求，不能直接代替这里的延拓和真实冲突检验。[Filos-Ratsikas、Kalantzis、Wang](https://arxiv.org/abs/2605.10371) 是加性估值下近似 EFkX，[Dupré la Tour、Mackenzie、Suzuki](https://arxiv.org/abs/2612.40813) 用有界边际值和实际补贴。本题的加价只参与证明，不允许实际货币补偿。检索结果不作为原创性认定。


Lean 提交 f8db6c4。公平分配 280 个入口定向构建、联合导入，新 85 项和已有 1682 项公理检查通过。Lean MCP 用于诊断和核对 Rule.solve、threshold、affine、Optimal.loss 等，只用标准公理。未做全仓构建、独立 AI 复核、人工核对或存档。
