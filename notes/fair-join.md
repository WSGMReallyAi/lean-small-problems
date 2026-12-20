# 从两组反例到任意人数的首次失败阈值

[问题来源与定义](fair-source.md) · [两人精确阈值](efk-threshold.md) · [此前的多人下界与预算区间](fair-budget.md) · [旧的加人障碍](fair-blocks.md) · [此前文献对照](fair-literature.md)

固定非负整数预算 $k$。令 $U(n,m,k)$ 表示对 $n$ 名参与者、$m$ 件不可分物品的**每个**严格递增效用组，存在完整分配，同时满足帕累托最优和统一删除 EFk。效用在真包含下严格递增，不可比的集合可同价，允许任意线性序值域。每份在比较时至多删 $k$ 件，同一份对所有观察者共用删除集。帕累托比较也允许不完整分配。下文的人数和物品数均有限。

**后续更新**　[四人共用一件的反例](fair-shared.md) 已把下文的反例件数上界再降低 $\lfloor n/4\rfloor$，并证明正预算时 $\rho_k\le 2k+7/4$，排除了两人达到下确界的可能。

**后续进展**　[个人认可集合](fair-access.md) 给出两人组模型对任意认可集合的正预算判据，并将一般问题的人均首次失败上界降至 $2k+3/2+k/(4k+1)$，适用于所有正整数 $k$。

**后续进展**　[任意多对共用一件](fair-reserve.md) 改变组内偏好后，将一般问题的首次失败上界降至 $g(4k+3)+1+(n\bmod 2)(3k+1)$，其中 $g=\lfloor n/2\rfloor$。人均极限上界为 $2k+3/2$。下文保留原构造的结果。

**后续进展**　[两类偏好的递推反例](fair-clone.md) 已将所有正预算的人均极限上界降至 $2k$。十人反例排除了 $2k+3/2$ 取等。下文保留本阶段的结果。

## 结论

对每个 $n\ge2$ 定义 $B_k(n)$ 为首次不能普遍保证的物品数。它存在且有限，原先的最大保证件数 $F(n,k)=B_k(n)-1$。下列关系同时对任意 $n,a\ge2$ 成立。

$$
\begin{aligned}
 U(n,m,k)&\iff m<B_k(n),\\
 B_k(n+a)&\le B_k(n)+B_k(a),\\
 B_k(n+1)&\le B_k(n)+3k+1,\\
 B_k(n)&\le \lfloor n/2\rfloor(4k+4)+(n\bmod 2)(3k+1).
\end{aligned}
$$

最后一式给出**反例的物品数上界**。该件数以及更大的每个件数都有反例，可取归一化、自然数值、严格递增、边际收益递减的效用。并未要求效用可加。正预算下，两人的 $B_k(2)=4k+4$。例如 $k=5$ 时，三人 40 件、四人 48 件均有反例。两者都没有确定首次失败的精确位置。

固定 $k$ 还有统一的临界常数

$$
 \rho_k=\lim_{n\to\infty}\frac{B_k(n)}n
       =\inf_{n\ge2}\frac{B_k(n)}n.
$$

正预算下 $1\le\rho_k\le 2k+2$，且 $\rho_k$ 随预算单调不减。对任意实数 $c$，所有 $n\ge2$ 和 $m<cn$ 都有保证，当且仅当 $c\le\rho_k$。任何 $c>\rho_k$ 都使**每个充分大的人数**有某个 $m<cn$ 出现反例。

**临界等号。** 对固定的 $a\ge2$，以下两件事等价。

1. $\rho_k=B_k(a)/a$。
2. 存在 $N$，使得每个 $n\ge N$ 都有 $B_k(n+a)=B_k(n)+B_k(a)$。

任一条件成立时，所有正整数 $p$ 还满足 $B_k(pa)=pB_k(a)$，这里无需等到 $N$。若没有任何有限人数达到下确界，则闭区间 $m\le\rho_k n$ 也对所有人数安全。反之，任一达到下确界的人数及其所有正整数倍在等号处都失败。

## 投影怎样保留三个条件

[FairRestriction](../LeanSmallProblems/FairRestriction.lean) 的 Restriction.project 同时嵌入参与者与物品。条件只需要在当前分配处核对。

- 组内物品全由组内人员持有，故投影后仍完整。
- 比原包投影严格更好的局部包，无论搭配什么额外物品，在扩张市场中仍严格更好。取每份公共删除集的原像，大小不增加。若投影后有人嫉妒，扩张市场也会有同一个人嫉妒。
- 当额外物品保持原状，局部弱改善仍为弱改善。若局部有帕累托改善，就让所有人保留原持有的额外物品，仅在组内实施该改善。全局可行且有人严格改善，与 PO 矛盾。这里不能只保留严格比较，因为帕累托改善允许部分人无差异。

[FairMonotone](../LeanSmallProblems/FairMonotone.lean) 先把原效用当作主要排序，再用额外物品数打破平局。固定人数，多加任意件物品后的保证可投影回原规模。反过来说，一个失败规模上方没有空洞。也可同时把预算调大来传递保证。Universal.at_size 允许原参与者和物品使用任意同基数的有限类型。not_universal_iff 通过已有 [FairCover](../LeanSmallProblems/FairCover.lean) 的偏好表示定理得到边际收益递减的见证，这一步无需假设中间的字典序构造自身具有边际收益递减性。

## 两种扩张

[FairJoin](../LeanSmallProblems/FairJoin.lean) 的 join_failures 将两组反例放在一起，每人优先按本组物品评价。若两组都有人拿了对方的物品，交换这样的一对物品，双方本组投影都严格扩大，故不可能是 PO。余下情形至少一组保有全部本组物品，投影就会解出其中一个原反例。允许另一组有物品流出，这是拼接能成立的关键。重复使用可拼任意有限多个反例，预算在各步固定。

[FairEntrant](../LeanSmallProblems/FairEntrant.lean) 单独处理新增一人。增加 $H$ 件新物品，新人优先看新物品数量。老人把「新物品至少 $t$ 件」排在第一位，再看原效用，最后看新物品数量。选参满足

$$
 H+k<2t,\qquad t+k\le H.
$$

- 若某老人持有至少 $t$ 件新物品，删后至少剩 $t-k$ 件。新人至多持有 $H-t<t-k$ 件，必然嫉妒。
- 若新人包揽所有新物品，删后至少剩 $t$ 件。所有老人自身都未达门槛，因而会嫉妒。
- 至少一位老人拿到新物品。新人若拿到旧物品，交换将严格改善双方。因此旧物品都在老人手中，可以投影。

取 $t=2k+1,\ H=3k+1$ 同时满足两式。这个代价在上述两条数值条件下最小，尚未证明对所有可能构造最小。偶数人口用两人反例拼接，奇数人口只需做一次单人扩张。

## 三个变量怎样同时取值

[FairThreshold](../LeanSmallProblems/FairThreshold.lean) 用自然数下确界定义 firstBad。obstruction 保证失败集合非空，universal_iff_lt 用物品单调性给出精确分界。firstBad_lower 同时保留以前的 rimGuarantee 下界。没有假设 $B_k(n)$ 随人数单调。

universal_box 允许指定任意正整数人口集合 $S$，包括无上界的区间。给定 $M\ge0,\ K>0$，有

$$
\begin{aligned}
&\forall n\in S,\ \forall m\le M,\ \forall k\ge K,\quad U(n,m,k)\\
\iff{}&
\forall n\in S,\quad (2\le n\ \land\ n+K+1<M)\implies M<B_K(n).
\end{aligned}
$$

只剩有限多个人数，且每个只需判断 $U(n,M,K)$。同样适用于保留端点 $M,K$ 的更小物品和预算区间。右侧隐含真实阈值，仍可能需要解决困难的单个规模。这里没有求出三人以上的通用闭式。

边界分别由 universal_one、firstBad_zero、universal_few 和 universal_two 处理。一人时任意件数都可行。至少两人且预算为零时首次失败为一件，有一件物品就足以令另一个人嫉妒。因而最小预算为零时，整个区间有保证当且仅当 $M=0$ 或 $S$ 不含至少两人的规模。空人口不在目标范围。

## 从次可加性到精确递推

[FairDensity](../LeanSmallProblems/FairDensity.lean) 在 0 和 1 两个下标引入辅助值 $3k+2$。单人扩张控制一个加数为 1 的情形，$B_k(2)\le 2(3k+2)$ 控制两个加数都为 1 的情形。由此可用 Mathlib 的 Fekete 引理。density_glb 再用极限去掉辅助下标，确保下确界只取真实的 $n\ge2$。density_iff 与 above_density 分别给出严格线性界和越界时的反例。

[FairPeriod](../LeanSmallProblems/FairPeriod.lean) 的 density_period_iff 解释了为何达到下确界会导致精确递推。若 $a$ 达到下确界，令

$$
 g(n)=aB_k(n)-nB_k(a)\quad(n\ge2).
$$

这是非负整数，次可加性给出 $g(n+a)\le g(n)$。取连续 $a$ 项的和，窗口向右移一位时去掉 $g(n)$ 并加入 $g(n+a)$。和达到最小值后不再下降，故每一步都有 $g(n+a)=g(n)$。逆向则从递推成立处的某个 $r$ 出发，对任意 $b\ge2$ 比较两条路线

$$
 B_k(r)+b B_k(a)=B_k(r+ba)\le B_k(r)+a B_k(b).
$$

消去公共项即知 $a$ 达到下确界。copies_exact 还给出所有整倍人数的精确值。closed_density_iff 判定临界线可以取等号的条件。

这些定理没有确定正预算时 $\rho_k$ 的值或它是否由有限人数达到。极限逐个固定预算成立，没有证明收敛速度在所有预算上一致，也没有定义无限人或无限物品分配。无条件 $k=5,\ m\le n+10$ 仍待证。后续的四人构造已经严格改进两人人均比值，尚未确定哪个人数可以达到下确界。

## 核验

新增七个模块，并从 [FairPopulation](../LeanSmallProblems/FairPopulation.lean) 中抽出单规模两人必要界 bool_bound，保留 AllSizes.lower 接口。Lean MCP 的 lean_diagnostic_messages 用于逐模块反馈，lean_verify 抽查 density_glb、density_iff、density_period_iff、copies_exact。独立 lake build 通过，七个模块的全部 62 个引理与定理及上述两项逐一用 #print axioms 核对，仅依赖标准公理。相关文件无 sorry。全仓另有 Erdos677.lean 的既有 sorry 警告。未做实例枚举。本次未针对这些新增结论做独立文献查重，不主张优先权。
