# 有序 top-k 投票的最终精确失真

本文保留初版二次界及只需首选和上榜集合的规则。后续已从[线性上下界](top-k-linear.md)推进到[精确阈值](top-k-golden.md)，并完成[与论文定义的等价性证明及查重](top-k-review.md)。

Sun 和 Zhu，[Deterministic Metric Distortion of Top-2 Voting，v2](https://arxiv.org/pdf/2607.03564v2)，§6 最后一问。每人只按顺序报告前 k 名，候选人数为 n。作者问，对每个固定 k，是否存在 nₖ，使所有 n > nₖ 都有 Wₖ(n) = 2n/k − 1。

[TopKVoting.sharp](../LeanSmallProblems/TopKVoting.lean) 给出肯定答案。对每个 k ≥ 1 可取 nₖ = k²+k。没有断言这是最小值。例如 k=2 时论文已证 n>5 就够了。§6 另一问，即一般 n、k 的最坏情形能否只考虑 polar metrics，后续已有[否定答案](top-k-polar.md)。

## 模型与规则

每张票为从 Fin k 到 Fin n 的单射。若对手 c 排在第 j 项之后或没上榜，第 j 项的距离必须不超过到 c 的距离。允许并列、重合，见原文 §2 及脚注 1。Lean 的 Consistent 用全称蕴含处理未上榜。Guarantee 要求任意非空有限选民群及固定票型有一个赢家，对所有相容的伪度量实现和所有对手都满足成本乘法界。由选择公理可以逐票型选出确定性规则。分母为零时乘法界仍有意义。代码用总距离，下文用平均距离。

取 a=k/n。如果有首选票占比至少 a 的候选人，任选一位。否则任选一位上榜比例至少 a 的候选人，二重计数保证存在。可按编号打破平局。只需首选和无序的上榜集合。

## 证明

记赢家为 w，任取对手 o，两者距离为 D。选民 i 到 o 的距离记为 yᵢ，赢家相对 o 的额外距离记为 zᵢ。由三角不等式

    zᵢ ≤ D，   2yᵢ ≥ D − zᵢ。

若 w 的首选率至少 a，首选 w 的人有 zᵢ ≤ 0，故平均额外距离至多 (1−a)D，平均 y 至少 aD/2。相除即得。

否则每位候选人首选率都低于 a。令 Hᵢ 表示 w 上榜的指示量。选取一张 w 上榜且 zᵢ 最大的票 i₀，记 Z=max(0,zᵢ₀)，S 为该票除 w 外的 k−1 人。令 Gᵢ 表示 i 的首选不在 S 中。于是

    E H ≥ a，   E G ≥ 1−(k−1)a，   0 ≤ Z ≤ D。
    E z ≤ (1−a)D + aZ。                                     (1)

关键是 Gᵢ=1 时，i 的首选 c 在 i₀ 的票上或为 w 或未上榜，所以

    zᵢ₀ ≤ d(i₀,c) − d(i₀,o) ≤ d(c,o) ≤ 2yᵢ。

同时 Hᵢ=1 时 2yᵢ ≥ D−Z。两类人可能重合，只在第二项计入超过 Z 的部分，就得到逐人不等式

    2yᵢ ≥ Gᵢ Z + Hᵢ max(0,D−2Z)。
    2 E y ≥ aD + (1−(k+1)a)Z。                              (2)

当 n ≥ k²+k+1 时，(n−k)(n−(k+1)k) ≥ k²，即 (1−a)(1−(k+1)a) ≥ a²。于是 (1) 乘 a 后由 (2) 乘 1−a 控制。得到 E z ≤ 2(1−a) E y / a。Lean 中对应 aggregate、combine、finish 和 choose。

反向用原文 Corollary 4 的循环票。n 人中每人从自己的编号开始循环列出 k 人，每人上榜 k 次。固定规则选出的 w，在直线上把 w 放在 2，其余候选人放在 0，列出 w 的人放在 1，其余人放在 0。所有顺序相容，成本为 2n−k 与 k。balanced 用换序求和证明票数，lower 用实际实数坐标验证。

## 查重及验证

查了论文标题、两位作者、top-k metric distortion、approval lower bound、Lean 和本地参考库。原文覆盖 k=2，Corollary 4 给出一般下界，作者的[配套代码](https://github.com/xyzqm/top2-voting)用 Python 求解线性规划。初查漏掉了能推出更强上界的 Frank–Peters 定理 3，详见[续查更正](top-k-review.md#续查更正)。未定位直接覆盖它的 Lean 实现。检索并不保证优先权。一个模块约 300 行，未做枚举。复核时优先看 Consistent、Guarantee 及 combine 的逐人重叠处理。
