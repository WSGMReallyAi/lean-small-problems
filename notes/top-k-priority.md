# 有序 top-k 投票两问的文献重合核查

检索日期为 2026-12-19。核查对象为 [bbdc106 的阈值判据](https://github.com/WSGMReallyAi/lean-small-problems/blob/bbdc106ece1be34372857fa9c88c08a02bb6a716/LeanSmallProblems/TopKGolden.lean) 和 [f2faf77 的 polar 反例](https://github.com/WSGMReallyAi/lean-small-problems/blob/f2faf771993f16000462230f3c5c3f25bf70e3bf/LeanSmallProblems/TopKBiased.lean)。下文 n 表示候选人数，M 表示选民人数，k 是每张票有序报告的人数。对照原文时注意有些论文把这三者写成 m、n、k。

## 结论及主张边界

| 论断 | 查到的重合 | 可准确陈述的增量 |
| --- | --- | --- |
| 对所有票型取最坏值时，polar 限制会严格降低最优确定性失真 | Sun–Zhu 已有指定赢家的反例、三值半径、polar 计数公式及路径估计 | 未定位相同最坏值分离。关键是对**所有票型**统一证明 polar 上界，同时在**同一票型**排除全部赢家。[四组票及证明](top-k-polar.md) |
| 存在最终取等阈值，且 n≥(3+√5)k/2 充分 | Kempe 的下界和 Frank–Peters 定理 3 加前缀计数直接推出 | 应明确作为已知结果的推论。直接求和证明和 Lean 验证可列为补充 |
| 2≤k≤n 时该条件也必要 | k=2 已由 Sun–Zhu 完整解决；n<2k 时经典下界 3 足够；三组票与 Sun–Zhu 的 n=5 构造相近 | 实质应集中在 k≥3 且 2k≤n<(3+√5)k/2 的严格下界。未定位一般 k 的这个严格下界或等价最小阈值。[推导](top-k-golden.md) |
| 4n/k−1 是所有 k 的可达上界 | Anagnostides、Fotakis 和 Patsilinakos 在猜想 4.6 成立的前提下推出这一数值 | 四组票同时排除了这一无条件上界，详见下文。此事不推翻其已证明的 6n/k+1 上界 |

据此，主结果宜采用最坏值分离，另给精确阈值及其必要性。检索没有给出首创保证，也不支持把两问都写成此前无任何解答。尚未证明最小反例规模，或对低于阈值的所有参数给出精确失真。

## 原题与最容易混淆的已有结果

1. [Sun–Zhu 的版本史](https://arxiv.org/abs/2607.03564)显示 [v1](https://arxiv.org/pdf/2607.03564v1)（2026-07-03）题为 *New bounds on randomized metric distortion of top-k voting*。[v2](https://arxiv.org/pdf/2607.03564v2)（2026-10-10）题为 *Deterministic Metric Distortion of Top-2 Voting*。本次查到的最新版本为 v2。v1 定理 5 已有给定机制及票型的优化公式，命题 1 求的是循环票的最优随机失真。不能把题名变化当成两组独立作者的结果。
2. [v2 第 7 页 §6 和脚注 2](https://arxiv.org/pdf/2607.03564v2#page=7) 的第一个例子用半径 (0,1/2,1,1/2) 分开指定赢家上的 biased 与 subset，第二个例子分开指定赢家上的 subset 与 polar。四组票反例的半径 (2,2,0,4) 除以 4 后，按 C、A、普通候选人、B 排列，**恰好复现第一个例子的半径型**，另有多个同半径普通候选人。应引用这一先例。两处逆序共用同一最大差的现象也不宜作为首次发现。新论证的难点是经过选赢家和跨票型取最坏值后，差距仍保留。
3. v2 定理 1、§5 引理 7–10 已用首选率、上榜率、成对比较和有向路径。[作者仓库的固定版本](https://github.com/xyzqm/top2-voting/tree/68240bfde4fd0d7b66ad5b403ecab8afbbadf435) 中，[common.py](https://github.com/xyzqm/top2-voting/blob/68240bfde4fd0d7b66ad5b403ecab8afbbadf435/common.py) 的 N、D 正好是两类 polar 测试，[README](https://github.com/xyzqm/top2-voting/blob/68240bfde4fd0d7b66ad5b403ecab8afbbadf435/README.md) 明说这套 LP 在一般 k 情形给下界。[solve_lp.py](https://github.com/xyzqm/top2-voting/blob/68240bfde4fd0d7b66ad5b403ecab8afbbadf435/solve_lp.py) 的函数名 W 不能单独作为已求出全部度量最坏值的证据。只阅读了源代码，未运行枚举。
4. [Charikar–Ramakrishnan](https://arxiv.org/pdf/2111.03694) 定义 2、§5.1 和命题 4 给出 (0,1,2,3)-metrics、广义版本和 biased 归约。[Charikar 等](https://arxiv.org/pdf/2306.17838) §3 和附录 D 进一步使用该框架。论文中应引用这一技术来源。Bae 的[四候选人反例](https://zenodo.org/records/23287878)和[渐近界](https://doi.org/10.5281/zenodo.23307896)也涉及受限 LP 与真实失真的差距，核对公开摘要后，目标分别是随机规则和 coalition LP 的认证能力。这里比较的是确定性截断票下两组度量自身的最坏值。
5. [Kempe v2](https://arxiv.org/pdf/1911.08129v2) 定理 1.2 把报告位置取成前 k 位，已有 2n/k−1 下界。Sun–Zhu v2 推论 4、5 和引理 10 给出循环下界、top-2 结果和小规模紧例。特别是 n=5 的 (1,5)、(a,5)、(a,b) 三类票，已经包含集中首选对手和对其余候选人对称化的思路。一般 k 所需的是同时控制所有普通候选人的上榜率，并使关键候选人的失真严格超标，见[整数票族](top-k-linear.md#二下界)。
6. [Frank–Peters v1](https://arxiv.org/pdf/2608.28340v1#page=11) 的定理 3 适用于完整排序的每个并列达标者。取 a=min(k/n,(3−√5)/2) 和 q=⌈aM⌉。总票数 Mk 保证第 k 名之前或恰在第 k 名就可确定赢家。任意相容位置都能按距离补全，赢家不变。于是上界为 max(2+√5,2n/k−1)。定理 5 则针对指定的 fallback bargaining 规则，定理 6 针对限定的 approval 协议类。它们没有排除所有其他确定性 top-k 规则。文中能直接推出阈值充分性，不能据这两个下界直接声称最小性。
7. 查到两篇正文引用 Frank–Peters 的后续稿件。[Chen–Cheng–Wang](https://arxiv.org/pdf/2610.24456v1) 研究多轮通信，[Lin–Wang](https://arxiv.org/pdf/2608.15247v2) 研究完整成对比较份额下的 C2 规则。另查 [Cai 等](https://arxiv.org/pdf/2609.08259) 和 [Seddighin–Seddighin](https://arxiv.org/pdf/2611.39974) 的随机机制。未发现覆盖上述两项增量的论断。

## 与 JAIR 条件上界的交叉核对

[Anagnostides–Fotakis–Patsilinakos，JAIR 74 (2022), 1449–1483](https://doi.org/10.1613/jair.1.13338) 的[正式版](https://www.jair.org/index.php/jair/article/download/13338/26830/31347)第 1455–1456 页 §2 以已报告的比较对及其传递闭包为输入，允许相等距离。第 1464–1465 页猜想 4.6 与命题 4.7 讨论同一选民子集 S 上的完美匹配。把文中的 m 个候选人换记为 n，命题的逻辑形式是

    猜想 4.6 成立  ⇒  存在失真至多 4n/k−1 的确定性 top-k 机制。

[Nonpolar.lower](../LeanSmallProblems/TopKVoting/Nonpolar.lean) 的成立范围比 polar 分离更大。只要 3≤k、k+3≤n，就有 Wₖ(n)>869/250。又有

    4n/k−1 ≤ 869/250   ⇔   1000n ≤ 1119k。

故三个条件同时成立时，预期的数值保证不可能达到。例如 n=36、k=33 时 4n/k−1=37/11，约为 3.364。取 k=n−3 时，n≥29 即足够。这里无需任何关于 polar 充分性的假设。n=29 的例子仅排除这条上界，不能把 polar 分离也外推到 n=29。

**定量加强。** 英文稿采用 [Nonpolar.quantitative 和 afp_bound_fails](../LeanSmallProblems/TopKVoting/Nonpolar.lean)。已在 Lean 中证明 3≤k≤n−3 时 Wₖ(n)≥963/277，故只要 277n<310k，就有 4n/k−1<963/277≤Wₖ(n)。这扩大了上面的参数范围，k=n−3 时仍为 n≥29。下方代码片段保留早期临时验证的较弱结论。

**匹配的解释。** 定义 5.4 在完整排序 σ 上写出边条件 a ⪰ᵢ top(j)。在猜想 4.6 的部分输入 P 下，若要求每条边由已报告信息保证，即相同候选人或票面已知的严格比较，则这个猜想也有直接的组合反例。若允许按某个补全添加未报告的比较，匹配可能依赖补全，命题 4.7 的推理就需要另行说明为何能对全部相容位置同时使用。应明确论证采用哪一种解释。不能说上述反例否定了条件命题本身。

下面的短证明只针对由选票保证的边。取 19 人参选、每票报 17 名、9 名选民。除 A 和 B 外，另有 17 个普通候选人，始终按固定顺序从头补票。4 张前缀为 AB，3 张前缀为 B，2 张没有特殊前缀。因为 9×17/19>8，S 必须是全体。记三组为 I、II、III。

- 若选 A，左侧 II、III 的 5 人都没有列 A，只能连向首选 A 的 4 人。
- 若选 B，右侧首选 A 的 4 人只能接收来自左侧 II 的 3 人。III 的票均未列 A 和 B，因而不保证 B 在 A 前。
- 若选普通候选人，右侧首选 B 的 3 人只能接收来自左侧 III 的 2 人。

每种结果均不可能有完美匹配。这个组合反例是纸笔核对，未形式化。数值推论的早期版本用 Lean MCP 在临时文件中核过。复核片段如下。

```lean
import LeanSmallProblems.TopKVoting.Nonpolar

open TopKVoting

theorem afp_bound_fails {k n : ℕ} [NeZero n] (hk : 3 ≤ k)
    (h : k + 3 ≤ n) (hd : 1000 * n ≤ 1119 * k) :
    ENNReal.ofReal (4 * (n : ℝ) / k - 1) < Paper.W k n := by
  apply lt_of_le_of_lt _ (Nonpolar.lower hk h)
  apply ENNReal.ofReal_le_ofReal
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : 1000 * (n : ℝ) ≤ 1119 * k := by exact_mod_cast hd
  rw [Polar.bound, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

#print axioms afp_bound_fails
```

## 检索范围与局限

- 本轮比对的是结果、定义和论证。没有待审英文稿，未做文字相似度检测。原始形式化与原论文逐项对照见[前次复核](top-k-review.md)。
- 用 Exa 和 alphaXiv 查新旧题名、两篇 arXiv 编号、作者、近似题名及不同表述。重点检索 top-k、k-top preferences、top-t、truncated / incomplete rankings、approval lower bound、fallback bargaining、biased / subset / polar metrics、generalized (0,1,2,3)-metrics、coalition LP、integral domination graph、4m/k、3.476 等。对命中项回查原文、定理的规则类别及优化量词。对照 [Ebadian 等](https://doi.org/10.24963/ijcai.2024/309)的成对查询模型、[Borodin 等](https://doi.org/10.24963/ijcai.2022/17)的效用模型，两者均不能直接代入本题。
- GitHub 搜索了论文编号、相关词组的代码、提交与议题，并核对作者仓库。检索未发现同时覆盖两项增量的其他 Lean 证明。[Atlas Lean 的支配图](https://github.com/facebookresearch/atlas-lean/blob/ed6098ba4cd78163f76f669d562f2a72730c5a91/library/MathlibExt/GameTheory/SocialChoice/DominationGraph.lean)基于完整严格排序。GitHub 检索连本仓库的部分记录也没召回，不可依赖零命中推断不存在。未运行任何枚举。
- [OpenAlex 的 Sun–Zhu 记录](https://openalex.org/W7167571131)在其 2026-12-11 更新时显示 0 条引用，[Frank–Peters 记录](https://openalex.org/W7204780991)在 2026-12-05 更新时显示 2 条。引用列表接口受限，上文两篇引用 Frank–Peters 的文章是直接检索并核实参考文献得到的，不能保证是数据库计数对应的同两篇。Semantic Scholar 请求被限流，部分学术连接器因认证、额度或套餐限制未能检索。未覆盖未索引或未公开的稿件，未取得独立人工复核。
