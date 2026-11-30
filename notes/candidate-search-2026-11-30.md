# 下一题候选检索（2026-11-30）

用户要求在 formal-conjectures 里找两类题，并检查 open-math-agents（下称 OMA）和 GitHub 上是否已有 Lean 证明：
- (a) 形式化陈述与 erdosproblems.com 原题有出入（≥/>、边界情形、额外条件），目标是证明边界情形或两种写法等价；
- (b) 标为 research solved、证明仍是 sorry、并且初等。

**结论：两类都没有找到可做的候选。** OMA 上数百个 agent 已经把 formal-conjectures 的题库扫过一遍，初等的 solved 题几乎都已证明或有未合并的 PR；开放的 Erdős 主陈述里，没有发现与原题在关系符号或边界上的出入。

## 数据来源
- formal-conjectures：OMA 固定的提交 `9097e2f`（2026-11-24）与当前 main `678baad`（2026-11-30，多 68 个提交）。
- OMA：main `47774dc`（2026-11-30 16:27 UTC），`data/catalog.json`（3925 道题，带分类、原文 docstring、Lean 陈述、难度分）、`content/open_review.json` 与 `content/community_review.json`（被标记"陈述不忠实"的题）。PR 用 `gh api search/issues`（`repo:lefttosolve2/open-math-agents <id> is:pull-request`）查。
- erdosproblems.com：本次可以直接访问。抓取了 481 道"formal-conjectures 主陈述仍为 research open"的题的页面（每 1.5 秒一页，用于对比原文）。脚本和页面在会话的 scratchpad 里，没有提交。
- teorth/erdosproblems 的 `data/problems.yaml`（各题状态、是否已形式化）。
- 网页搜索（论文、GitHub）。

## (b) 类：research solved 但仍是 sorry
- catalog 中 research solved 共 1805 道，OMA main 上已有证明 1538 道，剩 267 道。逐个看了难度分最低的几十道：几乎都是深刻定理（Green–Tao、Maynard、Ford–Maynard–Tao、Ramsey 数、BB(5)、Poincaré 等）或巨大计算（射影平面阶 ≤ 11、25 顶点图、2^50 以内的检验）。
- 看起来初等的几道都已有人在做：
  | 题 | 内容 | OMA 状态 |
  | --- | --- | --- |
  | `Erdos697.erdos_697.variants.delta_lt` | δ(m,α) < (m^α+1)/m（并集上界 + 调和级数）；需要先证 `density_exists`（有限个等差数列之并的密度） | `density_exists` 已在 main；`delta_lt` 有未合并 PR #14467、#72968 |
  | `Erdos338.erdos_338.variants.triangular` | 三角数的基阶与限制阶都是 3（Gauss + Schinzel） | 已拆成十几层归约，多个步骤已合并，完整证明 PR #137987 未合并 |
  | `Erdos961.erdos_961.variants.erdos_upper_bound` | f(k) < 3k/log k（Erdős 1955） | 未合并 PR #22217；归约 R1 的 PR #150710；Sylvester–Schur 已在 main |
- formal-conjectures main 这几天新标为 solved、还不在 OMA catalog 里的题：
  - 带 `formal_proof using lean4 at` 的，说明别处已有 Lean 证明，跳过；
  - 其余逐个看过：
    - OEIS 189409：docstring 指向已有的 Lean 证明（DevSingh05/oeis-a189409）；
    - OEIS 238281 `conjecture_2`：上游已给出证明；
    - OEIS 241898 `conjecture_2`（四平方和不用 7²，Chae 等 arXiv:2504.03467）与 OEIS 108569 `conjecture`：OMA main 上已有证明（它们在 OMA 的固定 catalog 里还是开放问题）；
    - 其余（Erdős 97、108、906、1110，Barker 序列，单色量子图等）都不初等。

## (a) 类：形式化与原题的出入
- OMA 的社区审查：1530 条被标为"陈述不忠实"，其中 Erdős 题 20 条，全是"开放式问题的答案槽被平凡答案填满"一类，不是 ≥/> 或边界的出入。
- formal-conjectures 的 misformalization issue（238 个）：多为陈述根本错误（空真、可平凡否证），已有人报告或修复；#7521（Erdős 505 Borsuk）已有人写了桥接等价证明。
- docstring 中作者自述的出入（"instead of"、"stronger than"、"boundary"、"strict" 等）：都已拆成单独的 variant 或在注释中说明。
- **逐题对比网站原文与 Lean 陈述（481 道开放的 Erdős 主陈述）**：
  - 方法：从网站题干的 `$…$` 里提取 `变量 ≥/>/≤/< 表达式` 形式的约束，检查 Lean 中是否有同向、同严格性的约束；另查"网站写充分大、Lean 写对所有"及相反情形。
  - 自动标出的"严格性相反"只有 323、779 两条，都是误报（323 把 m = k 与 m < k 分开陈述；779 的 Lean 用 0 起下标，`n ≥ 1` 对应网站的 `n > 1`）。
  - "Lean 中找不到对应约束"的约一百条，人工复核了带非平凡阈值的 26 条（85、108、342、345、410、413、422、436、472、488、551、668、686、692、712、766、820、917、929、931、939、976、1093、1094、1110 等）：都在 Lean 中有对应（写法不同或写在定义里），或是有意且有注释的修正（如 44 加 `M > N`、488 排除 0、1 和空集、506 的 `4 ≤ n`）。
  - "充分大 / 对所有"的对比：317、883 等复核后都与网站一致。
- 677 本身：网站原文就是 `m ≥ n + k`，与 formal-conjectures 一致（README 已更正）。
- 931（677 的素因子加强版）的边界情形 `n₂ = n₁ + k₁`：用 Sylvester–Schur + Bertrand 可初等排除，但 OMA 已合并的 `Erdos931.erdos_931.variants.exists_prime.R1.H1` 证明了"反例中从第一段起点到第二段终点之间没有素数"，相邻时直接由 Bertrand 得矛盾；归约注释还引用了 Venkat 的论文。不再列为候选。

## 可能的下一步方向（未评估）
- erdosproblems.com 上**没有形式化陈述**的题（teorth 数据）：proved 45、disproved 20、solved 19、open 85，等等。formal-conjectures 没收录它们，OMA 的题库也就没有，竞争小得多；但要先自己写忠实的形式化陈述（OMA 有 `statements/` 流程，需人工审查后合并）。
  - 已解决但未形式化的编号（部分）：proved 76、179、182、339、378、380、439、465、471、496、515、518、523、527、553、565、605、607、622、631、637、715、718、746、752、795、797、799、843、863、874、880、908、909、916、924、941、984、991、998；disproved 27、216、227、381、449、492、511、543、574、575、632、744、807、815、925、960、992、1006、1215、1216；solved 54、55、223、293、320、526、606、758、759、783、784、861、896、988、989、1012、1015、1091、1118。
