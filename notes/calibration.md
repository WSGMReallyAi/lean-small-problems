# 两条等成本约束何时强制完美预测？

本笔记对应 [Calibration.lean](../LeanSmallProblems/Calibration.lean)。只讨论精确校准和精确等成本。未断言作者意图、优先权或近似定理的最终结论。

## 原文与解释

- Pleiss、Raghavan、Wu、Kleinberg、Weinberger，[On Fairness and Calibration，NIPS 2017 正式版](https://papers.nips.cc/paper_files/paper/2017/file/b8b9c74ac526fffbeb2d39ab038d1cd7-Paper.pdf)，定义 1、3、4，式 (2)，定理 1。成本权重可随组别及基准率而变。定理前的 “different curves in the F.P./F.N. plane” 支持在整个误差平面判别。定义 4 则把校准和等成本一起要求，定理本身也已经假设校准。
- [arXiv v2 附录](https://arxiv.org/pdf/1709.02012v2) 式 (S7)、S5.1，第 16–17 页，以一条等成本约束成立当且仅当另一条成立来定义 identical，未明确这个全称量词是否限于校准对。会议页面提供正文，本文引用的附录来自 arXiv。
- **证明问题**。把两组校准方程记为 C₁,C₂，两个等成本方程记为 E,E′，均写为左端减右端。各对独立不足以推出四行满秩。下例甚至有 E′−E=C₁−C₂。S5.2 也用到可逆性，近似界尚未形式化。
- **宽解释**。若在全体分类器对上比较等成本谓词，定理 1 有反例。**窄解释**。若必须存在一个校准对区分两条约束，则定理成立，见 narrow。不能由证明缺口直接推断作者采用宽解释。

## 有限样本与反例

Law 将同分样本预先合并为一箱。基准率 0<μ<1，nᵢ、pᵢ 分别是标签为 0、1 时的条件频率，各自和为 1，分数 sᵢ 在 [0,1]。普通样本可按类计数归一化。也允许实数权重。Law.Cal 逐箱要求

    μ pᵢ = sᵢ ((1−μ)nᵢ + μpᵢ).

空箱自动成立。结构允许重复分数，若输入未合箱则逐箱条件可能更强。反例和构造中的分数互异。Law.x、Law.y 是两个条件均值，Law.perfect_iff 把零误差等价到每个正质量原子预测正确。

两组各三人，组内特征相同，分别一人、两人为正例。每组仅一个分箱，确定性预测必为常数，校准唯一要求报本组基准率（unique_constant）。因此在这种特征模型下也无需假设能够改善已有校准预测。Lean 直接建模分数与标签的联合分布，不建模训练或特征空间。

令 g=x+y，g′=(2−μ)x+(1−μ)y。两组的两种成本均严格使用正权重。wide_counterexample 验证下表中的等成本关系及非完美性。

| 两组预测 | 第一组 (x,y) | 第二组 (x,y) | 两组 g | 两组 g′ |
| --- | --- | --- | --- | --- |
| 分别恒报 1/3、2/3 | (1/3,2/3) | (2/3,1/3) | 1,1 | 1,1 |
| 都恒报 1/2 | (1/2,1/2) | (1/2,1/2) | 1,1 | 7/6,5/6 |

第二行只用于区分约束。一般地，给任意合法成本加上 z((1−μ)x−μy)，只要新系数仍合法，校准后的成本就保持不变（shift）。

## 修正与完整判据

求和得到 (1−μ)x=μy。取 t=x+y，则 (x,y)=t(μ,1−μ)。成本 ax+dy 缩为 λt，其中 λ=aμ+d(1−μ)>0。两套成本记作无撇与带撇，令

    D = λ₁λ′₂ − λ₂λ′₁.

- D≠0 时，消元得 t₁=t₂=0（corrected）。若每套系数跨组固定，则 D=(μ₁−μ₂)(a d′−d a′)（common_weights）。
- D=0 时，两个等成本谓词在所有校准对上等价（equivalent_of_singular），所以窄解释的前提无法满足。
- 对固定基准率和成本，**所有有限加权校准对只要同时等成本就都完美，当且仅当 D≠0**（criterion）。反向取 t₁=λ₂/(λ₁+λ₂)，t₂=λ₁/(λ₁+λ₂)。每组以概率 t 报 μ，其余报真实标签。三个可能分数 μ、0、1 的条件权重分别为 (t,1−t,0) 和 (t,0,1−t)，直接满足校准。两组 t 均正，满足两约束但不完美。

这是存在某种联合分布的构造，可以把分数本身当作特征。不表示在给定特征上能读取真实标签。对固定无权样本或受限预测器族，D≠0 仍充分，必要性没有这样证明。

## 检索与验证边界

查阅[会议页面](https://papers.nips.cc/paper_files/paper/2017/hash/b8b9c74ac526fffbeb2d39ab038d1cd7-Abstract.html)、[arXiv 版本记录](https://arxiv.org/abs/1709.02012)及[配套仓库公开问题](https://github.com/gpleiss/equalized_odds_and_calibration/issues?q=is%3Aissue)。用 alphaXiv 搜 Pleiss、equal-cost constraints、counterexamples、corrections 和 group dependent weights，GitHub 搜标题与 erratum、编号与 counterexample。抽查后续引用段落：

- [A Possibility in Algorithmic Fairness](https://arxiv.org/abs/2002.07676) 区分风险评分和第三方阈值决策。
- [The Pokémon Theorem](https://arxiv.org/abs/2605.09221) 讨论校准与等错误率，附录也引用了 Pleiss 等的近似结果。

所查材料未定位到这个具体反例或明确勘误。OpenAlex 仅获得部分引用列表，进一步全文检索遇共享配额上限，Consensus 需重新认证。未逐篇核查全部引用，未确认原创性。未联系作者。

按仓库锁定版本运行 `lake build LeanSmallProblems.Calibration` 通过。上文八项结论（含 Law.perfect_iff、unique_constant）经 `#print axioms` 检查仅依赖 propext、Classical.choice、Quot.sound。未全仓重建。待独立复核和人工对照。
