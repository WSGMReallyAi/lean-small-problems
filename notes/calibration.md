# 两条等成本约束何时强制完美预测？

本笔记对应 [Calibration.lean](../LeanSmallProblems/Calibration.lean)。前半讨论精确情形，新结果见下方[近似与推广](#近似与推广)。未断言作者意图或优先权。

## 原文与解释

- Pleiss、Raghavan、Wu、Kleinberg、Weinberger，[On Fairness and Calibration，NIPS 2017 正式版](https://papers.nips.cc/paper_files/paper/2017/file/b8b9c74ac526fffbeb2d39ab038d1cd7-Paper.pdf)，定义 1、3、4，式 (2)，定理 1。成本权重可随组别及基准率而变。定理前的 “different curves in the F.P./F.N. plane” 支持在整个误差平面判别。定义 4 则把校准和等成本一起要求，定理本身也已经假设校准。
- [arXiv v2 附录](https://arxiv.org/pdf/1709.02012v2) 式 (S7)、S5.1，第 16–17 页，以一条等成本约束成立当且仅当另一条成立来定义 identical，未明确这个全称量词是否限于校准对。会议页面提供正文，本文引用的附录来自 arXiv。
- **证明问题**。把两组校准方程记为 C₁,C₂，两个等成本方程记为 E,E′，均写为左端减右端。各对独立不足以推出四行满秩。下例甚至有 E′−E=C₁−C₂。S5.2 也用到可逆性，详见下文。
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

按仓库锁定版本运行 `lake build LeanSmallProblems.Calibration` 通过。上文八项结论（含 Law.perfect_iff、unique_constant）经 `#print axioms` 检查仅依赖 propext、Classical.choice、Quot.sound。未全仓重建。据用户转述，另一个 AI 已复核 6498a49 的源码和数学逻辑，未独立编译，指出同分合箱问题。待人工对照。

## 近似与推广

对应 [CalibrationBounds.lean](../LeanSmallProblems/CalibrationBounds.lean)。本轮重新对照 arXiv v2 的 PDF 和 [LaTeX 源文件](https://arxiv.org/src/1709.02012v2) supplementary/linearity.tex、impossibility_proofs.tex。

### 同分合并与一般分布

6498a49 中 Cal 检验每一行。若两行都报 1/2，等权且一行全阳性、一行全阴性，合并后校准，逐行却不校准。故不能证明无条件等价。新增 ScoreCal 按不同分数 q 汇总正质量 P 和总质量 M，非空时检验 P/M=q。merged_iff、gap_zero 证明这等价于所有合并残差 qM−P 为零，也等价于 ε=∑|qM−P| 为零。score_of_cal 和 distinct_scores 给出旧定义的单向蕴含与分数互异时的双向等价。原反例每组只有一个分数，必要性构造的三个分数互异。

按分数的分布积分理解 (S1)。若对点质量直接按 Lebesgue 测度积分，离散情形会平凡为零。一般分布下取 ε=E|E[Y|S]−S|。令 r=(1−μ)x−μy=E[S−Y]，塔式法则给 |r|≤ε。于是 x=μt+r，y=(1−μ)t−r，成本为 λt+(a−d)r。精确校准时 t=E[S(1−S)]/(μ(1−μ)) 属于 [0,1]，每个值均可由有限构造实现。因此一般联合分布上的充要条件不变。这段条件期望推导未形式化，有限版见 bias_le。

### S5.2 定理 9

[附录第 17–18 页](https://arxiv.org/pdf/1709.02012v2#page=17) 未排除零容差。rational_matrix 直接算得按原式排列的 6A 为

    6  -3   0    0
    0   0   6  -12
    6   6  -6   -6
   10   4  -8   -2

公分母 6，绝对值上界 2。theorem9_zero 验证了全体分类器上约束不同、两个 gap 和成本差均为零、第一组 x=1/3 不满足任何有限常数给出的零上界。矩阵证书和反例分开核查。只反驳宽解释。即使要求正的上界容差，只要常数仅依赖矩阵参数，也能固定此例让上界趋于零。

另有独立的证明缺口。一般矩阵的逆不保逐分量序，sign(0)=0 还可能抹掉整行。D≠0 时可直接用 q=A⁻¹(Aq)。若 NA 整数且各项绝对值至多 M（指 A），则 |det A|≥1/N⁴，每个余子式至多 6M³，故可取 24M³N⁴ 作为无穷范数界的系数。这是纸笔修复。

### 定量结果

记两政策的 λ 分别为 αᵢ、βᵢ，D=α₁β₂−α₂β₁。令 eⱼ 为两组成本之差，Bⱼ=|eⱼ|+|a₁ⱼ−d₁ⱼ|ε₁+|a₂ⱼ−d₂ⱼ|ε₂。stability、rate_control 给出

    |D| t₁ ≤ β₂ Bᵤ + α₂ Bᵥ
    |D| t₂ ≤ β₁ Bᵤ + α₁ Bᵥ

两误差率各自不超过 t。精确校准且 D≠0 时，用 max(|eᵤ|,|eᵥ|) 控制 t₁ 的最小常数是 (α₂+β₂)/|D|，交换两组即得第二组结果。optimal 形式化了第一组常数的充要不等式。sharp 取足够小的 z>0，使 t=z(α₂+β₂, α₁+β₁)，则两残差分别为 Dz、−Dz，两界同时取等。没有证明校准也有偏差时的最优性。

取 α=(1,1)，β=(1,1+η)，每组两项权重均取相应有效系数。0<η≤1 时取 z=1/(2+η)，则 t₁=1，两项偏差均为 η/(2+η)，D=η。说明有界权重下仍可能病态。若改变成本单位，偏差也随之缩放。约化矩阵 H 的行是 (α₁,−α₂)、(β₁,−β₂)，欧氏范数下还有 ‖t‖₂≤‖B‖₂/σ_min(H)，仅作纸笔推导。

### 多群体与受限场景

many 证明对非空有限群体、非空政策族、每项政策要求全部群体成本相等，强制完美当且仅当存在非零二阶子式。有限政策时即秩至少 2。证明用子式，未调用矩阵秩库。退化时选列 j，取 tᵢ=(minₖ λₖⱼ)/λᵢⱼ 即可实现。

以下为纸笔推导。部分比较时，每条边 i→k 按政策 j 传递比值 λᵢⱼ/λₖⱼ，反向取倒数。连通分量存在正解当且仅当每个闭路乘积为一，由沿路径传播并全体缩放可证。故每个分量都要有不一致闭路才能强制全体完美。

固定有限特征、每组独立任选确定性预测器时，按特征原子分区，每格报本格阳性率 p，格质量 w，得 t=∑wp(1−p)/(μ(1−μ))。反过来任何校准评分都诱导这种分区。设可达集合为 Tᵢ，D=0 时存在非完美解当且仅当 α₁T₁ 与 α₂T₂ 共享正值。未枚举分区。

### 复查及验证

alphaXiv 按 Pleiss、group-specific、equal-cost constraints、singularity、近似校准和修正反例等线索查询。[FACT](https://proceedings.mlr.press/v119/kim20a.html) 表 1 涉及放松的等错误率，定理 1 固定两个分数箱。[Smola 等](https://arxiv.org/abs/2605.09221v2) 附录 C 定理 C.1(ii) 已讨论等类均值下的近似界，引用了 Pleiss 定理 9。不能把一般的线性化或近似界当作新发现。Europe PMC 精确短语组合、Crossref 标题检索未定位该问题的勘误。OpenAlex 共享配额耗尽，Semantic Scholar 返回 429。未查全引用，不能确认首创。

专题构建 lake build LeanSmallProblems.CalibrationBounds 通过。抽查 merged_iff、gap_zero、distinct_scores、bias_le、stability、rate_control、sharp、rational_matrix、theorem9_zero、many、optimal 的公理，均只用标准三公理。新增结果待独立复核。
