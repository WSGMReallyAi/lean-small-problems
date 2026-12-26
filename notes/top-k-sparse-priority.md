# 有序前缀下随机单赢家稀疏极限的查重记录

检索日期 2026-12-26。目标为[一般上界](top-k-random-upper.md)和[首阶变分式](top-k-sparse-transfer.md)。n 是候选人数，k 是每张票给出的有序前缀长度。票内有序，未报之间不可比。规则看整份报告获得任意单赢家分布，按最坏相容度量的期望总成本比评价。令 y 为报告比例的下限，F_R(1−y) 是在所有 k/n≥y 的有限规模上的上确界。

## 核对结果

| 原文 | 核对到的范围 | 与这里的关系 |
| --- | --- | --- |
| [Gross、Anshelevich、Xia，AAAI 2017，Theorem 1](https://ojs.aaai.org/index.php/AAAI/article/view/10587) | 少于一半时给出 3−2/⌊n/k⌋ 下界，选票分成互不相交的候选人簇 | 已有分组方法。在 y→0 时给出系数上界 2。不能把分组本身列为创新 |
| [Kempe，arXiv:1911.08129，Theorems 1.3、1.4、6.1](https://arxiv.org/pdf/1911.08129) | 有序前 k 名的确定性界和随机首选 3−2/n | k=1 的精确界已有。固定 k=1 的系数为 2，不能换成所有规模的上确界 |
| [Charikar、Ramakrishnan，arXiv:2111.03694，§5.1、Propositions 3、4 和 Definition 5](https://arxiv.org/pdf/2111.03694) | 完整排名偏置度量、单个相容度量的替代及二值半径族 | 半径表示、最坏世界的线性约束和二值测试均有先例。不能从完整排名的二值测试推出任意截断长度都可无损二值化 |
| [Sun、Zhu，arXiv:2607.03564v1，Theorems 5、6、Proposition 1、§5](https://arxiv.org/pdf/2607.03564v1) | 同一有序前缀。定理 5 固定选票与机制，最大化半径。定理 6 限于 k≤2。命题 1 是循环票的最优值 3−k(2n−k−1)/(n(n−1)) | 最接近。命题 1 后明确排除把循环票当作普遍最坏的推论。§5 保留 k>1 的全局求值。循环票稀疏系数同为 2。本文使用该文给定票型的偏置表示 |
| [同一编号 v2](https://arxiv.org/pdf/2607.03564v2) | 题名改成 Deterministic Metric Distortion of Top-2 Voting | 研究确定性前两名，不能引用 v2 支持 v1 的随机命题 |
| [Anagnostides、Fotakis、Patsilinakos，arXiv:2107.02489，§4–5](https://arxiv.org/pdf/2107.02489) | 有限排序信息下的确定性界，另讨论抽样获得信息 | 抽样查询与固定前缀上的最优抽签有不同量词 |
| [Cai 等，arXiv:2609.08259v2，Theorem 1、§6](https://arxiv.org/pdf/2609.08259v2) | 完整排名 2.1248 上界，特定稳定规则族的 2.1232 障碍 | 完整排名约束不能施加给不可比的未报者，规则族障碍不能当作所有机制的下界 |

检索时也排查了[效用型前 t 名](https://ijcai.org/proceedings/2022/17)、[有界随机性](https://arxiv.org/abs/2602.08871)、[随机大小稳定抽签](https://arxiv.org/abs/2608.29308)、[名单压缩](https://doi.org/10.5281/zenodo.25117691)、[两名候选人的抽签](https://arxiv.org/abs/2611.39974)、[四人完整排名数值证书](https://github.com/nicholsl/metric-distortion-m4-proof)。名单长度、抽签支持大小、稳定性参数和报告长度不是同一个变量。部分外围材料只查到摘要或既有核验记录，详见[上轮文献记录](top-k-literature.md)。

## 检索边界与建议表述

使用 Exa、alphaXiv 和论文原文。组合检索 randomized metric distortion、top-k / top-t voting、truncated / partial / incomplete rankings、3 − k/m、fraction of candidates、ordered prefixes、biased metrics、logarithmic bound、2/e、first order、cyclic profile、Sun Zhu、Gross Anshelevich Xia。针对 arXiv、Zenodo、GitHub、OpenReview 另检。Elicit 接口提示当前套餐无 API 权限，没有用它的返回作依据。

此次未检出同一模型下同时覆盖任意有限规模的对数上界、稀疏极限的复制与补票变分式、任意多个零点二值攻击系数 1，或共同遗漏参照名下的覆盖率不等式。已有定理给出的也是 3−Θ(k/n) 形式的**下界例子**，与证明整个上确界到 3 的差为 Θ(y) 有区别。共同半径在所有票上一致是原模型要求。可能新增的部分在于如何借此推出跨票约束和全局界。未检出同式不能排除其他术语、未索引手稿或独立并行研究。上述优先权判断不构成对新证明正确性的独立复核。
