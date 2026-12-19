# 两段串的变化间隔与随机矩阵幂差引理

2026-12-19 检索记录 · [投稿稿件](gill-variable-paper.pdf) · [Lean 版本和复现](gill-growth.md#最优分差与幂差加强)

## 结论及判断标准

在本轮查到的公开材料中，未见下列两个完整命题，也未找到可不加新论证直接推出它们的结果。此结论不能证明首创性。最值得强调的是小周期表与全时间估计同时成立，以及用两个相反方向的等长竞争串得到对变化间隔统一的二阶估计。

1. 对每个 $k$ 阶行随机矩阵 $P$，先取一个正整数多重集，长度之和至多 $k$。对每个正公倍数 $d$ 和每个 $t\ge0$，有 $\|P^t(P^d-I)\|_{\infty\to\infty}\le 16386 k^7d/(t+1)$。查重时也把常数不同、维数损失为任意固定多项式、但足以给出同阶自动机下界的版本列为重点。
2. 对任意固定上限 $0<\delta_0<1$，同时对所有 $n\ge1$、$0\le\delta\le\delta_0$ 及含不同字母 $a,b$ 的有限字母表，$A_{P,\delta}(a^nb^n)\asymp_{\delta_0}F(n\sqrt{\delta})$，其中 $F(x)=\log^2(e+x)/\log\log(e^e+x)$。还检索了固定间隔、有界状态临界尺度、固定状态最优分差以及有限长度的一元计数问题。

## 自动机与计数

| 一手来源与定位 | 已有结果及区别 |
|---|---|
| [Gill v4](https://arxiv.org/pdf/2402.13376v4)，定义 1.1–1.3、2.1–2.2，问题 1.4，命题 4.8，§6.2 | 原文已有两段串的零间隔结论及固定状态最大分差函数。命题 4.8 所列常值映射使所有以 1 结尾的串同分。[主页版本](https://nowheredense.github.io/PFAcomplexity.pdf)命题 4.11 同样取常值。投稿稿直接证明两状态定量结论，避免依赖这一步。 |
| [Kjos-Hanssen v1](https://arxiv.org/pdf/2607.26275v1)，定理 1.2、评注 5.4 | 每个非空串零间隔至多三状态。构造给出指数小的分差，作者明确区分正间隔和最大分差问题。第三版第 1 页“仍开放”的表述须更正。原结果与变化间隔分类相容。 |
| [Mereghetti、Palano、Pighizzini](https://www.numdam.org/item/ITA_2001__35_5_477_0.pdf)，引理 2.6、定理 2.7–2.8 | 遍历类周期之和至多为状态数，孤立切点一元语言最终按其最小公倍数重复。引理 2.6 的证明依赖幂的极限。这里要在给定时刻控制所有初态的分差，且参数可以随长度改变。 |
| [Milani、Pighizzini](https://doi.org/10.25596/jalc-2001-481)，仅核到摘要 | 区分确定化后的周期部与初始路径。仅依赖状态数的初始路径上界失效，不能推断在给定隔离度时也失效。 |
| [Gainutdinova、Yakaryılmaz v2](https://arxiv.org/pdf/1502.01462v2)，定理 7、8 | 定理 8 直接使用初始等概率选择素数模环，定理 7 针对特定无限承诺问题。旧笔记将 v2 的定理号写成 4.2–4.3，此处按实读 PDF 更正。本文只在半径 $O_{\delta_0}(1+n\sqrt\delta)$ 内使用这种测试。 |
| [Grossman、Gupta、Sellke v3](https://arxiv.org/pdf/2304.01438v3)，定理 1.5、定义 4–5、引理 3.1–3.4 | 伪确定近似计数中运用混合周期。按其记号，$n$ 为状态数。引理 3.4 在 $T'>n^{33}$ 后长度为 $n^5+1$ 的窗口，按返回点及已揭示的行程条件化，得到逐点支配一个周期分布序列的 0.03 倍。0.03 是覆盖比例，不能解读为总变差至多 0.03。各 $m_v\le 10n$ 与一张周期和受限的全局表仍有距离。 |
| [Xu、Regan](https://arxiv.org/abs/2612.21244)，摘要及主问题 | 存在两个难以用确定型自动机分开的等长词。模型、输入选择和目标量词都不同。 |

## 矩阵与算子

| 一手来源与定位 | 已有结果及区别 |
|---|---|
| [Bouabdillah、Le Merdy v2](https://arxiv.org/pdf/2203.05373v2)，定义 2.1、定理 2.10 | 最接近的抽象形式。取 $E$ 为全部 $d$ 次单位根，$\prod_{\xi\in E}(\xi I-P)=\pm(P^d-I)$。Ritt 型预解式条件等价于幂有界且带该多项式的幂差为 $O(1/t)$。定理本身不给随机矩阵选出小周期表，也未给出这里关于 $k,d$ 的统一常数。 |
| [Szehr、Reeb、Wolf v2](https://arxiv.org/pdf/1301.4827v2)，定理 IV.3 | 到渐近演化的非渐近收敛界，依赖去除外围谱后的谱半径和极小多项式。谱半径可任意接近 1。 |
| [Vadhan、Zhang v1](https://arxiv.org/pdf/2607.11333v1)，定理 1.5–1.6 | 给定周期 $p$ 的旋转拉普拉斯谱、周期性比值与不交近周期分量。所控制的量不同，不能直接转化为对任意复列的幂差估计。 |
| [Baranov、Zarouf v1](https://arxiv.org/pdf/1310.1182v1)，§1.2.2 式 (1.3)；[Spijker](https://doi.org/10.1007/BF01933268) | Dolzhenko–Spijker 有理函数导数不等式可替换有限傅里叶和迹估计，条件是已取得统一残差界。将末步归入经典分析，避免把一般的系数估计当作首创。 |

两个反例有助于分辨结论。取 $P=\left(\begin{smallmatrix}1-\varepsilon&\varepsilon\\0&1\end{smallmatrix}\right)$ 且 $\varepsilon=1/t$，第 $t$ 步仍有约 $1/e$ 的质量未吸收。取两个状态间以概率 $1-\varepsilon$ 交换、以概率 $\varepsilon$ 自留的链，虽为非周期，单步幂差范数为 $2(1-\varepsilon)|1-2\varepsilon|^t$，取 $\varepsilon=1/t^2$ 时趋于 2。因此既不能假设已经混合，也不能只取实际遍历类的周期。

## 查重后新增的推论

- 对单位向量 $v$ 和坐标行 $e_i^\top$，取 $f(z)=z e_i^\top(P^d-I)(I-zP)^{-1}v$。分子分母次数至多 $k$，圆周上非奇异点由 Lean 残差界得 $|f|\le8193 k^6d$，剩余点均可去。应用上表式 (1.3)，$f'$ 的第 $t$ 个系数至多 $8193 k^7d$，故矩阵估计常数减半。这是检索时的常数。现已把残差常数降到 897，有限傅里叶法给出 1794，Lean 同时核验了 8193 的推论。若改用同一解析捷径可得幂差常数 897，该捷径仅作纸笔证明。
- Gill §6.2 的固定 $k\ge2$ 最优分差满足 $\gamma^k(a^nb^n)=\Theta_k(n^{-2})$。下界用两状态机，补不可达状态。上界将必要条件对所有小于实际分差的间隔取极限。现已在 GillOptimal 与 SourceAudit 中分别证明并核对矩阵形式。

## 覆盖范围与盲点

Exa 共 51 组检索，返回 381 条记录，按 URL 字符串去重为 240 个地址，含同文异版、元数据页和无关条目。统计的是检索命中，未逐篇通读 240 篇。另用 alphaXiv 检索预印本，核对作者主页、arXiv 版本、NUMDAM 原文，使用 Crossref 核对出版信息。查阅 OpenCitations 的部分引文数据，另按论文名、编号和作者追踪后续工作。Consensus 要求重新认证，OpenAlex 引文列表和 Semantic Scholar 接口限流，Liner 检索额度不足。引用链未穷尽，可能漏掉未收录论文、旧会议版本、学位论文和使用其他术语的结果。

检索入口包括 probabilistic automatic complexity、gap structure function、unary probabilistic automata、initial path、isolated cut point、pseudo-deterministic counting、Markov chain periodic decomposition、finite-time approximate periodicity、stochastic matrix powers、Karpelevič、Katznelson–Tzafriri、Ritt E、Kreiss、Spijker、rational Taylor coefficient。稿件以具体定理和量词陈述贡献，避免绝对优先权宣称。
