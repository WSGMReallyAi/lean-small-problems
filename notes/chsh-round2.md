# Clifford 单接收者压缩分类 · 第一轮审稿回复

[第二版 PDF](chsh-review.pdf) · [LaTeX](chsh-review.tex) · [首版 PDF](https://github.com/WSGMReallyAi/lean-small-problems/blob/11ce5111277d71d2bbe75037c69ff29abcf9a5ee/notes/chsh-review.pdf) · [Lean 声明原始输出](../scripts/chsh/statements.txt) · [公理输出](../scripts/chsh/axioms.txt)

## 复核范围

用户提供了对 Review Draft 01 的独立 AI 审稿报告。复核者重算了三维加权界、四维三阶项、显式张量例子和局部归约，未发现致命错误或重大数学缺口。对数学正文建议小修，对完整稿建议修改后再审。复核者未联网、未读取代码、未运行 Lean。以下文献核对、形式化及第二版修订由原工作方完成，不计为第二次独立复核。未向外部联系人发送材料。

## 逐项处理

| 审稿意见 | 第二版处理 |
| --- | --- |
| 量词、张量模型与式 (2) | 第 2 页明确例外接收者随表选定，整表共用。输入只要求对易，无固定张量分解。第 3 页区分新构造的 Hilbert 空间和可能非完备的输入空间，给出主动端的明确回复向量。 |
| 限制式 (4) 的适用范围 | 第 4 页在公式前列出对角或不同所有者两种情形。随后只通过双线性扩到 W×W 及 Uₖ×W。投影收缩写成单独的范数不等式，正交性用在投影之前。 |
| 三阶项 | 第 8 页保留试验态与矩阵，加入 K、L、A₀、A₂ 及两步展开，展示二阶抵消。用 (I±P)/2 给出代数分解。 |
| 删除锥反射 | 第 9 页采纳审稿建议。先处理全族中存在任意正交对的情形，其余情形经定向后两两严格正内积，局部中心的投影不可异号。Lean 仍按锚点是否有正交邻居分类，其他方向间还可能正交，因此保留原有的反射证明。 |
| 基础例子与稳定性 | 第 11 页加入任意两轴、等正内积三轴和任意小球冠内的四条独立轴。第 10 页的显式反例保留。补证普遍标量近似界，见下。 |
| 文献 | 第 12–15 页加入从通用克隆到三正交轴反例的归约、猜测基准的直接计算、非对称克隆、广播、通道兼容性、spin 系统与矩阵凸性。参考文献增至 17 项，保留原编号 1–9。 |
| 完整 Lean 输出 | 附录 A 对照正文与宇宙。附录 B 提供构建、输出和比对命令。附录 C 排印六个主要类型。另附完整 UTF-8 输出，含审稿人点名的定义和四项定理的 #print，便于逐行核对。 |

## 从审稿建议得到的补充结论

若某单位 z 满足所有标签的 |⟨z,uᵢ⟩|≥p，0≤p≤1，则任意可行表 t 都可在原态空间、原 Alice 表示上重现 pt，且所有接收者均为标量。只需换到 Γ(z) 的一个单位本征向量上，再逐标签选标量。最坏逐项误差至多 1−p。此结论 [Strategy.scalar_approx](../LeanSmallProblems/CHSH/SpinApprox.lean) 已在 Lean 证明，不假设方向秩、标签基数或空间完备性。

对审稿人给出的 e₁ 与 (e₁+εeⱼ)/√(1+ε²)，j=2,3,4，0<ε<1，四轴独立，均在开 45° 球冠内。由原定理仍有不可压缩表。另一方面取 p=1/√(1+ε²)，任何表到压缩集的最大范数距离至多 1−p≤ε²/2。因此对所有此类独立四轴不存在统一正的距离下界。这个具体族和最终关于 ε 的化简为纸笔推论，不声称求得每个方向族的最优近似误差。

## 原文与归属

本轮用 Exa 检索 universal cloning、state-dependent cloning、channel compatibility、broadcasting、spin operator systems、matrix convexity 及勘误。以下为原文核对和数学归约，沿用[首轮检索记录](chsh-review.md)。仍未定位到蕴含完整四项等价的先例。未做商业论文库文本比对，未确认优先权。

- **[1]** [Schleppy–Soljanin v1](https://arxiv.org/pdf/2608.17201v1) 的定义 5 及随后公式给出设置与选人概率的乘积。第 15 页定义去掉一人后裁判与余者解耦的基准，定理 III.2(4) 和 IV.1 给出超越此基准的现象和三 Pauli 轴等权 5/6 结果。固定空间模型中就这些逐项相关而言，余者的乘积期望可由标量重现，反过来可以另附独立旁观系统。文中给出了 1/2+√6/8 的基准，第二版第 12 页用分支式和 Cauchy–Schwarz 直接复得。固定乘积权的最优值不自动决定所有独立目标的可行性。
- **[8]** [McNulty–Facchi–Pascazio v1](https://arxiv.org/pdf/2611.06592v1) 的式 (34)–(36) 直接属于命题 3。修订稿明确引用该命题。其对象为固定 Pauli 族上的带符号谱优化，本文允许接收者回复改变。一般情形下，从支持函数得到闭凸包还需处理如何恢复单个分支。
- **[10]–[13]** [Bužek–Hillery](https://arxiv.org/pdf/quant-ph/9607018) 第 III 节及 [Bruß 等](https://arxiv.org/pdf/quant-ph/9705038v3) 式 (13)–(16) 给出对称通用克隆的 2/3 收缩、5/6 保真度。用最大纠缠态一半作输入，Alice 取转置 Pauli，两个克隆端均取对应 Pauli，六个相关值同为 2/3。保留环境并实化后仍适用。全标量副本的最小绝对值至多 1/√3，故三轴反例可由早期克隆结果直接导出。[Keyl–Werner](https://arxiv.org/pdf/quant-ph/9807010) 研究单份输出标准，[Cerf](https://arxiv.org/pdf/quant-ph/9805024v2) 研究非对称克隆信道的权衡。
- **[14]–[17]** [Heinosaari 定义 2](https://arxiv.org/pdf/1604.00775) 要求同一通道对所有输入态保持指定观测的两份统计。[Heinosaari–Miyadera 定义 2](https://arxiv.org/pdf/1608.01794v2) 要求联合通道具有指定边缘。[Bluhm–Nechita 定理 5.3](https://arxiv.org/pdf/1807.01508v3) 联系联合可测性和矩阵菱形包含。本稿的量词允许按表更换策略，同一接收者的标签无需联合可测。[Farenick 等](https://arxiv.org/pdf/2006.06810v2) 仅引用第一节术语。检索确认存在[正式勘误](https://doi.org/10.1016/j.laa.2021.11.023)，本稿不依赖任何完全序等价断言，也未用勘误内容推导数学结论。

## 形式化核对

固定提交 [d5d06cb23465afe90674fc8c58bd82d72e6d5517](https://github.com/WSGMReallyAi/lean-small-problems/tree/d5d06cb23465afe90674fc8c58bd82d72e6d5517)。首版使用的 CHSH 证明模块保持不变，新加近似模块。核对了以下区别。

1. Strategy.single 的输出先有一个 k : OnePoint I，再对所有标签限制非该所有者的回复。额外点表示全标量，空所有者集也可用。Strategy 的 A 作用在整个 E，Feasible 比较有符号相关函数。
2. Global.Small 要求存在有限维包含空间，再限制其维数。Global.Universal 本身的标签层级与原族相同，所有者用 Type 0；它并不单独表达跨所有层级的充分性。
3. compress_strategy 对输入态空间、接收者、标签和原族分别使用独立层级。Compressed 选择和 E 同层级的输出。反向可以先用 four_witness 固定一张有限表，再对任意候选层级用 resize_single 导出同层级实现的矛盾。obstruction 将该排除写成独立层级的定理。Lean 的层级多态在元层面使用，未在对象语言中声明一个量化所有宇宙的谓词。
4. [Statements.lean](../scripts/chsh/Statements.lean) 输出类型、定义及指定证明项。[Review.lean](../scripts/chsh/Review.lean) 的 168 条输出仅有 propext、Classical.choice、Quot.sound。全仓 lake build 通过，保留无关的 Erdos677 既有警告。依赖检查不替代对定义、量词、优先权及正文替代证明的独立复核。

在单独目录解压复核包的 Lean 源码，复用本机 .lake/packages 中的 Mathlib 及外部依赖，未复用项目模块的编译输出。重新构建 CHSHSpinApprox 及其本地依赖后，执行两份审计脚本，结果与包内两份文本逐字一致。该步骤由原工作方执行，未检验完全空缓存下的联网安装。
