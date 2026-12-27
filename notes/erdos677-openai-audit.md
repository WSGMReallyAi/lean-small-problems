# Erdős 677 对 OpenAI 两组理论的适用性核对

核对对象是 [openai/math 固定提交 0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15)。以各论文的陈述、实现模块和 [Lean 目录](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/formalization.yaml) 交叉核对。仓库作者将材料定位为不同核验阶段的研究产出。以下只对使用到的具体命题作判断。

## 1. 选择算术张量几何的哪个结果

[Arithmetic tensor geometry](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026) 的共享指标结论处理放置张量、欧氏小误差与高次整除误差。677 目前的格子是互素整数。没有提供该模型所需的张量变换、范数误差和两类误差同时成立的证书。单把格子对数当成边权不足以调用该结论。

[The abc conjecture 的 Theorem B](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L171-L197) 正好给可移动的标记集合，系数高度只产生加法代价。其[张量输入](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L3497-L3513)是 adelic comparison theorem 的前三部分。只用有理点、四或五个标记、含无穷远的版本。两个平方读数来自已有的 [PellJoint.read_square](../LeanSmallProblems/Erdos677/PellJoint.lean)。这使我们可以绕开寻找第三个低次独立关系的困难。

* 固定 $\eta=1/4$ 时，[两个二次式](erdos677-moving-forms.md)同时取平方只能发生在多项式高度内，除非它们成比例或有重根。若两首项乘积非平方，即使成比例也可控制。另见[剩余分支](erdos677-moving-degenerate.md) §§1–6。
* 对四个标记，允许每个固定的 $\eta>0$ 时，[有理迹](erdos677-moving-degenerate.md) §7 进一步给严格候选的 $\log Y=o(k\log(kP))$。这里 $P\ge1,\lambda_3\ge1/P$。当 $P$ 固定为 $k$ 的幂时，消掉了原来 $k\log k$ 前的正常数。它与现有较低的高度下界之间仍有空隙，不能排除所有反例。

## 2. 外部 Lean 范围与本地桥梁

在固定版本的[范围说明](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md)、定理目录和相关源码中，未定位到直接给出 Theorem B 全部量词的公开 Lean 定理。已列出的 [EffectiveABC](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/EffectiveABC.json) 处理整数三元组。这里需要随 $k$ 及候选变化的三至四个有限根，且隐常数不能随根随意变化。

有一条更短的源码路径。[有界次数雅可比估计](erdos677-jacobian-bridge.md) §2 逐项列出定义、参数、依赖和源码位置。其证明项可在上游环境按以下方式装配，使用命名空间 OAI.NumberTheory.Vojta.Geometry。

$$
 \text{integerJacobianBound}
 \ \longrightarrow\ \text{Boundary.rational}
 \ \longrightarrow\ \text{arithLimitTheorem}.
$$

再将其与 dlogIsometry、由 tensorPrinciple 和 dlogIsometry 得出的 tensorBound 合并，调用 ArithmeticJacobian.boundedDegreeJacobianBound。上游 [RationalReduction.lean](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/RationalReduction.lean#L26-L31) 的局部项 nf 就是这一组合。[整数雅可比入口](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerBound.lean#L21-L24) 还用到 implicitWittTransition、Count.long_jets、ABC.finite_obstruction 及其与局部喷射的连接。

[TruncatedVojta 的 Comparator 配置](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/TruncatedVojta.json) 允许 propext、Classical.choice、Quot.sound。配置针对列出的最终定理，不能作为本文所用中间项的公理检查输出。上游 [Lean 4.34.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/lean-toolchain) 和 [Mathlib d13f23b](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/lake-manifest.json) 与本项目的 Lean 4.37.0-rc1、Mathlib 31ce06e 不同。本次未切换项目工具链，未导入上游库，未独立构建上游证明或运行其 Comparator。源码中能找到证明项，实际传递公理仍需在其原环境检查。

**已核验的本地范围**包括以下模块。

| 模块 | 证明范围与依赖 |
|---|---|
| [MovingRadical](../LeanSmallProblems/Erdos677/MovingRadical.lean) | 逐素数平方整除、单平方和两平方覆盖三个因子。复用 Mathlib 的素数幂互素与有限乘积。 |
| [MovingForms](../LeanSmallProblems/Erdos677/MovingForms.lean) | 条件接口 Moving e。复用 PellJoint.read_square，将 (M) 的指数化特例传到实际 Pell 读数。也核验了结式为零时的三个因子构造，含大点上格值非零的论证。 |
| [MovingTrace](../LeanSmallProblems/Erdos677/MovingTrace.lean) | 复用 Mathlib 的 Chebyshev.S_sq_add_S_sq、C_eq_S_sub_X_mul_S 和 radical_mul_dvd 等，核验迹的平方恒等式、清分母与四标记的根基界。 |

Moving e 是定理参数，未增加公理。$H_3,H_4$ 用各因子系数绝对值和加一后相乘，故至少为二，控制乘积的系数范数。(M) 取 $\eta=1/4$、乘四、指数化并放大统一自然数 $e$ 就给出 Price。Lean 从这两个特例推出明确幂 $e+2$ 的界。实际外部常数没有数值化。上游雅可比估计到 (M)、几何分支分类、渐近取参与最终高度界是纸笔推导。

## 3. 合成算术上同调为什么暂不接入

[第一册定理 13.17](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9188-L9246) 的森林公式有对应的 [Agrees.rr_univ](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/SlotStat/Agrees/Formulas.lean#L185-L191)。它要求 Agrees 及图无环，轴的长度和边的能量还来自特定的算术数据。677 没有给出这类数据。即使舍去上同调解释，只把匹配多项式与行列式等同，也会遇到以下反例。

取四环 $K_{2,2}$，各宽为二，边权均为一，对角为宽、相邻元为负一。常数向量属于矩阵的核，行列式为零。带符号匹配和为 $2^4-4\cdot2^2+2=2$。因此这个推广在抽象带权图上为假。该例没有声称原题已存在真实碰撞。实际上，只要有两组不共边的完美匹配，两组的并就是若干个偶环，不能把整图当森林。原题中[已经建立的有限割条件](../LeanSmallProblems/Erdos677/PacketCapacity.lean)保留原来的边集和权重，无需另构算术框架。

[第二册的张成证书](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L30445-L30460) 有 [spans_of_plateau 与 certificate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Spanning/Screen.lean#L260-L296)。应用到乘积曲线的 Jacobian 还需构造 Kummer 序列和 Selmer 商，证明相邻两层阶数相等。即使得到有理点的张成结论，仍需从群的张成元回到曲线的整点。第三册的 [Relative central volume](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/build/main.tex#L280-L299) 比较有几何同源及秩条件的两族阿贝尔簇，未提供所需的单个整数高度界。均未引入依赖。

## 4. 剩余问题

对真实碰撞取 $P=\max(1,\lambda_3^{-1})$。[有理迹界](erdos677-moving-degenerate.md) 在 (J) 下迫使高处的第三条短行比固定的 $Y^{-c/k}$ 还短，但不能排除格中确有这样的行。低处还要处理 $\log Y=o(k\log k)$ 与六频排除范围之间的区间。先检验三条独立短行的行列式下界能否迫使 $\log P=O(\log k+(\log Y)/k)$，才能把上述条件性限制转成对高处所有孤立候选的排除。
