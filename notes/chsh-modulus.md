# 四轴稳定性定理的核对记录

[研究稿](chsh-stability.pdf) · [误差模型](chsh-stability.md) · [最终定理](../LeanSmallProblems/CHSH/SpinModulus.lean) · [定义、定理类型与公理](../scripts/chsh/modulus.txt)

令 δ 是双接收者、各持一份相同至多四个原始设置的最坏最优误差。给定任意 ε ≥ 0，若这些测试中的**每张可行表**都可在 (ε/26)¹⁸ 内压缩，则任意分配下的每张可行表都可在 ε 内压缩。只保留指定的单项带符号相关值。输出策略及唯一可能活动的接收者可以依赖整张表。

## 从定理类型读量词

* `Error.FourNear` 量化任意至多四元的有限子集，原空间 E 和原始方向保持不变。不只测试一个四行策略。两人都拿所有所选设置，最多八行。层级 u 为 E 所在的层级。
* `Error.from_four` 只假定单位方向、ε 非负以及上述测试。其结论 `Error.Guarantee.{u,v,l,i}` 允许标签、接收者、输入策略空间在独立的层级 l、i、v。J 所在的层级 j 也独立。输出 `Global.Compressed` 的空间在 u。空标签、空原始族和 ε=0 都包括在内。
* `Error.stability` 使用非负可行容差的下确界定义 D₄ 和 D。`local_optimum` 和 `worst_optimum` 证明它们是最小可行容差。给定族到三维空间的宽度和到精确族的一致距离只取下确界，不需取到。
* `D₄ ≤ D` 的右侧取 v=u、l=j、i=0，从而左侧测试可直接代入。全部上界允许任意 v、l、i。这里没有断言每个固定层级的最坏误差相同。取所有输入层级的最坏误差时也有相同的界，因为上界与层级无关，且其中包括局部测试所在层级。

## 证明对应

以下模块名省略前缀 CHSHSpin。源码中定理在 CHSH.Quantum 下。

| 环节 | Lean 入口 | 检验内容 |
|---|---|---|
| 有限化 | [FourError](../LeanSmallProblems/CHSH/SpinFourError.lean) 的 Error.to_part、DoubleNear.restrict | 将有限张成空间的策略延拓回 E。压缩后限制方向并重建同一单端表。四行策略用同一接收者的已有响应填补空行，再限制回四行。 |
| 不等权接触 | [ContactGap](../LeanSmallProblems/CHSH/SpinContactGap.lean) 的 Bias.weights | 31/32、1/32 权重及 β 下界。只要求一对跨端内积的平方至少 1/16。 |
| 交替三重积 | [Blade](../LeanSmallProblems/CHSH/SpinBlade.lean) 的 Tilt.mixed_volume 和 [Gram](../LeanSmallProblems/CHSH/SpinGram.lean) | 用 Gram 多项式直接计算矩阵元平方和两组换基的因子。无须假设表示忠实。 |
| 扰动 | [Biased](../LeanSmallProblems/CHSH/SpinBiased.lean) 的 Bias.collect、[Mixed](../LeanSmallProblems/CHSH/SpinMixed.lean) 的 Tilt.det_gap、[VolumeGap](../LeanSmallProblems/CHSH/SpinVolumeGap.lean) 的 Bias.four_gap | 从可行策略得到二参数必要不等式，代入试探向量，得到 r¹⁸ ≤ 2³⁹δ。 |
| 选轴 | [Greedy](../LeanSmallProblems/CHSH/SpinGreedy.lean) 和 [Width](../LeanSmallProblems/CHSH/SpinWidth.lean) | 每步只要求找到距离大于 r 的方向。三次正交残量给体积下界。四个投影至少 2/3 的单位向量不能所有内积都小于 1/4。 |
| 拼接 | [Corners](../LeanSmallProblems/CHSH/SpinCorners.lean)、[Glue](../LeanSmallProblems/CHSH/SpinGlue.lean) | 近正交时用两个候选除以 1+τ，偏移至多 τ。其余情形用锚点定向，再投影和 Helly 拼接。 |
| 舍入 | [Rounding](../LeanSmallProblems/CHSH/SpinRounding.lean) 的 Round.bend、Round.rounding | 在中心和正交分量张成的平面内直接计算弦长。若 t²+s²=1，0≤t<q=1/√2，则 s−q≤q−t，因而弦长至多 √2(q−t)。 |
| 下确界与模量 | [Metrics](../LeanSmallProblems/CHSH/SpinMetrics.lean)、[Modulus](../LeanSmallProblems/CHSH/SpinModulus.lean) | 得出研究稿定理 A 的全部估计。Lean 取稍松的 h=(7/4)√δ，仍有 h+√(2τ)+τ≤11δ^(1/4)。 |

### 为什么常数可以从 64 降到 26

设 t=δ^(1/18)。若 t≥1/6，常值单位方向族给 d≤2≤13t。否则 w₃≤2^(39/18)t<(9/2)t（t=0 时用非严格不等式），δ^(1/4)=t^(9/2)≤t⁴≤t/216。故

    d ≤ √2 (9 + 11/216)t ≤ 13t，    D ≤ 2d ≤ 26t。

保留了原先的宽度与球冠分项界。指数和常数都未证明最优。更精确的目标包括研究稿第一页的退化四轴族，目前 D 的上下界分别为 ε²/2 与 ε¹⁸/(2³⁹·19⁹)。

## 定向查重

沿用[原定性分类的比较](chsh-review.md)，本次用 Exa 检索 Clifford monogamy、approximate broadcasting、robust quantum guessing、spherical/quantitative Helly、greedy algorithms 和 Kolmogorov widths。下面按 arXiv 原文比较。

* [Xie 等，1705.06071v2，定理 2](https://arxiv.org/pdf/1705.06071v2) 固定二体态，比较两边广播通道的平均互信息损失与量子失谐。这里允许逐表换策略，误差是相关项最大绝对差。
* [Ahmed 与 Smith，2607.08591v2，定理 11](https://arxiv.org/pdf/2607.08591v2) 讨论量子信道模拟中编码与解码序列的误差下界。其多方纠缠提取要求和给定方向上的单项压缩要求不同。
* [Suzuki，2612.05055v2，定理 1、2](https://arxiv.org/pdf/2612.05055v2) 固定维数下的最优随机存取码刚性，控制最优策略的结构。这里不假设策略最优，也不要求复原原始算子。
* [Fernandez Vidal、Galicer 与 Merzbacher，2006.09472v4，定理 1.3](https://arxiv.org/pdf/2006.09472v4) 控制凸半空间交的体积。绝对投影条件在定向前是两个半空间的并，近正交候选的排除需要另证。
* [DeVore、Petrova 与 Wojtaszczyk，1204.2290v1，定理 3.2](https://arxiv.org/pdf/1204.2290v1) 比较弱贪心算法误差乘积和宽度，涉及标准的投影与体积方法。选轴、Gram 行列式和普通 Helly 定理都不单独主张原创。

在上述范围内未定位从相同四设置测试到任意接收者误差的同量词定理。检索不排除其他表述或更强先例，不能据此认定优先权。矩层级极限仍属纸笔论证，不是这里的 Lean 前提。

## 复现

```sh
lake build LeanSmallProblems.CHSH.SpinModulus
lake env lean scripts/chsh/Modulus.lean > /tmp/modulus.txt
diff -u scripts/chsh/modulus.txt /tmp/modulus.txt
LEAN_NUM_THREADS=2 lake env leanchecker -v LeanSmallProblems.CHSHSpin{Blade,Mixed,Biased,ContactGap,Gram,VolumeGap,Corners,Glue,Rounding,FourError,Greedy,Width,Metrics,Modulus}
```

最后一行使用 Bash 花括号展开。74 条新增引理及定理的公理列表均为 propext、Classical.choice 和 Quot.sound。全仓构建另有 Erdos677 的既有 sorry，未被上述定理引用。14 个新模块的内核重放均已通过。仍需人工核对模型及独立复核。
