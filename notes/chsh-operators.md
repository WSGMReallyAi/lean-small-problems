# 从任意维对易算符到一个两量子比特态

[压缩与三人判据查重](chsh-priority.md) · [平面方向推广](chsh-plane.md) · [原逐输入问题和三人反例](chsh-quantum.md) · [文献比对](chsh-literature.md) · [任意平面方向的限制](chsh-directions.md)

## 在 Lean 中验证的范围

取任意实内积空间 H，单位向量 w，自伴压缩 A,D，以及两族自伴压缩 Bᵢ、Cⱼ。Alice 使用 A,D。映射 L:J→I 与 R:K→I 分别指定两族设置的所有者，不要求单射、满射、有限或可数。不同方的算符对易，同一方的不同设置无对易要求。每个标签表示可单独选择的测量。只指定下列投影，每个标签给出一个数。

    M=(A+D)/2，N=(A−D)/2，
    uᵢ=⟨w,Bᵢ M w⟩，vⱼ=⟨w,Cⱼ N w⟩，p=(1+⟨Aw,Dw⟩)/2。

**充要条件**。存在共同 p∈[0,1]，使得

    uᵢ² ≤ p，vⱼ² ≤ 1−p，
    (1−p)uᵢ² + p vⱼ² ≤ p(1−p)  对所有 L(i)≠R(j)。

固定 p 时同样充要。任意原模型都能压缩到四维实空间，保留所有 u、v 以及 p。Alice 的两个新观测量为 cZ±sX，c=√p，s=√(1−p)。至多一个接收者用到第二个量子比特，其他接收者只用标量压缩，即与态无关的局域随机输出。这个结论不保证保留未指定的其他相关值。若要求同一物理测量在两列中重复使用，还要额外强制算符相等，当前定理没有这种约束。

| 源码 | 核心声明 |
| --- | --- |
| [CHSHOperator](../LeanSmallProblems/CHSH/Operator.lean) | Model、Hits、Allowed、gap_le、gap_cross、necessary |
| [CHSHQubit](../LeanSmallProblems/CHSH/Qubit.lean) | alice、bob、coin、state、response、separate |
| [CHSHRealization](../LeanSmallProblems/CHSH/Realization.lean) | Small、realize、compress、attains_iff、quantum_scores、quantum_triples |
| [CHSHFamilies](../LeanSmallProblems/CHSH/Families.lean) | envelopes_iff、families_iff |
| [CHSHBias](../LeanSmallProblems/CHSH/Bias.lean) | augment_hits、compress_means、flagged_iff、branch_hits、sign_weights |

## 必要性直接允许一般压缩

即使 A²,D² 不等于单位也可以不用扩张或谱分解。令 g_A(z)=‖z‖²−‖Az‖²。对与 A 对易的自伴压缩 B，把 A 的压缩性用于 z−B²z，得到

    2g_A(Bz) ≤ g_A(z)+g_A(B²z)。

故 g_A(Bⁿz) 为有上界的凸序列，必不增。把 A 的压缩性再用于 Bw±Cw，得

    |⟨Bw,Cw⟩−⟨BAw,CAw⟩| ≤ g_A(w)。

对于分属两方的 B,C，利用 BC=CB 消掉交叉项。记 e=(g_A(w)+g_D(w))/4，P=BMw，Q=CNw，则

    ‖P‖²+e ≤ p，‖Q‖²+e ≤ 1−p，|⟨P,Q⟩| ≤ e。

所以 ‖αP+βQ‖² ≤ α²p+β²(1−p)。与单位向量 w 取内积给出所需椭圆。代码单独证明个体界，即便另一列为空也适用。

## 充分性的四振幅构造

将 u 除以 c、v 除以 s 得 zᵢ、xⱼ，退化轴取 0。异主满足 zᵢ²+xⱼ²≤1。若某一对之和超过 1，两者一定同主，而且所有超过 1 的对只能来自同一个接收者。否则交换两组的第二项后相加即矛盾。

令 Z₀ 和 X₀ 为两列平方各自加入 0 后的上确界。取 r=min(Z₀,1−X₀)、t=1−Z₀。构造实单位向量

    w=(a,0,b,d)，a=√((1+√r)/2)，b=√t/(2a)，d=√(1−a²−b²)。

直算 Alice 两个 Pauli 方向的均值平方分别为 r、t。对第二比特的测量 gZ+hX，g²+h²≤1，对应两个方向相关值的系数向量分别为

    (a²−b²+d²,−2bd)，(2ab,2ad)。

其长度平方恰为 1−t 和 1−r，覆盖两列的全部目标。每个测量只需取与对应系数向量平行的向量即可，零长度也已处理。非特殊接收者的 zᵢ²、xⱼ² 分别不超过 r、t，直接缩放单位算符即可。因此构造从一开始就保证异主对易。四个实坐标按 00、01、10、11 排列，源码显式给出两个张量因子上的作用。

## 任意多个设置仍只需三名接收者

先要求所有目标绝对值≤1，以排除实数上确界被全定义化时无界族的歧义。对每位接收者分别取两列绝对值的上确界，空列为零。`envelopes_iff` 表明可以用这两个数替代该接收者的所有标签。交叉不等式中的系数非负，故单调且在上确界处仍成立。再调用原来的闭区间三人判据。`families_iff` 的每个子问题包含所选接收者的全部标签，可以各自使用不同的态、测量和 p。允许重复选人以覆盖少于三人的情形。原来的三人反例说明一般不能减到两人。

## 同时保留 Alice 的两个边缘均值

设 s₀=⟨M⟩、t₀=⟨N⟩，原测量均值为 s₀+t₀、s₀−t₀。每列添加一个标签，目标分别为 s₀、t₀，两位虚拟所有者彼此不同且不同于原接收者。应用同一个 Allowed 判据即可。

必要性取两项均为单位算符。充分性中两位虚拟所有者各只占一列，因而不会是特殊接收者，压缩后只能使用标量 a、b。删掉两项后 s₀=a⟨M⟩、t₀=b⟨N⟩，且 |a|,|b|≤1。用独立共享符号 σ、τ，均值为 a、b。将 M,N 改为 σM,τN，并相应给 B、C 两列输出乘 σ、τ。这只会交换或反号 Alice 的两个测量。每个分支保留 u、v 和 p，平均后 Alice 的两个边缘均值也正确。这里允许额外共享经典随机性。

`Flagged` 明确编码的是两比特模型和两个符号均值。Lean 验证了参数等价、任意原模型的压缩、每个符号分支及每个二点混合的权重公式。把两次独立抽样组装成概率空间、或把经典寄存器写成更大的密度矩阵未另行形式化。

## 解释边界与验证

Lean 的输入为任意实内积空间上的向量态及对易算符。复空间取内积实部即落入上述实模型，复自伴算符的上述期望不变。混态可纯化，有限维亦可直接在 Hilbert–Schmidt 空间上让算符左乘、以密度矩阵的平方根为单位向量。输出的实矩阵也给出复两比特实现，压缩 T 对应二值 POVM (1±T)/2。这些标准模型转换是数学解释，未另行形式化。没有假设给定相关表的其他条目，也没有对任意方向或任意多结果作同一断言。

五个新增模块均无 sorry 或 native_decide。全仓 lake build 通过，原 Erdos677 开放问题警告仍在。导入后 56 个新增引理和定理的 #print axioms 均仅有 propext、Classical.choice、Quot.sound。Lean MCP 已做诊断并核验 families_iff、compress_means。未运行枚举。尚待独立复核、人工核对与文献查重。
