# 三维 Clifford 加权平方界与球冠压缩

后续[形式化进展](chsh-closure.md)已涵盖几何判据、递归分支实现、任意独立四轴的物理反例与有限维方向环境下的总分类。本文保留原推导和当时的验证范围。

接续[球冠判据](chsh-cap.md)、[四轴体积项](chsh-volume.md)和[支持公式](chsh-support.md)。[英文证明稿](chsh-three-proof.md)给出从算符到不等式、从不等式到分支、从分支到双比特实现的推导。第一步已在 Lean 中证明，后两步是纸笔证明。尚待独立复核，未确认首创性。

## 结论和适用范围

Alice 选单位向量 nⱼ，观测 Γ(nⱼ) 线性、自伴并满足 Clifford 反对易关系。标签 j 属于 o(j)，接收者使用自伴收缩 Bⱼ，与 Alice 对易，异主对易，同一人的不同标签可不对易。单位态 w 给出 tⱼ=⟨Γ(nⱼ)w,Bⱼw⟩。允许复 Hilbert 空间实化。设 μⱼ≥0，

    M = Σⱼ μⱼ nⱼ nⱼᵀ，  τᵢ = Σ_{o(j)=i} μⱼ。

在三维方向空间，每个量子策略都有

    Σⱼ μⱼ tⱼ² ≤ max(‖M‖op, supᵢ τᵢ, Σⱼ μⱼ / 2)。                  (1)

方向和权重逐标签独立。态空间无需有限维、可分或完备。Lean 给定一个非负 h 同时控制右侧三项并推出左侧 ≤ h，含 h=0。对任意标签集合要求每个有限子集都满足同一个 h 的三个上界，得到非负项族可求和且和 ≤ h。这允许任意基数的接收者和标签。有限总质量的离散权重只有至多可数个非零项，未处理无原子积分。对无穷表也可直接用所有有限支撑权重逐个测试。

若每条轴与某单位 z 的内积绝对值至少 1/√2，则 Σ μⱼ/2 ≤ ⟨z,Mz⟩，最后一项可以删去。此时剩余的全部平方测试在三维恰好刻画可实现的相关表。只要求复现这些相关值，未要求保持原态或联合分布。对任意方向维数，同一组测试在球冠内恰好刻画单分支表。四维量子表可以违反这组测试，见[四轴反例](chsh-volume.md)。

## 两处简化

1. **极点与投影。** 固定接收者空间 Uᵢ=span{Bⱼw | o(j)=i}。令 fᵢ(n) 为 Γ(n)w 在 Uᵢ 上的投影。用 ‖fᵢ(nⱼ)‖² 控制同主的 tⱼ²，使目标成为正半定块 Mᵢ 的线性函数 D。归一到 h=1。若 D>1，统一乘 (1+D)/(2D) 后仍有违反，总迹严格小于 2。固定缩放后的各块迹，松弛块 I−Σ Mᵢ 的迹超过 1，秩至少二。再有两个秩至少二的块就产生六个无迹扰动参数，和落在五维空间，和为零的非平凡扰动否定极点。于是最多留一人 k 有高秩块。其余每人只取相应秩一方向的投影向量，令它们张成 L。用 g(n)=P_L Γ(n)w 和 d=Σₐ Γ(eₐ)g(eₐ) 得到 ‖w−d‖²+Tr(g* g)=1。旁观块的贡献由 g 控制，k 只额外使用至多 Tr(Mₖ)‖w−d‖²。整个证明只用了有限维投影，省去了原稿的联合谱条件化。
2. **平方表与单分支。** 有限标签下，去掉总迹项后的所有平方测试由凸分离等价于存在 X≥0、λᵢ≥0，使 Tr X+Σλᵢ≤1 且 tⱼ²≤nⱼᵀXnⱼ+λ_{o(j)}。设 b=Σλᵢ。若每人至多 b/2，把 b 全加到 zzᵀ 方向。若有唯一 k 超过 b/2，把 2(b−λₖ) 加到 zzᵀ，只为 k 保留 2λₖ−b。每个标签右端都不减。对新矩阵 Y，定向后 Gram 矩阵逐项非负，用 Hilbert–Schmidt 内积的 Cauchy 不等式和分离定理找到同一个 r，使 ‖r‖²≤Tr Y 且 ⟨nⱼ,r⟩≥√(nⱼᵀYnⱼ)。这就给出单分支条件。详见英文稿定理 2，含无穷标签紧性和 Pauli 实现。

一个直接推论是，对所有归属分配，**单分支的逐坐标平方表集合凸，当且仅当存在 45° 闭球冠定向**。必要性只要把全部轴复制给两人，分别让两人独享全 1 表，另一人的目标为零。平方表中点要求每个 tⱼ²=1/2，至少一整份是标量，从而给出球冠中心。原始相关值的中点只有 tⱼ=1/2，原表混合的必要性仍用[接触方向论证](chsh-cap.md)。这一推论是几何命题，未将任意维的量子表等同于单分支。

## 查重与归属

本轮用 Exa 和 alphaXiv 追查 qutrit POVM、固定迹扰动、实分块半正定约束、steering 推断方差、相关矩阵、Clifford 加权猜测、测量兼容性、非凸二次优化的精确松弛与多播波束成形。以下结论区分直接推论、特例和邻近方法。

- [Chiribella，定理 1、推论 1 式 (14)、推论 2 式 (21)](https://arxiv.org/pdf/2311.10929) 的实分块秩界**直接蕴含**本次用到的三块秩障碍。固定其余块，只让两个接收者块和松弛块变化，固定三块的和与前两块的迹，第三个迹自动固定。全局极点在此切片仍是极点。式 (21) 的右侧为 3×4+1×2+1×2=16，若三块秩都至少二，左侧至少 3×2×3=18。应明确引用这一先例。Lean 自行证明了所需特例。
- [Oszmaniec、Guerini、Wittek、Acín，引理 7、式 (38)–(42)](https://arxiv.org/pdf/1609.06139) 对三个迹为一的复 qutrit 效应证明极点是秩一投影测量。(2,2,2) 的无迹支撑扰动使用 3+3+3>8 的维数比较。实对称版本用 2+2+2>5。这里有任意多块、各迹未必相同且松弛块可有大于一的迹。扰动思路已有明确先例。
- [Reid，结果 (3)、(4)，式 (13)、(18)](https://arxiv.org/pdf/1310.2729) 已有多接收者推断方差及相关值单配关系。对三个接收者各测同一组三条正交 Pauli 轴，式 (13) 给三个归一化推断方差之和至少 3。用二值回复 Y 的估计量 tY，均方误差为 1−t²，最优推断方差至多此值，故九项 Σ t²≤3。二值回复可由效应 (I±B)/2 获得。由 Cauchy 推出 [CHSHTight.many](../LeanSmallProblems/CHSHTight.lean) 的该正交特例。此处九项若各取 μ=1/3，则总质量为 3，(1) 给右端 3/2，不能把这个特例当作 (1) 的直接重述。
- [Schleppy–Soljanin，定义 5、定理 IV.1](https://arxiv.org/pdf/2608.17201) 的一人一次猜测游戏已有 Pauli 三轴 5/6 结果。其选人概率与设置概率相乘。本题的权重可逐标签独立取值，且测试对象为平方相关值。固定 Pauli 支持函数和两人各两设置的工作见[此前逐项比较](chsh-support.md)。
- [Li 等](https://arxiv.org/abs/2406.13290) 研究三比特相关矩阵与 steering。[Bluhm、Jenčová、Nechita](https://arxiv.org/abs/2011.06497) 讨论一般概率理论的测量兼容、谱体包含和张量范数。[Kim–Kojima](https://doi.org/10.1023/A:1025794313696) 的精确松弛涉及二次型系数的符号条件。这里替换 Y 用的是轴之间的 Gram 矩阵逐项非负，不要求给定坐标系中每条轴分量非负。这些方向有方法上的联系，仍需检查等价表述。

目前未定位到相同量词的 (1) 或从所有加权测试恢复单接收者的完整结论。公开检索不能证明优先权。论文中应把秩限制作为已有工具，重点比较各向异性加权界及其在普遍压缩判据中的用途。

## Lean 核验范围

命名空间为 CHSH.Quantum.Rank。建议从最后一个文件的 Clifford、three、cap、weighted、weighted_tsum 开始核对。

| 模块 | 主要内容 |
| --- | --- |
| [CHSHRankPlane](../LeanSmallProblems/CHSHRankPlane.lean) | 值域内的无迹扰动、正性控制和秩一表示 |
| [CHSHRankThree](../LeanSmallProblems/CHSHRankThree.lean) | 五个坐标、线性相关、松弛块秩下界和极点限制 |
| [CHSHRankReduction](../LeanSmallProblems/CHSHRankReduction.lean) | 紧切片、极点最大化、边界缩放与 reduce |
| [CHSHTraceScore](../LeanSmallProblems/CHSHTraceScore.lean) | Gram 型、迹配对、秩一取值和正性 |
| [CHSHProjectedSpin](../LeanSmallProblems/CHSHProjectedSpin.lean) | 跨空间恒等式、投影、剩余范数与主动块估计 |
| [CHSHSpinReduction](../LeanSmallProblems/CHSHSpinReduction.lean) | low_rank、projection_bound |
| [CHSHSpinThree](../LeanSmallProblems/CHSHSpinThree.lean) | 从算符假设到任意接收者、球冠、齐次界与任意标签和 |

全仓 lake build 通过。新增七个文件无占位证明或 native_decide。58 个公开引理与定理的 #print axioms 均只有 propext、Classical.choice、Quot.sound。Lean MCP 的 lean_verify 抽查 reduce、three、cap、weighted_tsum 均为 standard。未枚举。全仓 Erdos677.lean 的原有 sorry 警告仍在。下一步优先形式化英文稿定理 2 的分离和矩阵替换，再接分支实现与四轴张量构造。
