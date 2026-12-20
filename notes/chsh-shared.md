# 共享经典随机性下的单活动量子接收者

[十页研究稿](chsh-shared.pdf) · [LaTeX](chsh-shared.tex) · [Lean 版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/c2ba3d3163077bb9cf193c6e2fe22e5c83115fdb) · [声明与依赖](../scripts/chsh/shared.txt) · [前一模型](chsh-joint.md)

## 模型与统一判据

Alice 测实 Clifford 方向，接收者可有任意多个设置，每个设置有限个结果。完整联合分布按有限参与子集和每人至多一个设置解释。误差为所有情境上总变差距离的上确界。经典种子与输入独立，允许任意分布，不限制熵。给定种子，Alice 与最多一位活动接收者共享量子策略，其他方用本地标量效果。区分预先指定 k、选一次最佳 k、每次由种子决定 k。没有通信。若把前一模型中“整空间上是标量”照搬到混合后的空间，经典共享会被意外排除。

- 对有限数据，分支 j 指定 k 和每位旁观者的整张确定性响应表。给每个 j 一个非负质量 t，全部质量和为 1。对每个活动设置 y 及结果 b，存储实数 p 和向量 v。要求 ‖v‖≤p、每个设置 Σp=t 和 Σv=r，其中 r 在分支内公用。每个旁观输出都匹配时分支对事件 (a,b) 贡献 (p+a⟨x,v⟩)/2，否则为零。总概率线性相加。每个情境加一范数误差界就能用二阶锥规划求最优 TV。分支数量可能指数增长，未实际枚举。
- 固定 k 时只使用其分支。最佳固定方取各 k 的最小误差，切换方可合并所有分支。非空活动方也允许只用标量。式 (4) 给出每支的对偶证书，式 (5) 给出单位振幅预算下的最优距离。任意方向、设置、接收者集合由弱紧球、一点紧化和紧分支空间上的 Radon 概率测度处理，最优值取到，等于有限实验列表最优值的上确界。
- 对所有物理输入的普适分类只看有几个接收者拥有至少两个非平凡设置。切换和最佳固定都恰好要求至多一位。若事先指定 k，所有灵活接收者必须包含在 {k} 中，唯一例外是 Alice 方向共线且总共至多一位灵活接收者。证明见第 5 页的联合条件化与 CHSH 障碍。

## 定量区分

1. 第 6 页。二值且所有真子集边缘均匀时，完整联合分布可由乘积期望向量刻画。固定 k 的向量集合是各旁观者的符号函数乘一个依赖 k 设置的单位球向量所形成的凸包。允许切换再取并集的凸包。共同随机翻转保持全奇偶性并抹去其余矩，故 Alice 测整个单位球面时 TV 最优误差恰好是向量一致距离的一半。
2. 第 7 页。三方 GHZ 态，两位接收者各有两个平面角度 ±α，Alice 可测整个圆，0≤α≤π/4。置 s=sin(2α)。最佳固定误差为 (cos α+sin α−1)/(2√2)，种子切换为 (1+s−√(1+2s−s²))/4。α 趋零时分别等价于 α/(2√2)、α²。两种模型的可见度阈值为 1/(cos α+sin α)、1/√(1+s²)，内点严格分开。向量证明使用对称表的圆盘判据，等号构造由一个行表及其转置混合而成。
3. 第 8–9 页。m 位接收者的平面 GHZ 全奇偶关联。固定 k 时可见度阈值为每个旁观者的 L 倒数的乘积，其中 L 是按模 π 排序的相邻角隙半角正弦之和，包括闭合间隙。任意设置集取有限子集上确界。证明用半多边形的带符号边分解和相邻单位边方向之差作对偶证书。每位各自等间距时，切换和最佳固定误差相等，等于目标可见度超过最佳阈值部分的一半。两条正交轴时共同阈值为 2^(-(m−1)/2)。不规则菜单的切换模型仍可用一般锥判据。
4. 第 10 页。每个逻辑输出用 h 位接收者的异或表示，第一位持有输入且其余只输出随机掩码。r 个独立最优 CHSH 实验产生的全局误差恰为 Bin(r,(2+√2)/4) 和 Bin(r,3/4) 的总变差，趋于 1。任意 h 人接收者边缘仍为独立公平输出。条件于种子后各实验使用互不重叠的接收者和独立输入，才可用单调胜场检验。有限人数的边缘测试不足以控制全局误差。

## 复核范围

- [Shared](../LeanSmallProblems/CHSH/Shared.lean)、[Filter](../LeanSmallProblems/CHSH/SharedFilter.lean)、[POVM](../LeanSmallProblems/CHSH/SharedPOVM.lean)、[Model](../LeanSmallProblems/CHSH/SharedModel.lean)、[Dual](../LeanSmallProblems/CHSH/SharedDual.lean) 验证有限归并、零质量分支、测量反向重构（含边界）、矩的必要性、有限维提取及对偶上界。quantum_iff 的输入是指定的有限分支类型、公共有限输出字母、公共 Bell 表示及读出映射，实际使用时系数由 joint 指定。分支类型的选择、随机响应细化、有限锥强对偶和无限紧性是纸笔论证。
- [Switch](../LeanSmallProblems/CHSH/SharedSwitch.lean)、[Distance](../LeanSmallProblems/CHSH/SharedDistance.lean)、[Fixed](../LeanSmallProblems/CHSH/SharedFixed.lean) 证明第 7 页平面凸包判据和两个向量最短距离。[Game](../LeanSmallProblems/CHSH/SharedGame.lean) 证明独立伯努利胜场数的单调支配、似然检验最优性和有限种子混合下的检验界。物理解释、联合 TV 转换、普适分类、多方角度公式和重复实验的操作等号仍为纸笔证明。未确认文献优先权。
- 全仓构建通过，既有 Erdos677 的 sorry 与此证明无关。九个模块内核重放通过，38 项审计仅标准三公理。后续可先查重多方平面阈值和切换效应，再将全奇偶相关向量与联合分布的对应形式化。

```sh
lake build LeanSmallProblems.CHSH.SharedFixed LeanSmallProblems.CHSH.SharedGame
lake env lean scripts/chsh/Shared.lean > /tmp/shared.txt
diff -u scripts/chsh/shared.txt /tmp/shared.txt
lake env leanchecker -v LeanSmallProblems.CHSH.Shared{,Filter,POVM,Model,Dual,Game,Switch,Distance,Fixed}
```
