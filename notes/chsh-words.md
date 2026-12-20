# 两边输入数共同变化时的共享随机性成本

[11 页英文证明](chsh-words.pdf) · [TeX](chsh-words.tex) · [Lean 固定版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/1b6b2a04698afbf5991f369795fbba68166a20d6) · [声明和公理](../scripts/chsh/syndrome.txt) · [上一篇](chsh-cover.md) · [完整联合律模型](chsh-shared.md)

## 先查重，再定问题

前稿的满支撑例子在 $n+1$ 列上用 $2^n$ 行逼出 $2^n$ 个向量分支。检索时分开问上界、强制支撑的构造、达到上界的输入数、能否允许本地私有随机性，以及量子扩张是否仍受约束。使用 Exa 检索英文原文与引文，关键词包括 classical Carathéodory number、local hidden variable cardinality、simplicial faces of bipartite cut polytopes、asymmetric sign decomposition、Hamming balls、restricted Boltzmann machines、synchrony、oracularization 等。下述比较针对读到的命题或段落，未做穷尽性引用追踪。

| 先例与查阅范围 | 对归属的影响 |
| --- | --- |
| [Donohue 与 Wolfe，附录 B 命题 5–7](https://arxiv.org/abs/1506.01119) | 直接研究同一经典资源。确定一侧的全部答案并合并、利用连通集的维数上界，均已有。二方对称二元情形的下界是 $1+m+\binom m2$。把上界换成不等输入数很直接。 |
| [Rosset、Gisin 与 Wolfe，命题 1](https://arxiv.org/abs/1709.00707) | 一般网络中逐源控制基数。上界本身不解决哪些表能逼满。 |
| [Cruzeiro 与 Gisin，定理 1 和 §§6–7](https://arxiv.org/abs/2611.37893) | 逐字取最优答案、加性得分、按单点或坐标线分区均有先例。其 $2^n-n$ 是二元情形 facet 所需设置数的截点。那里允许打平，本文要使每个正质量种子上的回答唯一。 |
| [Steffinlongo 与 Renner，单侧多面体构造](https://arxiv.org/abs/2612.17107) | 给定一侧确定性策略的先验分布，二元时得到 zonotope。若允许私有随机性，某个确定化的支撑大小未必是最小种子数。 |
| [Cueto、Morton 与 Sturmfels，推论 4.3](https://arxiv.org/abs/0908.4425) | 汉明球覆盖及球内仿射读出已有，原问题是热带受限玻尔兹曼机维数。本文另需从可观测联合概率强制竞争模型也按球回答。 |
| [Griggs，定理 6.1 第一部分](https://arxiv.org/abs/1905.13292) | 直接使用该处转述的 Kabatyanskii–Panchenko 二元半径一覆盖渐近定理。没有独立核读 1988 年原文。 |
| [Dykema 与 Paulsen，定理 2.1](https://arxiv.org/abs/1503.07207) | 同步相关的迹表示已有。复制后在循环子空间传递恒等式是标准技术。二元交集问题的归属还需与非局域博弈的一致性测试继续比对。 |

另查了 [Pan 与 Mahato](https://arxiv.org/abs/2012.13876) 的互补符号串 Bell 表达式，[Kueng 与 Tropp](https://arxiv.org/abs/1907.13602) 的 Schur 独立符号分解，[Uchibori 等](https://arxiv.org/abs/2603.13197) 的近似随机性压缩。输入矩阵的外形、特殊可辨识条件、逐项近似上界分别与本题有关。关于矩阵核表示长度的 [Pełczyński 与 Tomczak-Jaegermann](https://doi.org/10.1112/s0025579300006343) 仅查到摘要，不能据此排除重合。

在上述核读范围内，未见直接给出下文两个渐近结论及量子扩张结论的同一证明或定理。尤其不能把一般指数上界、汉明球读出或同步技巧单列为新发现。早期算子空间文献、一般非负分解和近期预印本的覆盖仍不完整，未确认首创。

## 成本与精确饱和

两位接收者有 $m,n$ 个二元设置。在每个共享种子值上允许两边独立使用任意私有随机性。$C(m,n)$ 是所有局域完整行为中最小种子支撑大小的最大值。$s(n)$ 是第一次达到 $2^n$ 所需的大侧设置数。纸笔结论为

$$
 C(m,n)=(1+o(1))\min\{mn,2^n\}\quad(m\ge n\to\infty),\qquad s(n)\sim 2^n/(n+1).
$$

第二个结论含精确达到。无需假设 $n$ 为完美码长度，第一式也允许长宽比任意变化。有限 $m,n$ 的最坏成本仍未逐点求出。

- **交叉报告编号。** 各方有 $r,s$ 道编号测试，另报对方编号的二进制位。只需 $r+\lceil\log_2s\rceil\le m$ 和 $s+\lceil\log_2r\rceil\le n$。每种编号对都可赋任意概率 $q_{ij}$。正测试与对面的错误位永不同时出现，同一种子每边至多能通过一道测试。测试边缘概率和为一，故两边各确定通过一道。联合成功概率读出 $q_{ij}$。最少种子数正好是支撑大小。英文稿第 3 页另给逐情境 TV 误差界。
- **球覆盖。** 将 $n$ 位词拆成前 $k$ 位和尾部。在前段用线性映射 $H$ 压成约 $k/2$ 位，中心集是若干整条纤维的并，中心尾部全零。目标支持在半径一的球并上。复制问题固定所有二阶矩。对计数 $S$ 使用阈值得分 $2S-2i-1$，正部之和恰为 $S^2$。由此锁定校验位的每个字符及其与尾部单个位的乘积。尾部至多一处为一也由二阶矩强制。于是全部球得分的正部之和具有固定期望，逐题最优回答被迫实现，重叠球同样有效。球内用一次错位读邻居，用一减距离读中心。
- **联合选参。** 商空间每个标准基向量都配上两种末位，另加单独翻转末位的列。小立方体的支配集就能提升为全覆盖。全取时达到 $2^n$，只保留部分纤维时用全覆盖的重复计数控制损失。尾部每加一位，每个中心就增加一个独立读出的词。英文稿第 6 页证明两种构造覆盖任意渐近比例。
- **原标量奇偶问题。** 两边各加一个常数参考设置，角元为一，故每个正质量分支的参考符号对齐。由二元反演回到完整局域行为。若允许第一位活动，$M\ge N\to\infty$ 的最坏向量分支数渐近为 $\min(MN,2^{N-1})$，首次精确达到 $2^{N-1}$ 的行数渐近为 $2^{N-1}/N$。这里 $N$ 为列数。此处未计输出翻转，勿与上一项的物理种子数混用。

## 非均匀完整联合律与量子源

上述两族允许任意 $q$。球族保留每对位的二元交集问题。只要接收者边缘是这样的表，即使输入来自任意交换量子策略、Alice 另有任意测量，完整联合律也必为每个确定性词附一份条件 Alice 态的混合。反向可任意选取允许的条件态。单伙伴模型所需实际种子数仍恰为支撑大小，允许轮换也不能降低。编号族用错位事件概率零推出正交性。球族用复制与交集观测推出所有位在循环子空间上同时为相容投影。Alice 与各接收者的联合概率随之同时分解。见第 7–8 页。

对固定一位量子伙伴，任意有限接收者、设置和输出还有一个一般充要条件。为每个旁观者的每个结果指标在伙伴处加复制问题，并对同一旁观者不同设置的结果指标加二元交集问题。原表可模拟当且仅当能补成满足第 8 页等式的交换量子表。必要性用确定化，充分性用共同特征空间分解。伙伴可轮换时取各固定伙伴投影集合的凸包。这个判据本身仍要解量子扩张可行性，不能从中断言所有原表都可模拟，也没有一般最优误差公式。与[原有锥判据](chsh-shared.md)的区别是直接给出额外观测能强制哪些量子策略退化到单伙伴。

## 核验范围

[CHSHSharedSyndrome](../LeanSmallProblems/CHSH/SharedSyndrome.lean) 验证观测零错配到互斥、归一化到唯一成功、支撑下界、已知总最优期望时的强制回答、整数阈值和给定局部读出条件后的质量恢复。[CHSHSharedCopies](../LeanSmallProblems/CHSH/SharedCopies.lean) 验证给定态向量等式和范数界时的交集恒等式、复制规则在任意有限算子词上传递。原始观测到全部假设的翻译、覆盖构造、渐近式、误差界、量子条件化、完整判据与奇偶转移仍是纸笔证明。

两模块定向构建、内核重放、[复现脚本](../scripts/chsh/Syndrome.lean) 通过，18 项仅见标准三公理。Lean LSP MCP 的 lean_local_search 本地索引不可用，改查源码。lean_diagnostic_messages 两文件均无诊断，退出时 Python 异步清理报错。未重建全库，未进行实例枚举、独立复核或人工核对。

```bash
lake build LeanSmallProblems.CHSH.SharedSyndrome LeanSmallProblems.CHSH.SharedCopies
lake env lean scripts/chsh/Syndrome.lean
lake env leanchecker -v LeanSmallProblems.CHSH.SharedSyndrome
lake env leanchecker -v LeanSmallProblems.CHSH.SharedCopies
```

下一步可核查逼满成本的有限设置数下界、量子交集测试的近似稳定性，以及任意非均匀边缘上允许私有随机性的物理种子成本。
