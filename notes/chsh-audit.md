# 第二版作者自查与全标量误差

[三页英文补充](chsh-audit.pdf) · [LaTeX](chsh-audit.tex) · [第二版正文](chsh-review.pdf) · [首轮审稿回复](chsh-round2.md) · [新增证明版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/f2d363b9cf63a2574686425345e1a6ab79b7909e) · [完整类型与公理输出](../scripts/chsh/audit.txt)

本轮由原工作方完成。审计聚焦公式、量词、近似误差与文献归属，没有独立复证先前全部算符引理，也没有进行枚举式反例搜索。首轮外部 AI 意见只针对第一版正文。

## 四个条件写在同一个 Lean 定理中

[CHSHSpinAudit](../LeanSmallProblems/CHSH/SpinAudit.lean) 的 `CHSH.Quantum.Paper.classification` 同时给出 (a) ↔ (b)、(b) ↔ (c)、(c) ↔ (d)。证明复用原几何分类。第二套表述着重排除以下偏差。

* `Paper.Model` 在整个 E 上施加 Clifford 关系，用逐点方程和范数写收缩与对易。相关值是有符号的期望，不取绝对值或平方。对称性把它变回旧的内积。没有完备性、维数或张量分解假设。
* `Paper.OnlyOne` 要求不同接收者的任意两项至少一项是标量。若有一项非标量，它的所有者就是整表唯一可能的例外。若全是标量，包括空标签、空接收者，原定义中的额外点足够。`single_iff` 在策略层证明等价。
* `Paper.Region` 直接限制实际张成空间的基数维数，使用绝对值下界。无限维空间的 finrank 返回零不再可能引起误读。
* 方向空间、设置、标签和接收者分别有独立层级。设方向空间处在 u，输入与输出态空间分别处在 max(u,v)、max(u,w)。v 和 w 独立。抬升通过等距共轭实现。必要性只用有限反例，将 F 重编号为 Fin |F| 并抬升，故即使标签层级低于设置层级也成立。单独的 `sufficient` 接受任意层级的输入，`obstruction` 可排除任意指定层级的输出。若强行把所有可选输入限制在过小的空间，x ↦ Γ(x)w 的等距性可能使测试真空成立。
* 从全族双人测试到有限子族时，代码给同一接收者缺失的标签复用一个已有响应，重新计算额外相关值。限制回子族时这些额外数值不再出现。空子族单独处理。正文把缺失响应置零，两种选择都合法。至多四条轴可以对应八项，测试量化所有可行表。

## 全标量最坏误差与压力测试

[CHSHSpinSharp](../LeanSmallProblems/CHSH/SpinSharp.lean) 对非空、有限维张成的单位方向族给出 `Spin.scalar_threshold`。对 0≤δ≤1，任意所有权和策略都能在同一空间、同一 Alice 表示下用全标量回复逼近到逐项误差 δ，当且仅当存在单位中心使全部绝对投影 ≥1−δ。标签可以无限多。

下界来自同一接收者的全 1 表。它由零分支向量实现。将任意全标量近似复制给两个接收者后，至少有一份完全被动，给出共同中心。下界允许近似策略更换空间与表示。这张表本身能由一个活动接收者精确实现，故无法用它证明一个活动接收者的最优误差。上界来自第二版命题 7。

令 p* 为单位中心的最优投影下限。紧性给出最坏全标量误差 1−p*。对第二版第 11 页的四轴例子，后三条轴两两正内积。按投影符号相加的范数不超过全正号的范数，故后三项平均绝对投影至多为其向量和范数的三分之一。归一化的和达到该值，且在第一条轴的投影更大。所以 p* = √((1+ε²/3)/(1+ε²))，误差首项为 ε²/3。最优值及渐近展开是补充稿的纸笔推论。

另一个检验针对线性目标。在无球冠时，引理 5 的失败表是两张压缩表的中点。因此每个对压缩表成立的线性不等式也对该失败表成立。即便已有工作给出了全部线性目标的最优值，也需额外的凸性或重构论证才能区分两类表。

## 新查到的直接先例

* [Kaniewski、Tomamichel、Wehner，2014，附录 B 引理 B.1、B.2](https://arxiv.org/pdf/1402.5722v1) 给出 ggᵀ ≤ T 和反对易生成元构造。固定 Clifford 方向时 T 正是 Gram 矩阵，因而 g 是单位球经方向内积映射的像。逐项标量收缩即得到有限方向的全标量判据。补充稿第 3 页进一步从其态公式出发，经纯化和迹范数推出单活动端的可达界。后一步为本次纸笔推导，未将它归给原文。对全标量几何与误差优化不作首创主张。
* [Abbott 等，引理 1–3](https://arxiv.org/pdf/1512.02383v2) 对量子比特用伪逆描述相关椭球。[Yu、Jing、Li-Jost，定理 2.4](https://arxiv.org/pdf/1909.13152v1) 限制三体约化态的各向同性关联强度和，与按方向和接收者任意加权的引理 3 在对象上不同。
* 以 one-at-a-time guessing、spin correlation strengths、effective anticommutators、spherical Helly、multicast beamforming 和非负 Gram 矩阵秩一松弛等关键词补查。球面 Helly 和波束赋形方向仅筛查检索结果，未逐篇审读。已查材料中未定位到同时推出三维加权估计、任意四独立球冠轴障碍及全量词分类的定理。尚不能确认优先权。

## 复现

在上述证明版本执行以下命令。新脚本覆盖 19 项，旧脚本覆盖 168 项。两份输出均复跑比对一致，所列声明仅依赖 propext、Classical.choice、Quot.sound。全仓构建通过，Erdos677 仍有无关的既有 sorry 警告。leanchecker 在导入环境中用 Lean 自身内核重放下列六个模块，不能代替独立内核或人工审稿。

```sh
lake build
lake env lean scripts/chsh/Review.lean > /tmp/chsh-old.txt
diff -u scripts/chsh/axioms.txt /tmp/chsh-old.txt
lake env lean scripts/chsh/Audit.lean > /tmp/chsh-new.txt
diff -u scripts/chsh/audit.txt /tmp/chsh-new.txt
LEAN_NUM_THREADS=2 lake env leanchecker -v LeanSmallProblems.CHSH.SpinGlobal \
  LeanSmallProblems.CHSH.SpinLocal LeanSmallProblems.CHSH.SpinReview \
  LeanSmallProblems.CHSH.SpinApprox LeanSmallProblems.CHSH.SpinAudit \
  LeanSmallProblems.CHSH.SpinSharp
```
