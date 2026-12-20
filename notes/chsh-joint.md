# 完整联合概率分布下的单活动接收者压缩

[七页英文研究稿](chsh-joint.pdf) · [LaTeX](chsh-joint.tex) · [证明版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/9f7347525be4ba3e5daefcd950ebd0e4302afbc6) · [核心声明](../scripts/chsh/joint.txt) · [相关值问题](chsh-fifth.md)

## 量词与结论

沿用原来的实 Clifford 对易模型。Alice 测一条允许的单位方向，每个接收者在自己的设置中选一个。比较所有有限参与子集的联合分布，包括不测 Alice 的情形，同一人不同时执行不兼容的设置。总变差取半个一范数，在所有有限情境取上确界后再对压缩策略取下确界，记作 E(P)。只允许一个对全表固定的活动接收者 k，也可以全为标量。其余各方效果必须在整个表示空间上为标量，无额外共享随机种子。

1. **精确分类**。可行分布精确压缩当且仅当同一个 k 使每个情境的联合分布等于 Alice 与 k 的原边缘乘上其余各方的单独原边缘。缺席的各方直接省去。充分性保留原态，给其余各方使用独立硬币。二值情形见 [Joint.classification 和 necessary](../LeanSmallProblems/CHSH/Joint.lean)，后者允许不同宇宙的备选策略。
2. **普适失败**。任意非空方向族和至少两位有设置的二值接收者均失败。一条轴可令 A、B、C 同为公平比特，任意压缩的 BC 边缘却独立。最优 TV 恰为 √2−1。两个独立硬币均取正概率 1/√2 达到最大重叠，Alice 按第一位的输出保留原条件律。[JointGap](../LeanSmallProblems/CHSH/JointGap.lean) 形式化物理反例、接收者边缘下界及乘积等号计算。完整条件律提升见稿件第 2 页。
3. **一般最优误差**。第 3–4 页给出任意有限输出的向量参数。每个活动设置的带权条件均值 v 满足 ‖v‖≤p，各输出之和为同一个 r。用 D=1+C(r) 的支撑逆平方根恢复整组效果，纯态边界也成立。弱紧球与接收者的一点紧化给出最小值取到，等于所有有限情境列表的最优值上确界。有限数据只需轴的有限张成空间。固定 k 及标量概率后是二阶锥规划，联合优化仍含乘积。该部分为纸笔证明。
4. **两倍近似与最优常数**。限制保留 Alice 与 k 的原边缘，仍允许优化其余硬币。记此最小误差 C，得到 E≤C≤2E，与人数无关。[JointTV.freeze](../LeanSmallProblems/CHSH/JointTV.lean) 证明逐情境界。第 5 页将均匀接收者串的一枚质量 2⁻ⁿ 从 (0,0ⁿ) 挪至 (1,1ⁿ)，由两个零概率事件给出 C/E→2 的纸笔证明。
5. **任意有限人数的边缘测试均不充分**。N 个独立偶校验组，每组 m≥2 人，Alice 独立。所有少于 m 人的边缘均为独立公平分布。E≥1−2^(-N(m−1)/m)，当 m 整除 N 时等号成立。将列视为有限交换群的元素，删除任一列可恢复全表。把各删除投影的概率乘积取几何平均即可限制重叠。达到等号时让 N(m−1)/m 行独立均匀，其余行全零。[JointCover](../LeanSmallProblems/CHSH/JointCover.lean) 处理一般均衡投影不等式，[JointParity](../LeanSmallProblems/CHSH/JointParity.lean) 证明删列双射、支撑大小、列乘积分布的重叠上界及满足基数条件的等号构造。二值数组与操作模型的对应、一般均衡投影等号构造和可数无穷组 E=1 的实例见第 6–7 页。

## 形式化边界与复现

五个新增模块均通过内核重放。21 项公理输出仅含 propext、Classical.choice、Quot.sound。全仓构建通过，Erdos677 既有 sorry 与本工作无关。没有枚举。论文中的一般最优化、两倍最优性和操作层衔接尚未全程形式化。未做本轮文献优先权判断。若允许额外共享随机种子，经典复制和奇偶校验实例都可直接实现，须另立模型。下一步可优先形式化支撑逆平方根构造及最优值取到，或研究允许共享随机性时的压缩判据。

```sh
lake build LeanSmallProblems.CHSH.JointParity
lake env lean scripts/chsh/Joint.lean > /tmp/joint.txt
diff -u scripts/chsh/joint.txt /tmp/joint.txt
lake env leanchecker -v LeanSmallProblems.CHSH.Joint{,Gap,TV,Cover,Parity}
```
