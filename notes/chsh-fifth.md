# 单活动接收者压缩的五次方界

[六页补充稿](chsh-fifth.pdf) · [LaTeX](chsh-fifth.tex) · [Lean 源码版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/97eb47751897a863641a0fac8523a754292aaf8f) · [稳定性第二版](chsh-stability.pdf) · [Lean 主定理](../LeanSmallProblems/CHSH/SpinFifth.lean) · [退化四轴族](../LeanSmallProblems/CHSH/SpinCluster.lean) · [类型和公理输出](../scripts/chsh/fifth.txt)

沿用[原误差模型](chsh-stability.md)和[第二版的量词约定](chsh-modulus.md)。只控制指定的单项相关值。记 δ=D₄，w=w₃，L 为任意两条轴夹角正弦的上确界，空族取零。D 为任意分配的最坏最优单端误差，d 为到精确可压缩族的一致弦距离。现已证明

    w ≤ L ≤ 1，  L⁶w⁴ ≤ 293601280 δ，  D ≤ 8Ld，
    w¹⁰ ≤ 293601280 δ，  d ≤ 22 δ^(1/10)，  D ≤ min(1,1200 δ^(1/5))。

对任意 ε≥0，若两人各拿同一至多四设置时的所有可行表均能在 (ε/1200)⁵ 内容许误差下压缩，任意表便能在 ε 内压缩。ε=0 也成立。常数很保守。例如 ε=0.01 时，本轮给出的充分局部容差约 4.02×10⁻²⁶，旧界约 3.39×10⁻⁶²。新上界在 δ<1200⁻⁵≈4.02×10⁻¹⁶ 时才小于 1。指数尚无最优性证明。

## 主要证明环节

1. [Skew](../LeanSmallProblems/CHSH/SpinSkew.lean)、[Filter](../LeanSmallProblems/CHSH/SpinFilter.lean)、[Branches](../LeanSmallProblems/CHSH/SpinBranches.lean)。沿接触向量 e 取相反的两份 Bell 状态偏移，半径 4/5。第一名接收者的两项都保持在精确单端边界。第二名用带反对称非对角块的响应，同时读出分支偏移和两分支之间的矩阵元。两个平方增量各自非负。整个构造只要求跨接收者对易。
2. [Area](../LeanSmallProblems/CHSH/SpinArea.lean)、[SignalGap](../LeanSmallProblems/CHSH/SpinSignalGap.lean)。用正交残量实现行列式比值，得到 β² det Gram(u,v,p,q) ≤ 8960δ。可以分别为 p 和 q 选择不同测试表，因为 δ 对所有可行表有效。每次只给其中一项的增量取下界，另一项保留非负性。失去体积时结论平凡，无须除以零。
3. [Spread](../LeanSmallProblems/CHSH/SpinSpread.lean)、[Product](../LeanSmallProblems/CHSH/SpinProduct.lean)。以任意一对分离的轴起步，补两条正交残量至少为 r 的轴。若跨组内积都很小，可重排后使用组内大内积，用原来的跨组小内积保证第一组仍分离。所得不等式保留了 L⁶，刚好能对冲窄球冠时的损失。
4. [Deficit](../LeanSmallProblems/CHSH/SpinDeficit.lean)、[Narrow](../LeanSmallProblems/CHSH/SpinNarrow.lean)。跟踪 1−t² 的变化。转移到邻近族并返回后，对压缩平方表与共同中心的标量平方表做凸组合，用球冠下的加权判据重建一个共同分支。未假设不同活动接收者的压缩表集合本身凸。
5. [Fifth](../LeanSmallProblems/CHSH/SpinFifth.lean)。用 (Lw)⁵≤L⁶w⁴ 以及上一版的球冠舍入界，得到五次方界。若 L 有严格正的统一下界，直接代入分项估计还得到 D=O(δ^(1/4))，常数依赖该下界。
6. [Cluster](../LeanSmallProblems/CHSH/SpinCluster.lean)。设中心 e₁，外侧三轴为 (e₁+ε eⱼ)/√(1+ε²)，0<ε<1。令 c=1/√(1+ε²)。由该族的 Gram 数据证明

       (1−c⁴)²(1−c²)³ / 36700160 ≤ δ ≤ D ≤ 1−c ≤ ε²/2。

   Lean 的 cluster 接口直接使用内积数据，第一项和 D≤1−c 已证，δ≤D 用既有 Error.local_le_worst 的层级。下界量级 ε¹⁰，上界量级 ε²，两者之间存在明显缺口。

## 审计

在仓库根目录使用 Bash。前一版的全局定理和检查脚本保持不变。

```sh
lake build LeanSmallProblems.CHSH.SpinCluster
lake env lean scripts/chsh/Fifth.lean > /tmp/fifth.txt
diff -u scripts/chsh/fifth.txt /tmp/fifth.txt
LEAN_NUM_THREADS=2 lake env leanchecker -v LeanSmallProblems.CHSHSpin{Skew,Filter,Branches,Area,SignalGap,Spread,Deficit,Narrow,Product,Fifth,Cluster}
```

全仓构建通过，Erdos677 仍有无关既存 sorry。11 个新增模块均通过内核重放。51 条新增声明仅依赖 propext、Classical.choice 和 Quot.sound。量词审计要点与上一版相同，特别是局部双份测试使用方向空间所在层级，推出的上界允许输入状态、标签和接收者层级独立。未使用矩层级极限，未做数值枚举。本轮未就双分支构造主张文献优先权，独立核对仍待进行。
