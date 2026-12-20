# 同一个种子怎样服务任意分组

[14 页英文稿](chsh-blocks.pdf) · [TeX](chsh-blocks.tex) · [六行例子的可见度与响应](chsh-blocks.html) · [Lean 版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/ff1dcb813536876b0a3f864fece3563f3f54fbe9) · [完整声明及公理](../scripts/chsh/blocks.txt) · [配对行前稿](chsh-pairs.md)

## 边界和量词

接收者数 $m$ 为任意正整数，Alice 测 $E=\mathbb R^d$ 中所有单位方向。指定任意行 $s_i$，允许不观测其他行。完整二值奇偶联合律为

$$P_{X_i}(a,b\mid x)=2^{-m-1}(1+a\prod_j b_j\langle x,X_i\rangle),\qquad \|X_i\|\le1.$$

所有真子集边缘均匀。模拟器的边缘可自由变化。种子在看到输入前从固定非空名单 $D$ 中选一位伙伴与 Alice 共用量子资源，其他人给出本地符号。用至多 $b$ 位候选人覆盖整个目标族，量词是先选 $D$，再对每张表各自找一个策略，同时满足全部行。下述结果没有假定目标本身有量子源，也没有判定任意表能否由一般量子源制备。

## 有限行的完整取值与逆向构造

按伙伴 $k$ 的同一本地设置分组。每组 $B$ 选参考行，把该组每行的旁观者符号乘积乘上参考行的乘积，得到相对符号模式 $\beta$。对真实的伙伴与本地符号函数的一次选择，在该伙伴每一组的相应模式上记 1，其他位置记 0。所有这些数组的凸包为 $\mathcal Q_D$。

**判据。** 给定任意向量表及非负逐行 TV 预算 $\delta_i$，可模拟当且仅当有同一个 $q\in\mathcal Q_D$ 及向量 $m_{kB\beta}$ 满足

$$
\|m_{kB\beta}\|\le q_{kB\beta},\qquad
\left\|X_i-\sum_{k\in D}\sum_{\beta}\beta_i m_{k,B_k(i),\beta}\right\|\le2\delta_i .
$$

必要性来自对每种局部模式将响应乘上参考符号后按概率求和。反向将 $q$ 分解为真实选择的混合。抽到该局部模式时，响应取 $m/q$ 再乘参考符号，零质量槽取零。该计算只需种子和本地设置。用固定 Clifford 对与输出翻转恢复完整概率。任意有限分组、任意由本地设置产生的符号依赖、名单内切换都成立。全局相容性保留在标量凸包里，每组最多需要 $2^{|B|-1}$ 个向量，标量判定的复杂度仍可能很高。

[Blocks](../LeanSmallProblems/CHSH/SharedBlocks.lean) 的 relative_iff、fits_iff、exact_iff 验证上述结论。抽象编码允许行类型无限，但要求有限标签字母表，具体相对符号编码对有限行自动成立。

## 半径、维数、名单和可见度

对 $\|X_i\|\le t r_i$ 的整族，记 $G$ 为测试向量的 Gram 矩阵，$p_i=\sqrt{G_{ii}}$。定义

$$H_D(G)=\max_{k\in D,\,d'\text{ 为全局本地符号选择}}\ \sum_{B\in\mathcal B_k}\sqrt{(\beta_B^{k,d'})^\top G_{BB}\beta_B^{k,d'}}.$$

由支撑函数分离，整族可按预算模拟当且仅当对所有半正定且秩至多 $d$ 的 $G$ 都有 $(tr-2\delta)\cdot p\le H_D(G)$。负余量必须保留。令 $\sum p_i=1$，最优共同 TV 是 $\max_G(tr\cdot p-H_D(G))_+/2$，可见度阈值由 $(H_D(G)+2\delta\cdot p)/(r\cdot p)$ 对正分母求下确界再截到 1 得到。对非空名单取最优时先固定名单再对全体测试取最坏值。

若两行在某个候选人处共用设置，就在它们之间连边。只需保留对角线和边上的内积。沿填边消元序逆向补向量，用树宽加一维即可复现所有测试分数。固定伙伴时，最大组大小就是一个稳定维数上界。一般中间维数仍含秩约束。上述部分是纸笔证明。

## 为什么逐组可行仍会失败

固定伙伴两个设置，旁观者三个设置。两组目标为 $t e_i$ 和 $t w$，其中三个 $e_i$ 正交归一，$w=(e_1+e_2+e_3)/\sqrt3$。在 $t=1/\sqrt3$，每组单独、任意两列和任意标量投影都能实现。两组一起却要求全同符号的概率同时至多 $1-1/\sqrt2$ 和至少 $(\sqrt3-1)/2$。

精确阈值 $t_0=3-\sqrt6$。到 $t_1=1/(4/\sqrt3-3+\sqrt6)$ 为止，最优 TV 为 $((3+\sqrt6)t-3)_+/12$。其后简单下界严格偏低。英文稿第 8 页式 (7) 对全区间给出精确一元极值，第 9 页证明高可见度唯一内点解和反构造。交互页用导数二分并独立从概率和响应反算误差。这是纸笔结果。

## 无限行与种子限制

- 一般种子允许紧乘积空间上的 Radon 概率，只要求每个固定输入对种子可测。所有有限限制可行当且仅当整个族同时可行。证明用测度紧性。
- 有限种子要求各有限限制的向量原子数有共同有限上界。等价地，可先为每个旁观者的设置选一个共同有限划分，限制旁观者符号在每个格内相同，然后所有有限检验通过。有限种子的误差下确界是先对固定划分取有限限制误差的上确界，再对划分取下确界。
- 全笛卡尔输入、固定伙伴、所有有限限制精确可行时，有限种子精确实现等价于每个旁观者沿其输入得到的不同切片只有有限个。可任意精度一致逼近等价于各切片族在一致范数下全有界。
- 两接收者共用任意无限编号集，目标 $X_{ij}=\mathbf1_{i=j}v$。每个有限限制精确可行，一般种子也可精确实现，但有限或可数支撑种子的最优 TV 等于 $\|v\|/4$。两个不同编号在所有有限分支的旁观者答案相同，逼出模拟表的矩形差为零。目标矩形差为 $2v$，常表 $v/2$ 取等。名单允许两人轮换仍成立。[Diagonal](../LeanSmallProblems/CHSH/SharedDiagonal.lean) 核验有限限制与有限种子最优误差。可数支撑用截尾，其他无限结论为纸笔。
- $n$ 个编号、固定 $t=\|v\|>0$ 时，精确向量原子数为 $\Theta(n)$，固定 $0<\delta<t/4$ 时为 $\Theta(\log n)$，再往上一个原子即可。物理翻转至多多出四倍。这些规模估计为纸笔。

## 复核与后续

固定 Lean 版本 ff1dcb8。用 Lean LSP MCP 的 lean_local_search 核对 convexHull_min。以下两模块定向构建、内核重放成功，十项公理审计仅见 propext、Classical.choice、Quot.sound。没有全库重建。未做本扩展的系统查新、独立审稿或人工核对。

```bash
lake build LeanSmallProblems.CHSH.SharedBlocks LeanSmallProblems.CHSH.SharedDiagonal
lake env lean scripts/chsh/Blocks.lean
lake env leanchecker -v LeanSmallProblems.CHSH.SharedBlocks
lake env leanchecker -v LeanSmallProblems.CHSH.SharedDiagonal
```

下一步优先核验六行最优误差和有限划分定理，继续研究一般名单下能否消去划分量词、给出内在的切片判据。对于一般量子源及带非均匀真边缘的联合分布，现有奇偶矩抽取不能直接恢复全部数据。
