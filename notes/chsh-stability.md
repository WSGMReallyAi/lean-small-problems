# 一个活动接收者的最优误差与四轴稳定性

[研究稿 PDF](chsh-stability.pdf) · [LaTeX](chsh-stability.tex) · [第二版 Lean 版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/3077bae3030f7a0f04e5aad723d4d3ae3c720cb1) · [第二版类型与公理](../scripts/chsh/modulus.txt) · [初稿 Lean 版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/3137b9f249699870eda8237981532c6d48787ec5) · [初稿类型及公理输出](../scripts/chsh/stability.txt) · [原分类论文](chsh-review.pdf) · [全标量误差](chsh-audit.md)

**后续结果**　[双分支构造与五次方界](chsh-fifth.md)已将全局误差上界改进到 min(1,1200 D₄^(1/5))。以下记录保留第二版证明。

沿用原论文的实对易模型，只保留每个标签的一项带符号相关值。允许整表重选策略和至多一个活动接收者。用每项绝对误差的上确界衡量损失。

## 最优误差的精确判据

对给定表 t，令 u 为测量方向，o 为接收者。容许误差 δ≥0 时，存在压缩逼近当且仅当存在同一个接收者 k（可取额外点）和方向空间完备化中的单位球向量 r，使所有标签同时满足

    max(|tℓ|−δ, 0)² ≤ ⟨uℓ,r⟩² + 1[oℓ=k] (1−‖r‖²).

给右侧开平方得 bℓ。最优误差为对 k,r 取最小的 supℓ max(|tℓ|−bℓ,0)。下界由三角不等式得出，达到上界时恢复原符号。给定有界于 1 的表，最优值一定能取到。整张表的误差等于所有有限子表误差的上确界。在共同 45° 球冠内，把原权重判据的相关值换成截断后的数即可。

对有限表，每个设置先留绝对值最大的一项，再留其他接收者中最大的一项。无论谁活动，其余约束都由保留项支配。于是固定有限方向族的最坏误差只需对每轴两项的接收者划分求最大。研究稿第 3 页用实非交换矩的半正定松弛消去未知量子策略，给出递降上界的极限公式。无限设置再对有限族取上确界。半正定约束描述每层候选表，最大化到压缩集的距离一般仍是非凸问题。没有断言有限层停止、收敛速率或一般闭式解。本轮未做枚举或数值搜索。

作为精确非零例子，原稿第 10 页四项等值的表，其最小误差恰为 √(800/1539)−1/√2。四个单位权重给下界，全标量中心 e₁ 达到。该值只是对应方向族最坏误差的下界。

## 统一稳定性定理（Lean 已证）

令 D 为所有标签、接收者、分配与可行表的最坏误差，D₄ 只测两人各持同样至多四轴的情形。d 为原族到精确可压缩方向族的最小一致弦距离（取下确界），w₃ 为到至多三维线性子空间的最小一致距离。对任意实内积方向空间和任意基数的方向族，稿中给出

    D₄ ≤ D ≤ min(1, 2d)
    w₃¹⁸ ≤ 2³⁹ D₄
    d ≤ √2 (2w₃ + 11 D₄^(1/4))
    (d/13)¹⁸ ≤ D₄,    D ≤ 26 D₄^(1/18).

所以即使沿序列改变方向维数、标签基数和接收者数量，D、D₄、d 也同时趋零。这个模量在小误差时很保守，没有证明幂次最优或 D=D₄。

* 球冠约束失效时，用两份策略的中点得到 (1−2p²)²/6 的下界，p 是最佳共同绝对投影且 p²<1/2。
* 若 w₃>r>0，依次选出四条轴使体积大于 r³，各对夹角正弦也大于 r。若投影下限至少 2/3，重新编号并采用 31/32 与 1/32 的不等权重取得接触。对偶生成元的定性矛盾换成三重积的交替性，算出混合项大小。独立调整两个扰动参数，得到 β³V⁴≤2²¹D₄。这里 β≥r²/64，V≥r³。
* 近正交对给出两个近似中心候选。没有近正交对时可一致定向，投影到近似三维子空间后使用 Helly。最后把轴向中心移动到 45° 边界。完整证明在第 4–8 页。

## 形式化范围与复现

* [SpinModel](../LeanSmallProblems/CHSH/SpinModel.lean) 提取不要求有限维的 Bell.realize。[SpinFullBell](../LeanSmallProblems/CHSH/SpinFullBell.lean) 沿同一有限子空间超滤子构造左右作用，极限空间的层级只取决于方向空间。
* [SpinError](../LeanSmallProblems/CHSH/SpinError.lean) 证明截断、符号恢复、扰动转移和邻近精确族给出的上界。[SpinUniform](../LeanSmallProblems/CHSH/SpinUniform.lean) 证明任意空间的判据、有限子表归约、带权版本、最小误差存在与零误差分类。[SpinTwoRows](../LeanSmallProblems/CHSH/SpinTwoRows.lean) 证明每轴两项归约。
* [SpinStability](../LeanSmallProblems/CHSH/SpinStability.lean) 证明有限维方向空间的球冠下界和由给定参数界推出指数 18 的标量计算。[SpinModulus](../LeanSmallProblems/CHSH/SpinModulus.lean) 已将不等权接触、体积混合项、三维宽度、近球冠拼接和舍入接通至定理 A，常数由 64 改进为 26。见[新增 14 个模块的证明对应、内核重放与定向检索](chsh-modulus.md)。矩层级未形式化，来源参见 [NPA 2008 定理 8](https://arxiv.org/pdf/0803.4290v1)。独立复核仍待进行。
* 初稿全仓构建通过，Erdos677 有无关既存 sorry。旧的 168 项与 19 项输出复跑一致，新增 28 项只依赖标准三公理。使用 Lean 自身内核从导入环境重放变更模块。归档包验证复用本地的编译缓存。

```sh
lake build
lake env lean scripts/chsh/Stability.lean > /tmp/chsh-stability.txt
diff -u scripts/chsh/stability.txt /tmp/chsh-stability.txt
LEAN_NUM_THREADS=2 lake env leanchecker -v LeanSmallProblems.CHSH.SpinModel \
  LeanSmallProblems.CHSH.SpinError LeanSmallProblems.CHSH.SpinFullBell \
  LeanSmallProblems.CHSH.SpinUniform LeanSmallProblems.CHSH.SpinStability \
  LeanSmallProblems.CHSH.SpinTwoRows
```
