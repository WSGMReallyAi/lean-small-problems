# 随机单赢家的首阶极限与两条相反方向的有限不等式

对有序 top-k，令 F_R(x) 为遗漏比例至多 x 的全部有限选举的最优随机失真上确界。报告比例下限 y=1−x。抽签分布由报告决定，每个相容伪度量都要满足期望成本界。遗漏者相互不可比较。下文证明对所有正实数 y 从右趋零，

    lim (3−F_R(1−y))/y = C_*。                                      (1)

C_* 由下文的有限矩阵定义，无需先有极限。两个方向都给出逐 y 的估计。与[最初的纸笔证明](top-k-sparse-transfer.md)不同，这次直接使用保留后的票权，借不平衡块的共同支持价估计缺额，避免了补票和扩充名单的误差。极限公式及对 5/6 的充要判据已在 Lean 完整连接。

## 1. 参照选举、共同价格、变分值

固定 n≥2，1≤k<n。取任意有限票集、非负实权 w 和为 1、每票恰报 k 名，另有一个所有票均遗漏的 d。记 v=k/n，tₐ 是报 a 的总票权。在这个参照选举 E 上考虑矩阵 Y∈[0,2]ⁿˣⁿ，要求

    Yₛₛ=0，   ΣₛYₛd=1，   ΣₛYₛₐ≥1+tₐ   对每个 a。

令 Bᵢ 为每行在票 i 所有可知比较上的最大非负下降之和，A=Σᵢwᵢ Bᵢ−1。每票首名位于每行零点之前或与它相同，所以 Bᵢ≥1。定义

    C_* = inf_{E,Y} 2A/v。                                         (2)

对固定 E，可行域紧非空，目标连续分段线性；跨规模取下确界。由[矩阵压缩](../LeanSmallProblems/TopKVoting/SparseMatrix.lean)和稀疏变分问题的[任意有限攻击族](top-k-sparse-transfer.md)，Uniform(c) 恰为 2c≤C_*。设 0<c 且 Uniform(c) 成立。由[不平衡块的公共斜率](top-k-sparse-slope.md)，存在一个 r∈[0,1−c] 使每个自由块都满足

    E₀+cτ+r(b−W)≥2cW。                                              (3)

这里 E₀ 是能量，W 是总票重，b 是参照行高之和，τ 是分数覆盖的成本。自由块使用按名字索引的行，允许非零对角线，要求参照比较、零点前缀和所有可知的半径差都受同一票价约束。将票重与所有行高、半径和行价同乘 1/y，(3) 给出

    (2c+r)W−rb−cτy ≤ E₀/y。                                        (4)

## 2. 任意一份参照选举给出所有小比例的下界

复制 N 份选举，每份的票权和为 1，不同份的名字不重合。每个世界也复制 N 份，世界 (j,s) 在本组使用 Yₛ，外组全部名字取 Yₛd。因为 d 本就遗漏，内组引入外组名字不会增大下降；外组票每个下降至多取 Yₛd。所有世界的下降上界在第 i 票上合计 N+(Bᵢ−1)，故总量为 N(N+A)。每个名字跨世界的半径和至少 N+tₐ。只有报 a 的票才可能使后缀损失为正，损失总量至多

    N tₐ+Σ_{i 报 a} wᵢ(Bᵢ−1) ≤ N tₐ+A。

使用 Bᵢ−1 非负比给每个名字扣掉整份均价更紧。把所有世界的不等式相加，对任何抽签分布都有

    yN≤v  ⇒  F_R(1−y)≥1+2(N²−A)/(N(N+A))。

对 0<y<v 取 N=⌊v/y⌋，有 v−y≤Ny≤v，因而

    (3−F_R(1−y))/y ≤ 2A v/(v−y)²。                                 (5)

任取 b'>C_*，下确界定义给出某份参照选举使右侧的极限严格小于 b'，所以商最终小于 b'。这一方向没有交换下确界与极限。

## 3. 任意真实失败选举给出一个低能量块

现在假设 0<u<1，−log u≥1。一份真实选举在 D=3−2u 时没有安全抽签分布。不要求它有共同遗漏名。有[严格分离得到的有限攻击混合](top-k-random-upper.md)，按列半径和的最小值规范化。以下平均数按实际选民均匀取，重复选票不合并也可以，记均值为 𝔼。对每个世界 x 取一个零点 o(x)，其权为 zₓ。令

    Xₐ=Σₓ zₓxₐ，   X_d=min X=1，
    Bᵢ=Σₓ zₓ invᵢ(x)，    Zᵢₐ=Σₓ zₓ suffixᵢ(x,a)，
    M=𝔼B，    g=(1−u)M < 𝔼Zᵢₐ   对所有 a，
    pₛ=Σ_{o(x)=s} zₓx_d。

这里 d 可能被某些票列出。首名给出 Bᵢ≥1，故 0≤g<1，1−g≤u，Σp=1。每个损失 Xₐ−Zᵢₐ 非负且至多 Bᵢ。定义

    sᵢ=1−g/Bᵢ，  Pᵢ=Σ_{a 报出} (pₐ+1{a=d})，
    vᵢ=min(1,sᵢ+Pᵢ)，    ℓᵢ=1−vᵢ。

同一张票对所有列都用保留量 ℓᵢ。若 ℓᵢ>0，则该票遗漏 d。对报出的 a，只有零点在 a 之前的世界可能给出正后缀，且 d 在后缀内，因而 Zᵢₐ≤Pᵢ。对 ℓᵢ=0 的票用损失非负，统一得到

    ℓᵢ 1{报 a} ≤ Xₐ−Zᵢₐ    对所有 i,a。                             (6)

**保留总量。** 凹函数 B↦1−g/B 的切线给出 𝔼s≤u。沿用一般上界中对数扫描的逐票账目，记 πₐ=pₐ+u(−log u)1{a=d}，则

    log vᵢ−log sᵢ ≤ Σₐ πₐ(Xₐ−Zᵢₐ)/(Xₐ−g)。

对每个 a，损失除以 Xₐ−g 后的均值小于 1。故左侧均值至多 1+u(−log u)。对任意 0<s≤v≤1，先对 log(s/v) 在 u 处取切线，再用 v≤1，得到

    (1−log u)v ≤ v(log v−log s)+s/u ≤ log v−log s+s/u。

于是 𝔼v≤(2−u log u)/(1−log u)≤ℓ(u)，其中

    ℓ(u)=u+2/(1−log u) → 0。

**提取。** 以 wᵢ=ℓᵢ/选民数、uₐ=1/k 定义新票权与覆盖。以 p 为参照，令

    x'ₛₐ=Σ_{o(x)=s}zₓxₐ + 1{s=d}(1−g)，
    I'ᵢₛ=Σ_{o(x)=s}zₓ invᵢ(x) + 1{s=d}(1−g)       当 ℓᵢ>0。

零票权时，把下降项换成该行未加偏移前所有名字的半径和即可。由 (6) 和严格失败，列和为 Xₐ+1−g≥1+新覆盖率。比较由原始下降保证；不晚于 s 的前缀用对应世界 xₛ=0，正权票上的参照条件用 d 被遗漏。偏移加到半径和票价两边，正好利用了自由块允许非零对角线。于是

    W=𝔼ℓ≥1−ℓ(u)，  b=1，  τ=n/k，
    E₀=𝔼[ℓᵢ(Bᵢ−g)]≤M−g=u M≤u/(1−u)。

## 4. 代回原始随机规则

若报告比例至少为 y，则 τy≤1。把这些量代入 (4)，任意这样的失败必须满足

    c−(1+c)ℓ(u) ≤ u/((1−u)y)。                                     (7)

所以对所有 0<y≤1、0<u<1、−log u≥1、0<c≤C_*/2，

    u/((1−u)y)<c−(1+c)ℓ(u)  ⇒  F_R(1−y)≤3−2u。                    (8)

任取 0<a<c，取 u=ay，当 y 足够小时右侧条件成立，于是商最终至少为 2a。对非正的比较常数，旧的线性界足够。结合 (5)，由序拓扑中的极限判据得到 (1)。不需要任何选举序列达到上确界。结合[已核验的两边估计](top-k-five-sixths.md)，

    2/e ≤ C_* ≤ 5/6。

更强的[对数近等号排除](top-k-sparse-forest.md)仍属纸笔范围。式 (1)–(8) 及上面这条闭区间已由 Lean 覆盖，(5) 用到的复制构造以显式总价上界实现。

**对齐。** (1) 与 (2) 把真实随机单赢家、有限共同半径变分式和不平衡块的价格联在一起。进而 [SparseCoefficient.exact_cuts](../LeanSmallProblems/TopKVoting/SparseCoefficient.lean) 给出 C_*=5/6 与[同时分配判据](top-k-cut-game.md)的直接等价。它没有证明表族一定存在。(5) 与 (8) 在有限 y 有不同来源的余项，已知斜率并不能据此直接读出任意遗漏比例的精确函数。两个可检验的后续问题是怎样在互斥票组间保持共同价格，以及能否从各票的真实后缀损失收回 (7) 的松弛。

## 5. 可核验入口和复盘

* [SparseReplication](../LeanSmallProblems/TopKVoting/SparseReplication.lean) 的 realize、envelope 和 [SparseCopyRate](../LeanSmallProblems/TopKVoting/SparseCopyRate.lean) 的 bound、eventually 给出 (5)。
* [RandomUpper.normalized](../LeanSmallProblems/TopKVoting/RandomUpper.lean) 与 [LogBudget.ledger](../LeanSmallProblems/TopKVoting/LogBudget.lean) 把原先上界中的规范化和逐行估计提取为独立结论，原有上界保留。[SparseFailure](../LeanSmallProblems/TopKVoting/SparseFailure.lean)、[SparseRetention](../LeanSmallProblems/TopKVoting/SparseRetention.lean)、[SparseExtract](../LeanSmallProblems/TopKVoting/SparseExtract.lean) 依次实现 (6)、总保留量、块的全部约束和能量界。
* [SparseReturn](../LeanSmallProblems/TopKVoting/SparseReturn.lean) 的 finite、eventual 给出 (7)–(8) 及下极限方向。[SparseCoefficient](../LeanSmallProblems/TopKVoting/SparseCoefficient.lean) 的 ratios、C、uniform、tendsto、band、equality、exact_cuts 直接陈述 (1)–(2)、数值带和集合等价式。
* 相关 Lake 目标构建通过。[127 项类型和公理检查](../scripts/top-k/CheckSparseCoefficient.lean)均只依赖标准三项公理，Lean MCP 收齐 9 个模块的无错误诊断及 17 项关键声明的标准公理核验。Python 客户端在全部响应收齐后的退出清理中提示事件循环关闭，命令返回 0。Lake 和脚本不依赖该客户端。
* 此处用到的对数势与偏置 LP 的来源见[先前查重](top-k-sparse-priority.md)和[集合判据](top-k-cut-game.md)。当前工作把此前分开使用的有限估计组合起来，没有将查重范围外的优先权当作已证结论。数值还依赖一般块的非负性。尝试只检验固定层数已被[交错票族](top-k-staircase.md)排除为一般最优值算法。若改为只证 5/6 平面，则有希望利用评分允许的余量。下一阶段优先处理前驱价格的互斥总量，若该路线过度依赖共同名字，则转回对任意票的分配或后缀。
