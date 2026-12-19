# 固定间隔下 aⁿbⁿ 的渐近阶

沿用 [Gill](gill.md) 的概率自动机和严格间隔定义。固定不同字母 a,b 和 0 < δ < 1。令 K(n) = A_{P,δ}(aⁿbⁿ)。得到

    K(n) = Θδ((log n)² / log log n)，n → ∞。

下面给出两侧有限界和渐近换算。前者已经 Lean 验证，后者用经典数论，尚未写进 Lean。仅对这族串给出匹配的增长率。机器可以随 n 改变。常数可以依赖 δ。未确认首创性。

## 下界的核心是有限时间估计

[GillPeriod](../LeanSmallProblems/GillPeriod.lean) 的 Period.approx。给 k 状态行随机矩阵 P，向量 x₀ ∈ [0,1]ᵏ，xₜ₊₁ = P xₜ。给定 N,T 和 R ≥ 0，存在一组正整数环长，总和 ≤ k。其最小公倍数的任意正倍数 d，只要 N+k+d ≤ T，就对每个坐标 i 满足

    NR (x_{N+k+d}(i) − x_{N+k}(i))² ≤ 4k(k+d)² R² + (N+T)k。

长度组可依赖矩阵、向量、时间窗和 R。误差估计没有最小正转移概率参数。只知道每个固定矩阵有渐近周期，无法直接给出这里随 n 换机器时所需的一致界。

1. 记 U(i) = ∑_{t<T} xₜ(i)²，c(i,j) = ∑_{t<T} (xₜ₊₁(i)−xₜ(j))²。条件方差求和得 ∑ⱼ Pᵢⱼ c(i,j) = (PU)(i) − U(i) + x₀(i)² − x_T(i)² ≤ 1 + (PU)(i) − U(i)。
2. 允许沿 c(i,j) ≤ R 的边走，无需 Pᵢⱼ > 0。记 Sᵣ 为可走 r 步的起点集合，S₀ 为全体。递减链至多严格下降 k 次，S = Sₖ = Sₖ₊₁。从 S 的每点选一条留在 S 的允许边，得到函数 f，其余点任意补全。f 迭代 k 次后进入周期点。周期点上 f 为置换，非平凡环长之和 ≤ k，空组公倍数取 1。故 f^(k+d) = f^k。
3. 对 i ∈ S，比较 x_{t+r}(i) 和 xₜ(fʳ(i))。沿路径展开并用平方和不等式，在 t<N 上的平方误差和至多 r²R（N+r ≤ T）。分别取 k+d 和 k，终点相同。记 Zₜ(i) = (x_{t+k+d}(i)−x_{t+k}(i))²，Bₜ = ∑_{i∈S} Zₜ(i)，则 ∑_{t<N} Bₜ ≤ 4k(k+d)²R。
4. 对 S 以外的点，任意长 k 的走法至少有一条边代价大于 R。令 E = ∑_{r<k} Pʳ U，则 0 ≤ E ≤ kT。由第一步对 k 步期望代价求和，R 1_{i∉S} ≤ k + (PE)(i) − E(i)。Lean 中 barrier 直接按步数归纳。因此 RZₜ ≤ RBₜ + k + PE − E，标量按常向量处理。
5. 凸性给 Zₜ₊₁ ≤ PZₜ。把上式乘以 P^(N−t) 后在 t<N 求和，左侧至少 NR Z_N，势函数项相消，只剩 P^(N+1)E − PE ≤ kT。代入第三步即得。Lean 用 accumulate 归纳。

## 从近似周期到换串

[GillLandau](../LeanSmallProblems/GillLandau.lean) 的 landau。给定可行的 k 状态机器，取 R = 4(3k+1)/δ²，N = ⌊n/2⌋，T=2N。对串 aᵗbⁿ 和 bᵗ 从每种状态出发的接受概率列向量分别用上面的估计。设 d 为两组环长合在一起的最小公倍数。若 k+d ≤ N 且 N > 4k(k+d)²R²，则每个坐标在 N+k 与 N+k+d 的差绝对值小于 δ/2。任意公共前缀只作凸组合。先把 a 的个数从 n 增至 n+d，再把 b 的个数从 n 减至 n−d。得到另一条等长串，总损失至多 δ。这与严格间隔冲突。因此 Lean 给出

    n ≤ 2(k+d) + 8k(k+d)²R²，d ≤ g(2k)。

这里 g 是 Landau 函数。Lean 输出的是和至多 2k、最小公倍数为 d 的多重集，故可补若干长度 1 的环到 2k。由 [Landau 估计，见 Deléglise、Nicolas、Zimmermann](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.644.pdf) 的 log g(s) = O(√(s log s))，得 log n = Oδ(√(k log(2k)))。若 k ≥ (log n)² 已够，否则 log(2k) = O(log log n)。这给出所需下界。

## 匹配上界

[GillMod](../LeanSmallProblems/GillMod.lean) 的 Modular.upper。取 q 个两两互素的正整数 pᵢ，L ≤ pᵢ ≤ H，L ≥ 1。若 0 < n < Lᵗ 且 t ≤ (1−δ)q，则 q(H+2) 个状态足够。

初态均匀选一个分支。在该分支读初始的 a 时按 pᵢ 计数；读到第一个 b 时检查余数是否等于 n 的余数，此后只允许 b。每个分支预留 H 个计数状态、一个接受状态、一个陷阱。目标必被接受。其余等长串若有分支接受，则形如 aʳbˢ，r≠n，所有接受分支的模数都整除 |r−n| ∈ [1,n]。若有至少 t 个分支接受，模数乘积至少 Lᵗ>n，矛盾。错误接受概率严格低于 1−δ。

取 L = ⌈C log n⌉，H=2L，取 [L,2L] 内全部素数，t = ⌊log n / log L⌋+1。由素数定理 q ∼ L/log L，t/q → 1/C。取固定 C > 1/(1−δ)，对充分大 n 条件成立，总状态数 Oδ((log n)²/log log n)。

## 核验和相关工作

三模块全仓构建通过。Period.cycles、Period.approx、landau、Modular.upper 导入后仅依赖标准三公理，后三者另用 Lean MCP 验证。无确切数值枚举。未独立复核、人工核对或确认优先权。上界的随机模数与下界的置换阶均属经典工具。[Mereghetti、Palano、Pighizzini](https://www.numdam.org/article/ITA_2001__35_5_477_0.pdf) 研究一元循环语言的状态数，另有[一元 PFA 的确定化界](https://doi.org/10.25596/jalc-2001-481)。这里仅约束给定长度的竞争串，不能默认一台机器在所有长度上都有孤立切点。仍需深入查有限时随机矩阵幂的先例。
