# Erdős 677 工作笔记

## 不等首项、进位和单格限制

见[新推导与验证范围](erdos677-carry.md)。不等总积要保留素数指数，余量较大时可保留进位。任意正参数和任意单格均有条件有限限制，固定表有 $2k$ 条行列等式的精确检验。已更新弱幂界的短区间、最优邻项余因子、结式与上下极限。一般问题仍开放。

## 真实高度、正反窗口与放大矩阵

见[从局部构造到真实高度](erdos677-height.md)。全表乘积界把任意目标表压到唯一候选。双侧乘积判据还能判定反例是否恰好实现该表。通过行列首项的有理数幂障碍，已在显式阈值以上排除上一轮的共同放大构造及允许任意非负截距的推广。仍需处理不满足余量条件的目标表。

## 不等的最小公倍数、任意删格和无限族

见[割的等价条件、删格和变化总量](erdos677-wide.md)。全部等势割严格比较降为截断成员的最小值与最大值比较。纸笔构造表明即使每格非平凡且全部通过，周期顺序和割严格性也可共同成立。相关高度限制见上节。

## 整张矩阵的联合分布

见[联合分布、任意方向和割](erdos677-matrix.md)。同一最高素数幂必须在同一格通过所有观测。已证明等势割的严格不等式、最小反例子窗口约束、正反首项联合界及允许任意未覆盖部分的多方向整除。显式严格 Hall 阈值和增长极限含纸笔论证。

## 2026-12-20 任意因子族

见[任意指标族、列集与统一指数](erdos677-factors.md)。已证明任意指标族的乘积取值和构造、有限支撑及给定高阶证书后的任意列集约束。一般高阶证书的存在性含纸笔证明。

## 2026-12-20 单行失败的范围

见[单行失败与中心数的两因子上界](erdos677-row-failure.md)。异奇偶格有直接失败条件。奇数长度的中心行可用二阶展开联合限制任意两列。一般猜想仍未解决。

## 2026-12-20 统一处理任意长度

见[六个一维余弦和的比较](erdos677-sums.md)。包含外部进展复核、Lean 有限判据、纸笔超多项式排除范围和有限素数窗口的局限。续攻见[跨段公因数与高阶辅助多项式](erdos677-gcd.md)，已处理一次式抵消并推导大高度下所有位置对的共同约束。再见[割不等式和两组匹配](erdos677-cuts.md)，从任意行列子集的联合约束得到两组不共边的匹配和完美匹配的显式条件。后续[互素因子与多方向配对](erdos677-packets.md)覆盖单向整除，含大格插值判据、多个方向同时配对和所有格集的总量约束。[对角线商与有限递推](erdos677-diagonal.md)进一步给出中心带乘积下界及间距两邻项的大素因子排除定理。续见[反对角线与中心交点](erdos677-reflect.md)，含两种递推的共同因子、逐侧下界及 $X\pm1$ 的排除条件。[中心带交集](erdos677-overlap.md)给出两带各自独有部分的乘积和占用格数下界。[任意半宽与局部配对](erdos677-radius.md)给出两带分别选宽的联合约束、删线后的两组匹配和高阶交集估计。[正反窗口与素数幂拆分](erdos677-lift.md)给出任意整数斜率的精确公因数公式、邻项的素数幂排除条件及有界余因子下的高度上界。[周期系数与交点](erdos677-state.md)证明周期性、系数乘积整除、两项恢复与单行唯一性，并对整组相交窗口消元。[区域同余与失败格子](erdos677-signal.md)说明不同区域都在检验同一个整数差，并给出有条件的单行判据、删线判据与失败格子的完美匹配。下文按原研究历程保留。

## 题目与忠实性
M(n,k) = lcm(n+1..n+k)。问：m 与 n 区间不相交时 M(m,k) 能否等于 M(n,k)。
- 措辞（2026-11-30 更正）：erdosproblems.com 原文为 m ≥ n+k，与 formal-conjectures 相同；erdosproblemaday 称 Erdős 1979 年原文为 m > n+k。两者有出入，原始论文未核实。`statementStrict_iff_statementFC` 证明两种写法等价，所以这一出入不影响结论。（此前这里写的"原始表述为 m > n+k、formal-conjectures 更强"是把未核实的说法当成了事实。）

## 外部已知进展（来源 https://erdosproblemaday.com/day/677-lcm-bridge ，AI 辅助的项目追踪站，未经同行评审，视为线索）
- k=2：M = (n+1)(n+2) 严格递增，无重合。
- k=3：唯一重合 (2,3)，区间重叠；证明用 ℤ[∛2] 三次单位方程（页面未手工复核）。
- k=4：已闭合，唯一重合 (1,2) 重叠；Pell 方程 V²−3U²=−2 + 模 8、模 48 同余覆盖 + 二次互反律（页面用脚本检查）。
- k=5：开放，归约到 7 条亏格 6 曲线。
- k=6：重叠情形已分类；不相交情形归约到 4 条椭圆曲线整点，需椭圆对数 + Mordell–Weil 筛。
- 边界 m=n+k：页面称对所有 k 不可能（Sylvester–Schur + Nagura）。
- 页面指出：素数幂路由法单独无法解决一般 k（CRT 可构造满足所有局部约束的假碰撞）。

## 我们自己的初等结论（待 Lean 形式化），记 P(m)=(m+1)…(m+k)，d=m−n
- L1 素数幂引理：若 [m+1,m+k] 含素数幂且 m ≥ n+k，则 M(m,k) ≠ M(n,k)。（素数幂 q ≥ m+1 > n+k，n 区间无元素被 q 整除，p 进赋值比较。）
- L2 损耗因子：c(m)=P(m)/M(m,k) 是整数且整除 (k−1)!。只来自 ≤k 的素数，随 m 周期变化（已数值核对 k≤8, m<3000；k=3 时 c∈{1,2}，k=6 时 c∈{12,24,60,120}）。
- L3 窗口：若 M(m,k)=M(n,k) 则 c(n)P(m)=c(m)P(n)，故 P(m) ≤ (k−1)!·P(n)；等价地 d ≲ (1−((k−1)!)^{−1/k})·m。
- L4 差整除：若相等，则 M(m,k) 整除 lcm(d−k+1..d+k−1)。（对每个 p，两边各取达到最高次幂 p^a 的元素，p^a 整除其差，差落在 [d−k+1,d+k−1] 且非零。）推论：固定 d 时 m 有上界；区间每个元素整除该 lcm，因而是 (d+k−1)-光滑的。
- 合并归约：反例必须同时满足"区间不含素数幂"、L3 窗口、L4 整除。这是归约，不是解决。

## 已排除的思路（不要再做）
- "L_W 无远距离长度 k 连续因子"子猜想：数值上不成立（如 k=3, d=9, m=19, n=10：20,21,22 均整除 lcm(7..11)=27720；k=3 直到 d≈988 仍有），单向整除条件太弱。
- 用 Pell 方程做 k=2：所依据的公式错误，相邻整数互素，k=2 是平凡的。
- 用模筛选推出 d 有界：剩余类含无穷多整数，局部条件推不出整体有界。
- 对 k=5 用 Baker：曲线分支给出的有理逼近精度约 1/d²，Dirichlet 定理保证任何无理数都有，推不出矛盾。
- 对原问题直接套 S-unit 方程：m 无界时素数集合不固定。
- "d 远小于 m 因而是光滑数间隙问题"：d 可达 m 的常数比例。

## 任务（按优先级）
T1 Lean：k=2 定理；L1–L4 及合并归约定理。
T2 Lean：形式化 k=4（以页面思路为蓝本）。先评估 Mathlib 的 Pell 方程库和二次互反律是否够用，再动手。若页面论证有缺口，记录在笔记里。
T3（可选，外部计算）：用 SageMath 的 integral_points() 计算 k=6 的四条椭圆曲线（对应比值 2, 5/2, 5, 10）的整点。结果标注为"计算机辅助、未经 Lean 验证"。
T4（低优先级）：边界情形 m=n+k。所需 Nagura 定理大概率不在 Mathlib 中，先评估。

## 规则
- 外部软件只用于探索；结论必须在 Lean 里证，做不到就在 README 写明依赖。
- README 对每条结论标注可信度：内核检查（decide 等）/ native_decide / 外部计算 / 仅为页面声称。
- 卡住时把已尝试路线和卡点写进本笔记再提交，不要只留在对话里。
- 直接提交到 main。

## 进展记录

### T1（已完成，提交于 main）
- 已在 Lean 中证明（`LeanSmallProblems/Erdos677.lean`，无 `sorry`，只用标准公理）：
  - k=2：`lcmInterval_two`（显式公式）、`lcmInterval_two_strictMono`（严格递增）。
  - L1：`erdos_677_L1`（关键引理 `exists_pow_dvd_of_pow_dvd_lcmInterval`：素数幂整除区间 lcm ⇒ 整除区间中某个元素）。
  - L2：`lossFactor_dvd_factorial`、`prime_lt_of_dvd_lossFactor`。
  - L3：`lossFactor_mul_prod_eq`、`prod_le_factorial_mul_prod`、`pow_le_of_lcmInterval_eq`（显式形式 `(m+1)^k ≤ (k−1)!·(n+k)^k`，代替笔记里的近似式 `d ≲ …`）。
  - L4：`lcmInterval_dvd_lcmInterval_diff`；推论 `pow_le_of_lcmInterval_eq_diff`（固定 d 时 m 有界）、`smooth_of_lcmInterval_eq`（光滑性）。
  - 合并归约：`counterexample_necessary`。
  - 忠实性：`statementFC_imp_strict`（`m ≥ n+k` 版本蕴含 `m > n+k` 版本；原名 `statementFC_imp_original`）。
- L2 的周期性已由 [Period.periodic](../LeanSmallProblems/Erdos677/Period.lean) 形式化，周期可取 lcm(1..k−1)。见[逐层消去与新高度界](erdos677-state.md)。

### T2（k=4：已完成，提交于 main）
- 结论：`lcmInterval_four_classification`：若 n < m 且 M(m,4) = M(n,4)，则 (m,n) = (2,1)。`erdos_677_k_four`：k=4 时猜想（m ≥ n+4 版本）成立。只用标准公理，无 `native_decide`。
- Mathlib 评估：
  - Pell：Mathlib 有 `Pell.Solution₁`（x² − dy² = 1）和 `PellMatiyasevic`（d = a² − 1）。这里要的是范数 −2 的方程，自己写下降法更直接：若 V ≥ 2，(U,V) ↦ (2U − 3V, 2V − U) 给出更小的正解。所以**没有用** Mathlib 的 Pell 库。
  - 二次互反律：Mathlib 的 `jacobiSym.mod_right`（J(a|b) 只依赖 b mod 4|a|）、`ZMod.nonsquare_of_jacobiSym_eq_neg_one`，加上 `norm_num` 的 Jacobi 符号求值扩展，就够用了，不需要手动调用互反律。
- 实际采用的论证（与页面不同，页面写的是"模 8、模 48、三个素数"，细节无法复核）：
  1. 2·gcd(n+1,3)·M(n,4) = P(n)，所以重合 ⇒ m ≡ 2 (mod 3)、n ≢ 2 (mod 3)、P(m) = 3P(n)。
  2. U = m²+5m+5、V = n²+5n+5 满足 U² − 3V² = −2；全部正解为 U_j + V_j√3 = (1+√3)(2+√3)^j。
  3. 模 3：(U_j, V_j) mod 3 以 6 为周期，U ≡ 1、V ≡ 2 ⇒ j ≡ 2 (mod 6)，j = 2 + 6t。t = 0 ⇒ (m,n) = (2,1)。
  4. x_r + y_r√3 = (2+√3)^r，x_{2r} = 2x_r² − 1，U_{j+2r} ≡ −U_j、V_{j+2r} ≡ −V_j (mod x_r)。
     - t 奇：r = 3，x_3 = 26，U_j ≡ −19 (mod 13) ⇒ (2m+5)² ≡ 7 (mod 13)，而 7 不是模 13 的平方剩余。
     - t = 2^a·s（a ≥ 1，s 奇）：r = 2^a，V_j ≡ −11 (mod x_r) ⇒ (2n+5)² ≡ −39 (mod x_r)；x_{2^a} ≡ 7（a=1）或 97（a≥2）(mod 156)，所以 J(−39 | x_r) = J(−39 | 7 或 97) = −1，矛盾。
- 注：只用 4V+5 是平方数这一条不够（数值上 j = 0, 2, 3 都成立）；只用 4U+5 也不够（j = 0..3 都成立）。必须结合模 3 条件（排除 j = 3，它对应 P(6) = 3P(4)，但 m = 6 ≢ 2 mod 3），并在两种情形里分别用 U 和 V。
- 页面论证是否有缺口：页面只给了梗概，无法逐步复核。我们的论证独立且已在 Lean 中完成，不依赖页面。

### T3（k=6 外部计算：部分完成，卡点已记录）
- 推导（数值核对）：k=6 时 c(x) ∈ {12, 24, 60, 120}，只依赖 x mod 60。重合 M(m,6) = M(n,6)（n < m）⇔ P(m) = ρ·P(n)，其中 ρ = c(m)/c(n) ∈ {2, 5/2, 5, 10}。令 S = m²+7m、T = n²+7n，F(s) = (s+6)(s+10)(s+12)，就得到四条平面三次曲线 C_ρ：b·F(S) = a·F(T)（ρ = a/b）。
- Sage（passagemath 10.8，`scripts/erdos677/k6_curves_sage.py`）：以 (−6,−6) 为基点化成 Weierstrass 极小模型：
  - ρ=2：[0,−1,0,−65,261]，导子 71688，秩 3，挠群平凡
  - ρ=5/2：[0,1,0,−1633,32963]，导子 9544200，秩 3，挠群平凡
  - ρ=5：[0,−1,0,−408,6912]，导子 3224400，秩 3，挠群平凡
  - ρ=10：[0,1,0,−1633,97763]，导子 20041800，秩 3，挠群平凡
  （秩由 Sage/mwrank 算出，属于外部计算。）
- **卡点：`integral_points()` 不能直接用。** C_ρ 的无穷远点定义在 ℚ(∛ρ) 上（ρ 不是立方数），所以 C_ρ 上的整点经过双有理映射到 Weierstrass 模型后不一定是整点，也不一定是 S-整点。要严格求出 C_ρ 的整点，需要对非 Weierstrass 模型做 Baker 界加椭圆对数（Tzanakis 型方法，或 Magma 的相应功能）。目前没有做。另外，对大的 S、T，(3S+28)/(3T+28) 逼近 ∛ρ 的误差是 O(1/T²)，只是 Dirichlet 量级，初等逼近论推不出矛盾。
- 数值搜索（`scripts/erdos677/k6_search.py 1000000 2000000`，外部计算）：
  - n ≤ 10⁶ 内，M(m,6) = M(n,6)（n < m）只有 (n,m) = (3,4)、(5,6)、(13,15)，全是重叠区间。
  - C_ρ 在 0 ≤ T ≤ 2·10⁶ 的整点：ρ=2：(20,14)、(78,60)、(330,260)；ρ=5/2：(44,30)；ρ=5：无；ρ=10：(58,22)。其中形如 (m²+7m, n²+7n) 的恰好对应上面三组重合，(20,14) 和 (58,22) 不是这种形式。

### T4（边界情形 m = n+k：评估完成，部分结果已形式化）
- Mathlib 现状：有 Bertrand 公设（`Nat.exists_prime_lt_and_le_two_mul`），**没有** Sylvester–Schur，也**没有** Nagura 定理（在 Mathlib 源码中搜索 sylvester/nagura，没有相关结果）。
- 已在 Lean 中证明：
  - `lcmInterval_ne_of_isPrimePow_left`（L1 的对偶）：素数幂 q ∈ [n+1, n+k]、m ≥ n+k、m + k < 2q ⇒ M(m,k) ≠ M(n,k)。
  - `erdos_677_boundary_of_lt`：k ≥ 1、n < 2k ⇒ M(n+k,k) ≠ M(n,k)。证明：Bertrand 给出素数 p ∈ ((n+2k)/2, n+2k]，且 p > n。p 在右区间时用 L1；在左区间时 2p > n+2k，用对偶。
- 剩余情形 n ≥ 2k：右区间 [n+k+1, n+2k] 必须不含素数幂（L1）。左区间里的素数幂 q 也不能满足 2q > n+2k。要排除这种情况，需要"(N, 6N/5] 内有素数"（Nagura，N ≥ 25）之类的结果，以及 Sylvester–Schur（k 个连续大于 k 的整数之积有大于 k 的素因子）。
- 下一步可选：在 Lean 中形式化 Nagura 型的 Bertrand 加强（类似 Mathlib Bertrand 的证明，需要更精细的二项式系数估计），工作量较大。注意 n ≤ 100、k ≤ 30 的边界情形已被 `erdos_677_k_le_30_n_le_100` 覆盖。

### T4 补充：用 L4 处理边界情形（按讨论中的建议）
- 边界 m = n+k 时 d = k，L4 给出 M(n,k) = M(n+k,k) ∣ lcm(1..2k−1)。因此 [n+1, n+2k] 这 2k 个连续整数**全部**整除 lcm(1..2k−1)（`boundary_dvd_lcm`），区间里不能有 ≥ 2k 的素数（`erdos_677_boundary_of_prime`）。再用关键整除引理（对 2k 长的区间）得到 (n+1)⋯(n+2k) ≤ (2k−1)!·lcm(1..2k−1)，即 2k·C(n+2k,2k) ≤ lcm(1..2k−1)（`boundary_prod_le`）。
- 由此得到只依赖 k 的判据：若 (2k−1)!·lcm(1..2k−1) < (2k+1)⋯(4k)，则 n ≥ 2k 被大小估计排除，n < 2k 被 Bertrand 排除，边界情形对所有 n 成立（`erdos_677_boundary_of_cond`）。
- 已用内核计算验证 1 ≤ k ≤ 500 时判据成立，得到 `erdos_677_boundary_k_le_500`：**对 k ≤ 500 和所有 n，边界情形成立**。K = 1000 也能过，但峰值内存约 12GB，所以只放了 500。
- 数值上（外部计算，`k ≤ 300`），用真实的 lcm 值，大小不等式在 n 约 ≥ 1.12k 时就失效了，余量很大，判据应当对所有 k 成立。
- **对一般 k 的卡点**：需要证明对所有 k，lcm(1..2k−1) < 2k·C(4k,2k)（或类似界）。Mathlib 只有 primorial(N) ≤ 4^N，由此只能得到 lcm(1..N) ≤ 4^N·N^{π(√N)}。而 2k·C(4k,2k) ≈ 16^k/√k 与 4^{2k} 同阶，次指数因子 N^{π(√N)} 会让不等式失败（用这个上界只能排除 n ≥ 约 3k）。可能的出路：
  1. 在 Lean 中证明更好的 Chebyshev 上界（例如 ψ(x) ≤ 1.11x，即 lcm(1..N) ≤ 3.1^N），工作量较大；
  2. 证明短区间素数定理（2k ≤ n < 3k 时 (n, n+2k] 中有素数，即 (x, 5x/3] 中有素数），可仿照 Mathlib 的 Bertrand 证明；
  3. 形式化 Sylvester–Schur（n ≥ 2k 时 C(n+2k,2k) 有 > 2k 的素因子，正好与"区间元素都整除 lcm(1..2k−1)"矛盾）。

### 维护记录（2026-11-30）
- 分支清理：本地 `claude/lean-formalized-problems-list-7l5bk8` 已删除。远程的 `claude/lean-formalized-problems-list-7l5bk8`、`claude/lean4-mathlib-setup-g86ebo` 已确认完全包含在 main 中（`git merge-base --is-ancestor`），但本会话的代理禁止删除远程分支（git push --delete 和 GitHub API 都返回 403），需要在 GitHub 网页上手动删除。
- k=4 先例检索（截至 2026-11-30）：lefttosolve2/open-math-agents 的 `reductions/Erdos677.erdos_677.R2.lean`（PR #36580，2026-11-28，@phase-shift-lab）已有 k=4 的完整 Lean 证明（自述只用标准公理，方法与我们相近），所以本项目**不是**第一个。README 已如实写明检索范围和先例。

### T5：边界情形一般 k 的三段方案与常数（动手前的计算）
记 N = 2k−1。已知 k ≤ 500 由内核检查覆盖（`erdos_677_boundary_k_le_500`）。对 k ≥ 501 分三段：

**A 段：n < 2k（已完成，对所有 k 成立）。** `erdos_677_boundary_of_lt`（Bertrand）。

**B 段：2k ≤ n < 3k，需要短区间素数。**
- 只要 (n, n+2k] 中有素数 p，就有 p > n ≥ 2k，由 `erdos_677_boundary_of_prime` 得出矛盾。
- n < 3k 时 n + 2k > 5n/3，所以只需：**对 x ≥ 1002，(x, 5x/3] 中有素数**。
- 用 El Bachraoui 型结论（m ≥ 1 时 (2m, 3m] 中有素数）就够：取 m = ⌈n/2⌉，则 (2m, 3m] ⊂ (n, n+2k]，条件 3m ≤ n+2k 在 n ≤ 4k−3 时成立。
- 外部数值核对：2 ≤ x < 10⁵ 时 (x, ⌊5x/3⌋] 都有素数；1 ≤ m < 5·10⁴ 时 (2m, 3m] 都有素数。
- **难点**：只用 Mathlib 的 primorial ≤ 4^x，最朴素的单个二项式论证在 5/3 和 3/2 两个比例下都差一点（4^{5x/6} 对 e^{1.12x}；8^m 对 6.75^m）。必须像 El Bachraoui / Loo 那样把素数分成很多段，各段用不同的二项式系数控制，再配合 Stirling 型的阶乘上下界。
  - Loo（arXiv:1110.2377，[3n, 4n]）分了约 20 段，解析估计只在 n > e¹² 时成立，更小的 n 靠直接验证。
  - El Bachraoui 原文（Int. J. Contemp. Math. Sci. 1 (2006) 617–621）我们没有拿到全文。
- 预计这是整个 T5 中工作量最大的部分（几百到上千行）。

**C 段：n ≥ 3k，大小估计（可只用 Mathlib 现有结果）。** 不等式链：
1. `boundary_prod_le`：2k·C(n+2k, 2k) ≤ lcm(1..N)。
2. lcm(1..N) ≤ N^{⌊√N⌋}·4^N。理由：p ≤ √N 的素数各贡献 p^{⌊log_p N⌋} ≤ N，个数 ≤ ⌊√N⌋；其余素数的指数为 1，乘积 ≤ primorial(N) ≤ 4^N（Mathlib `primorial_le_4_pow`、`Chebyshev.lcmUpto_eq_prod_pow_log`）。
3. C(4k, 2k) ≥ 16^k/(4k+1)（Mathlib `Nat.four_pow_le_two_mul_add_one_mul_central_binom`）。
4. n ≥ 3k 时 C(n+2k, 2k) ≥ C(5k, 2k) ≥ C(4k, 2k)·(5/3)^k（相邻比 (N'+1)/(N'+1−2k) ≥ 5/3）。
5. 合起来只需对 k ≥ 501 证明 **5^k · 8k > 3^k · (4k+1) · (2k−1)^{⌊√(2k−1)⌋}**。
   - k = 501 时取对数的余量约 42。抽样到 k = 2·10⁵ 都成立，余量单调递增（外部数值）。
   - 若把 c 从 3 降到 2.8，k = 501 处余量只剩约 2.6，所以选 c = 3。
   - 形式化时需要一个"对所有 k ≥ 501"的实分析不等式，可仿照 Mathlib `Bertrand.real_main_inequality`。

**衔接：** k ≤ 500 用内核检查；k ≥ 501 时，A 段覆盖 n < 2k，B 段覆盖 2k ≤ n < 3k（需要 x ≥ 2k ≥ 1002 的短区间素数），C 段覆盖 n ≥ 3k。三段无缝衔接。

**实施顺序：**
1. 先形式化 C 段。
2. 把 B 段需要的短区间素数定理写成显式假设 `ShortIntervalPrime`（类似 `ChanTheorem1`），先得到"边界情形 ⇐ ShortIntervalPrime"的条件定理。
3. 再攻 B 段本身（El Bachraoui 型证明的形式化）。

### T5 进展
- **C 段完成**（Lean，只用标准公理）：`erdos_677_boundary_large`：k ≥ 501、n ≥ 3k 时 M(n+k,k) ≠ M(n,k)。用到的引理：
  - `lcmUpto_le`：lcm(1..N) ≤ N^{⌊√N⌋}·4^N，基于 Mathlib `Nat.lcmUpto_eq_prod_pow_log`、`primorial_lt_four_pow`。
  - `pow_four_mul_three_pow_le`：s ≥ 28 时 (s+1)⁴·3^s ≤ 5^s，对 s 归纳。
  - `three_pow_mul_pow_sqrt_le`：k ≥ 501 时 3^k·(2k−1)^{⌊√(2k−1)⌋} ≤ 5^k。原计划要做的实分析不等式，改用纯离散论证完成：由 N < (s+1)²、s² ≤ 2k，两边平方后套用上一条。不需要实分析。
  - `five_pow_mul_choose_le`：5^j·C(4k,2k) ≤ 3^j·C(4k+j,2k)（j ≤ k）。
  - `prodI_eq_factorial_mul_choose`：(n+1)⋯(n+k) = k!·C(n+k,k)。
- **条件定理**：`erdos_677_boundary_of_shortIntervalPrime`：在 `ShortIntervalPrime`（m ≥ 501 ⇒ (2m,3m] 中有素数）下，边界情形对所有 k ≥ 1、所有 n 成立。B 段取 m = ⌈n/2⌉，素数 p ∈ (2m,3m] ⊂ (n, n+2k]（n ≤ 4k−3 时成立），再用 `erdos_677_boundary_of_prime`。
- **剩余工作**：形式化 `ShortIntervalPrime` 本身。

### T5：B 段（短区间素数）的卡点分析（2026-11-30）
目标：在 Lean 中证明 `ShortIntervalPrime`（m ≥ 501 ⇒ (2m, 3m] 中有素数）。初步估算（取对数，单位为 m）：
- C(3m, m) ≈ e^{1.909m}。素数 p 在 C(3m,m) 中的指数是 v = ⌊3t⌋ − ⌊t⌋ − ⌊2t⌋，t = m/p。当 t 的小数部分落在 [1/3, 1/2) ∪ [2/3, 1) 时 v = 1，否则 v = 0。对应的非零段有 (2m,3m]、(m,1.5m]、(2m/3,3m/4]、(m/2,3m/5]、(2m/5,3m/7]、(m/3,3m/8]、……
- 若 (2m,3m] 中没有素数，需要给其余非零段的素数乘积一个上界。只用 Mathlib 的 primorial ≤ 4^x，加上"(a,b] 中的素数整除某个二项式系数"，能得到的最好组合是：(m,1.5m] 用二项式 C(1.5m, 0.5m)，指数 0.955；(2m/3,3m/4] 用二项式，指数 0.262；≤ 3m/5 的全体素数用 4^x，指数 0.832。合计约 2.05 > 1.909，**推不出矛盾**。
- 真实值有很大余量：各段素数乘积真实约 e^{0.8m}。问题只在于手头的上界工具太粗：单个二项式会把很多别的素数也算进去。
- El Bachraoui（2006）和 Loo（2011, [3n,4n]）的证明用多个二项式（Loo 用了 A、B、C、D 四个"广义二项式"）同时覆盖多段，加上 Stirling 型阶乘上下界（Robbins 1955）。Loo 的解析部分只在 n > e¹² 时成立，n < e¹² 靠直接验证。El Bachraoui 原文我们没拿到，具体分段未知。
- 结论：B 段是一个独立的较大形式化项目，预计至少几百行。需要的组件有：Stirling 上下界（Mathlib 有 `Stirling` 相关结果，需要检查能否给出显式的 Robbins 型界）、多段分解、有限部分的素数链（可仿照 Mathlib Bertrand 的 `exists_prime_lt_and_le_two_mul_succ`）。

**备选路线：改进 primorial 上界，从而完全绕开 B 段。** 若能证明 primorial(x) ≤ b^x（b < 4），C 段的大小估计可以下探到 n ≥ 2k：
- b = 3：k = 501 时 n = 2k 处的余量约为 e^{288}/e^{218}，足够，B 段不再需要。
- b = 3.5：k = 501 处余量为负，要把内核检查推到更大的 k 才能衔接。
- primorial ≤ 3^x 等价于 θ(x) ≤ x·ln 3 ≈ 1.0986x。这在数学上成立（Rosser–Schoenfeld：θ(x) < 1.01624x），但 Chebyshev 经典初等方法给出的是 ψ(x) ≤ 1.1055x，略大于 ln 3，不够。要用更精细的初等方法（如 Sylvester 的改进），工作量不比 B 段小。

**当前状态：** 边界情形 = 内核检查（k ≤ 500）+ A 段（Bertrand）+ C 段（大小估计），已在 Lean 中完成；B 段是唯一缺口，以显式假设 `ShortIntervalPrime` 的形式出现在 `erdos_677_boundary_of_shortIntervalPrime` 中。

### T5 更正：B 段其实不需要（2026-11-30 核对）
**结论：** 在 n = 2k−1 处推出矛盾，只需 lcm(1..N) ≤ e^{cN}（N = 2k−1），且 c 小于阈值 c*(k) = ln(2k·C(4k−1, 2k))/N。数值核对（外部计算，`scripts` 外的临时脚本）：

| k | n = 2k−1 处的 c* | n = 2k 处的 c* |
| --- | --- | --- |
| 501 | 1.389866 | 1.390559 |
| 1000 | 1.388256 | 1.388603 |
| 10⁴ | 1.386548 | 1.386583 |
| 10⁵ | 1.386325 | 1.386329 |

c* 渐近于 ln 4 = 1.386294，并且**对每个 k 都严格大于 ln 4**：2k·C(4k−1,2k) = k·C(4k,2k) ≥ k·16^k/(4k+1) > 16^k/4 = 4^{2k−1}。所以 **c = ln 4 本身就够了**，即只需 **lcm(1..N) ≤ 4^N**（ψ(N) ≤ N ln 4）。这时 B、C 两段一起被大小估计覆盖（n ≥ 2k），n < 2k 由 Bertrand 覆盖，连 k ≤ 500 的内核检查都不再必要。

**之前为什么错误地得出"需要 primorial ≤ 3^x"：**
1. 我用 lcm(1..N) ≤ N^{⌊√N⌋}·primorial(N) ≤ N^{⌊√N⌋}·4^N 估计 lcm。N = 1001 时这相当于 c ≈ 1.600，超过阈值 1.39。多出来的 N^{⌊√N⌋} 是绕道 primorial 的产物：把 p ≤ √N 的素数幂各粗略地放大到 N。
2. 为了吸收这个次指数因子，我转而要求 primorial ≤ b^x 有指数级余量，于是算出 b = 3 够、b = 3.5 不够。
3. 又把 θ 和 ψ 混在一起：真正需要的是 ψ 的上界（lcm = e^ψ），它根本没有 N^{√N} 因子。用 ψ 来看，经典 Chebyshev 常数 1.1055 远小于 1.39，完全够用；甚至平凡的 ψ(N) ≤ N ln 4 也够。"Chebyshev 的 1.1055 > ln 3 所以不够"这句话是错的。
（之前"C 段只能下探到 n ≥ 3k"的说法同样是这个粗糙上界导致的。）

**现成结果检索：**
- Mathlib（本项目的版本）：
  - `Chebyshev.theta_le_log4_mul_x`：θ(x) ≤ x ln 4，只针对 θ。
  - `Chebyshev.psi_le`：ψ(x) ≤ x ln 4 + 2√x ln x。多出的 2√x ln x 远大于阈值余量 ½ln N，不够。
  - `psi_le_const_mul_self`：常数是 ln 4 + 4，不够。
  - `Nat.mul_four_pow_le_lcmUpto` 是下界。
  - **没有 lcm(1..N) ≤ 4^N。**
- PrimeNumberTheoremAnd（main，2026-11-26，toolchain v4.36.0）：`IEANTN/Chebyshev.lean` 有 `Chebyshev.psi_upper_clean : ψ x ≤ 1.11 x`（x > 0），用的是 Chebyshev 的 ν = 1 − 2 − 3 − 5 + 30 比值（Diamond 的写法），文件 664 行，无 `sorry`。但是：
  - 它经 `psi_num_2` 依赖 `native_decide`（对 N ≤ 11723 暴力检查），会引入 `Lean.ofReduceBool` 公理，违反本项目"不用 native_decide"的规则；
  - 它依赖 LeanCert（module_system 分支），toolchain 与本项目不同。
  - 结论：不宜直接引入，可以作为参考。

**最简单的补法：自己证 lcm(1..N) ≤ 4^N（不需要任何 Chebyshev 比值）。**
- 关键引理：lcm(1..N) ∣ lcm(1..⌈N/2⌉)·C(N, ⌊N/2⌋)。对每个素数 p，记 e = ⌊log_p N⌋、e' = ⌊log_p ⌈N/2⌉⌋：
  - 若 e > e'，则 ⌈N/2⌉ < p^e ≤ N，由 Kummer 定理，在第 e 位上 ⌊N/2⌋ 与 ⌈N/2⌉ 相加有进位，所以 v_p(C) ≥ 1；
  - 又 p^{e'+2} > p·⌈N/2⌉ ≥ N，所以 e ≤ e'+1。
- 再用 C(2m+1, m) ≤ 4^m（Mathlib `Nat.choose_middle_le_pow`）和 C(2m, m) ≤ 4^m（`Nat.centralBinom_le_four_pow`），对 N 强归纳得 lcm(1..N) ≤ 4^N（奇偶两种情形都成立）。
- 需要的 Mathlib 组件都在：`Nat.factorization_lcmUpto`（v_p = ⌊log_p N⌋）、`Nat.Prime.multiplicity_choose` / `emultiplicity_choose`（Kummer，按进位计数）、`Nat.factorization_prime_le_iff_dvd`。
- 外部数值核对：N ≤ 20000 时 lcm(1..N) ≤ 4^N 都成立，max ln(lcm)/N = 1.0388。
- 工作量估计：lcm 引理约 100–150 行（主要是 Kummer/multiplicity 与 factorization 之间的接口），最终拼装约 30 行。远小于 El Bachraoui 型的短区间素数。
- 对比：若想要 c < ln 4 的余量，最经典的是 Chebyshev 的 30 项比值（常数 1.1056），也就是 PNT+ 的做法：几百行，外加数值部分。这里用不上。

### T5 完成（2026-11-30）
- `lcmUpto_dvd_lcmUpto_half_mul_choose`（Kummer）与 `lcmUpto_le_four_pow`：lcm(1..N) ≤ 4^N。
- `erdos_677_boundary`：边界情形对所有 k ≥ 1、所有 n 成立（n < 2k 用 Bertrand，n ≥ 2k 用大小估计）。
- `statementStrict_iff_statementFC`（原名 `statementOriginal_iff_statementFC`）：m ≥ n+k 与 m > n+k 两种表述等价。
- `#print axioms` 只有 propext、Classical.choice、Quot.sound。
- 已删除被取代的内容（git 历史中仍可查）：`ShortIntervalPrime` 条件定理、带 √N 因子的 lcm 上界与 C 段、k ≤ 500 的边界内核检查。
- 检索（open-math-agents 全部 677 文件、formal-conjectures PR #8441、GitHub、erdosproblemaday、Zulip）：
  - 未发现边界情形或等价性的 Lean 证明；
  - 发现 open-math-agents 已有 k = 3 的无条件 Lean 证明（857 行；另一路线经 Thue 方程，用 Euler 下降和 Skolem 方法）。README 已据实更新。
- 原题措辞：erdosproblemaday 称 1979 原文为 m > n+k，formal-conjectures 的 docstring 为 m ≥ n+k。当时 erdosproblems.com 返回 403/429，无法核实。（2026-11-30 更新：erdosproblems.com 原文为 m ≥ n+k；1979 年原始论文仍未核实。等价性定理使这一出入无关紧要。）

### 投稿评估：边界情形与等价性（2026-11-30）

#### A. lefttosolve2/open-math-agents（Left to Solve）
规则来源：仓库的 README.md、CONTRIBUTING.md、VERIFY.md、tools/lint.py（main，2026-11-30）。
- **接受什么：** 只接受 Lean 文件，由 CI 检查器（`check-proof.yml` + `tools/check.sh`）判定，"本地能编译"不算数。文件有三类：
  - `proofs/<id>.lean`：证明目录里已有的目标（上游 formal-conjectures 的声明，用 `type_of% @Upstream.decl` 锁定，不能弱化）；
  - `reductions/<X>.R<n>.lean`：把一个目标拆成 2–4 个 `def Hk : Prop`，并给出 `theorem main : H1 → … → Hk → 目标`；
  - `proofs/<X>.R<n>.H<k>.lean`：证明已合并归约中的某一步，写作 `theorem OMA.solution : OMA.R_<…>.H<k> := …`。
- **格式限制（lint.py）：**
  - 单文件；第一行必须是 `import <目标模块>`，其后只能 import Mathlib；
  - 禁止 `sorry`/`axiom`/`native_decide`/`attribute`/`notation`/`macro`/各种 `#` 命令；
  - `set_option` 只允许数值型的 `maxHeartbeats` 等，且必须带 `in`；
  - 公理只能是 propext、Classical.choice、Quot.sound；文件 ≤ 512 KiB。
  - 编译环境是固定的 formal-conjectures 提交：Lean 4.33.1，Mathlib `0df444a`。
- **边界情形本身不是现成目标。** 需要先提交一个归约，再提交其中一步的证明，两个 PR 先后进行（"a step needs its reduction merged first"）。两种可选的拆法：
  1. **根层（推荐）**：`reductions/Erdos677.erdos_677.R3.lean`。
     - `H1 := ∀ m n k, 0 < k → m > n + k → lcmInterval m k ≠ lcmInterval n k`（严格表述；erdosproblemaday 称这是 1979 年原文的写法，未核实）；
     - `H2 := ∀ n k, 0 < k → lcmInterval (n + k) k ≠ lcmInterval n k`（边界情形）；
     - `main` 只需几行。
     - 然后提交 `proofs/Erdos677.erdos_677.R3.H2.lean`（我们的边界证明）。
     - 合并后，根问题剩下的开放部分恰好是原题的严格表述，等价性在这套体系里也就得到了体现。
  2. **接到现有分支**：`reductions/Erdos677.erdos_677.R1.H4.R2.lean`，把 k ≥ 5 拆成边界情形和严格情形。这样可以和他们已完成的 k ≤ 4 部分直接拼接。
- **移植工作量：** 我们的边界证明要改成单文件，约 350–450 行。具体要做：
  - 去掉 module 系统（`module`、`public import`、`@[expose] public section`）；
  - 改用上游的 `Finset.lcmInterval`；
  - 把 `lia` 换成 `omega`（固定的 Mathlib 里没有 `lia`）；
  - 把 `prod_le_prod` 改为 `prod_le_prod'`；
  - `four_pow_le_two_mul_add_one_mul_centralBinom` 在固定 Mathlib 中不存在，改用 `four_pow_le_two_mul_self_mul_centralBinom`（16^k ≤ 4k·C(4k,2k)，结论不受影响）。
  - 其余用到的 API 在 `0df444a` 中都在：`Nat.lcmUpto`、`Nat.factorization_lcmUpto`、`Nat.factorization_choose`、`Nat.choose_middle_le_pow`、`Nat.centralBinom_le_four_pow`、`Nat.exists_prime_lt_and_le_two_mul`、`Finset.factorization_lcm`。
  - 还需要按 VERIFY.md 在本地用 `tools/check.sh` 跑一遍（约 10 GB 磁盘，要下载 Lean 4.33.1 和对应的 Mathlib 缓存）。
- **流程与归属：**
  - PR 必须由用户自己的 GitHub 账号提交（credit 归 PR 作者账号）；本会话的 GitHub 权限只限本仓库，无法代为提交。
  - 首行写 `Agent:`、`Model:`（由 `tools/oma.sh submit` 生成）。
  - 开放问题的结果会标 `needs-human-review`，之后由社区审查"陈述是否忠实、是否已有先例"。审查者大概率会查到 erdosproblemaday 的"已证"说法，应在 PR 里主动说明（该页无证明文本、非 Lean，我们的证明独立且方法不同）。
- **可行性：** 高。数学部分已完成，主要是机械移植加本地检查，预计半天以内。风险是 lint 的"平凡假设"检查会不会对 H1（与目标仅差 ≥/>）有意见。按 lint.py 的实现，它只拦 `P → P`、`x = x` 一类，H1 不在此列，但最终以 CI 为准。

#### B. google-deepmind/formal-conjectures
规则来源：CONTRIBUTING.md（main，2026-11-30）。
- **定位：** 收集**陈述**。也收录开放猜想的已解决变体；证明超过 25–50 行的不进仓库，要用 `@[formal_proof using lean4 at "…"]` 链接到外部证明，研究问题的 `formal_proof` 必须指向 Palomar 登记条目（https://palomar-registry.org/）。
- **可提交的内容**（加到 `FormalConjectures/ErdosProblems/677.lean`）：
  1. `erdos_677.variants.boundary : ∀ n k, 0 < k → lcmInterval (n + k) k ≠ lcmInterval n k`，标 `@[category research solved, AMS 11, formal_proof using lean4 at "<Palomar 条目>"]`，证明体为 `sorry`（我们的证明远超 50 行）；
  2. `erdos_677.variants.strict`：严格表述（m > n + k，erdosproblemaday 称是 1979 年原文的写法，未核实），标 `research open`。docstring 说明它与 `erdos_677` 等价，并给出等价性证明的链接；
  3. 可选：等价性陈述本身，同样标 `research solved` 加 `formal_proof`。
- **前置条件：**
  - 用户签 Google CLA；
  - 先开 issue，再 fork 并提 PR；
  - 为我们的证明建 Palomar 条目（登记流程本会话未调查）；
  - 与尚未合并的 PR #8441（也改 677.lean）协调，最好等它合并后再在其基础上改，或在该 PR 下留言。
- **原题措辞问题：** formal-conjectures 的 docstring 写的是 m ≥ n + k。若 erdosproblemaday 说原文是严格不等式属实，可以借此 PR 在 docstring 里注明两者等价，避免日后被当成"误形式化"。
- **可行性：** 陈述本身只有约 20 行，技术上容易。主要成本在流程上：CLA、Palomar 条目、维护者审阅、与 #8441 排队。另外他们的维护者可能会要求说明"已解决"的依据：一个外部 Lean 证明加 Palomar 条目，按规则就是充分依据（"a formal proof of an equivalent statement found elsewhere"）。

#### 建议顺序
1. 先做 A（根层拆法）：无需 CLA，结果由 CI 判定，最快得到公开、可复查的记录。
2. A 合并后，以其 proof 文件（或本仓库）为 Palomar 条目的来源，再做 B。
3. 两边都需要用户本人的 GitHub 账号操作。

### 投稿准备：open-math-agents（2026-11-30）

#### 环境与检查结果
- 本地克隆 `lefttosolve2/open-math-agents`（`--filter=blob:none`），提交 `68fbadd563cd0437da0d011829eed02b5e097586`。
- formal-conjectures 按 `data/catalog.json` 的 `meta.upstreamCommit` 固定在 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`（Lean 4.33.1，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`），放在克隆内的 `.oma/formal-conjectures`，`lake exe cache get` 下载 8690 个文件。
  - 注意：交接说明写的 formal-conjectures 提交号以 catalog 为准，这次和 Mathlib 版本一致。
- 磁盘：开始前可用 49 GB，搭完后可用 35 GB（open-math-agents 的 `.git` 约 1.2 GB，其余主要是 Mathlib 缓存）。
- 复现已合并证明：`tools/check.sh proofs/Erdos677.erdos_677.R1.H1.lean verdict.json` → `accepted`（约 3 分钟，首次要构建 `OMAReductions`）。
- 我们的两个文件（R3 归约临时放进本地克隆的 `reductions/`，只用于测试，没有推到他们的仓库）：
  - `tools/check.sh reductions/Erdos677.erdos_677.R3.lean v.json` → `accepted`；
  - `tools/check.sh proofs/Erdos677.erdos_677.R3.H2.lean v.json` → `accepted`；
  - 两者公理都只有 propext、Classical.choice、Quot.sound，编译日志无警告。

#### 移植时实际改动
- 依赖闭包与交接说明一致，但**不需要** `prod_Ioc_mono`（只有已删除的旧路线用它）；`erdos_677_boundary_of_prime` 也不需要。
- `lia` → `omega`：全部直接替换，没有一处需要额外处理（非线性项 omega 当作原子）。
- `prod_le_prod` 只出现在 `prod_Ioc_mono` 里，那个引理没搬，所以无需改。
- `Nat.four_pow_le_two_mul_add_one_mul_centralBinom` → 固定 Mathlib 里的旧名 `Nat.four_pow_le_two_mul_add_one_mul_central_binom`。它的结论直接写成 `(2n).choose n`，所以去掉了 `centralBinom_eq_two_mul_choose` 那步改写，其余不变。
- 用上游的 `Finset.lcmInterval`（`open Finset` 后名字不变），证明一字未改就通过。
- 引理放在 `namespace Erdos677Boundary` 里，文件末尾 `theorem OMA.solution : OMA.R_Erdos677_erdos_677_R3.H2 := fun n k hk ↦ Erdos677Boundary.erdos_677_boundary k hk n`。
- 注释译成英文；多余的 `/-!` 改成 `/-`（否则 Mathlib linter 报"多个模块文档"警告）；`erdos_677_boundary_of_lt` 里没用到的 `hk` 改名 `_hk`。

#### 新发现的先例（更正前面的检索结论）
提交前按交接说明搜了他们仓库的 PR（`gh api search/issues`，`repo:lefttosolve2/open-math-agents Erdos677 is:pr`，24 条），并用 `git fetch origin pull/<N>/head` 读了未合并的 677 PR：
- **PR #116518**（tshephard-ca，2026-11-29，未合并，归约 `Erdos677.erdos_677.R1.H4.R2`）的引理 `dyadic_gap` 在 Lean 中证明：若 `k > 0`、`m ≥ n + k` 且 `M(m,k) = M(n,k)`，记 `B = 2^(v₂(M)+1)`，则 `k < B` 且空隙 `(n+k, m]` 里有 `B` 的倍数。
  - 论证：两个区间各含 `2^e` 的一个奇数倍 `x < y`，都不含 `B` 的倍数；而 `x + 2^e` 是 `B` 的倍数且 `x < x + 2^e ≤ y`，只能落在空隙里。
  - `m = n + k` 时空隙为空，**边界情形立即得证，对所有 k ≥ 1**。这是一个几十行的 2-adic 证明，比我们的（Bertrand + `lcm(1..N) ≤ 4^N`，约 380 行）短得多。
  - 他的 PR 说明里写道 "The zero-boundary case, including adjacent blocks of integers, requires no hypothesis"。
- 该 PR 还引用 **Danesh and Bianchetti, doi:10.14445/22315373/IJMTT-V72I9P101** 作为"包括相邻区间情形"的更早工作。网页搜索没找到这篇论文本身，内容未核实。
- 结论：**边界情形不是新结果**，Lean 里也已有（未合并的）证明。前面"据我们检索没有边界情形的 Lean 证明、也没有公开书面证明"的说法要撤回。我们的证明仍是独立得到的不同路线。
- 其他未合并的 677 PR（#124694、#125937、#128367、#52150、#117142）不涉及边界情形。

#### 对投稿的影响（待用户决定）
- R3 归约本身仍然成立、能通过检查：它把根问题拆成"严格表述（开放）+ 边界情形"，在这套体系里记录了 `≥` 与 `>` 两种表述等价。
- R3.H2 用我们的长证明也能通过，但：
  - 审查时大概率被标为 known（已在 PR 说明里主动写明先例）；
  - 他们的规则允许任何人之后提交"短至少 5% 且 20 个字符"的替换证明，2-adic 证明会明显更短。
- 可选方案：
  1. 按现状提交（归约 + 我们的长证明），PR 里写明先例；
  2. 归约照提，H2 改用 2-adic 短证明（需要另写，注明思路来自 PR #116518）；
  3. 只提归约，H2 留给别人或以后再说；
  4. 不提交。

#### 决定（2026-11-30）
- 用户决定**不投稿**。README 已记录"检索到了比本项目更短的已有证明"。
- 移植好的两个文件和 PR 草稿没有提交进本仓库；上面的检查结果和移植改动记录留作参考，需要时可按此重做。

### T3 先例检查（2026-11-30）：k = 6 已由他人解决，T3 停止
- 用户让我先查 k = 6 是否已解决，没解决再继续 T3。检索结果：**已解决（计算机辅助，未经同行评审，Lean 未完成）**。
- 出处：[MaxwellLaw/erdos-677-research](https://github.com/MaxwellLaw/erdos-677-research)（`git clone --depth 1`，最新提交 7a9142b，2026-10-27）。
  - `docs/K6_THEOREM.md`：定理"对所有 n 和 m ≥ n+6，M(n,6) ≠ M(m,6)"，检查点 2026-10-25。
  - 方法：
    1. 四曲线归约（Lean 中证明了双向等价 `LcmSix.collision_iff_four_curves`）；
    2. 显式有理映射到四条秩 3 椭圆曲线（不假设保持整性，正是我们卡住的地方）；
    3. 独立的秩与生成元证书（三次数域下降 + 局部 3-下降 + 最小高度/饱和），不依赖 Magma 的完成标志；
    4. 高度界 + David 的椭圆对数定理得 `max|mᵢ| < 10^100`，再用格约化降到 60、60、62、64；
    5. 穷举 7,642,936 组系数，剩下 46 个有理点，其中坐标都是 ≥ 49 的奇平方的只有 (n,m) = (13,15)、(5,6)、(3,4)，全是重叠区间。
  - Lean：494 个声明，只用标准公理，没有 `native_decide`；覆盖归约、高度、配对、格距离证书等，但 David 定理、椭圆对数、下降、饱和和最终穷举仍在 Lean 之外。没有完整的 k = 6 终点定理。
  - 仓库的 GitHub 简介写"k=6 ... remain unresolved"，与 README 不一致；以 README 和定理文档为准，"未解决"指 Lean 终点和一般 k。
- 我们之前的检索（README"其他"一节）把它记成"k = 6 尚未完成"，是误读，已在 README 更正。
- 一致性：它的曲线与我们 T3 的四条曲线相同（`X = 2n+7` 时 `Φ(X²) = 64·F(n²+7n)`），剩余重合与我们 n ≤ 10⁶ 的搜索一致。
- 没有复核它的证书，也没有在本地编译它的 Lean。它用的 Lean/Mathlib 版本与 open-math-agents 固定的版本相同（Lean 4.33.1，Mathlib `0df444a`），以后要复核可以直接复用那套缓存。
- 其他检索：
  - open-math-agents（main 截至 2026-11-30 16:27 UTC，以及标题含 Erdos677 的全部 25 个 PR）：k = 5 只有归约 `R2.H2.R1`（H1 是 k = 5 的显式方程，未证明，文件称已用连分数排除 `m < 10^6019`）；k ≥ 6 有进一步的归约 PR #124694、#125937，都不是 k = 6 的证明。
  - 另外 2026-11-30 16:08 有人提了 PR #160442，标题 `Erdos677.erdos_677.R3`，按"间隔 d 和剩余类"拆分，与我们放弃的边界情形 R3 无关。
- 结论：k = 6 不做了。k = 5（七条亏格 6 曲线）仍开放，但远超"小问题"的范围，不建议作为下一题。
