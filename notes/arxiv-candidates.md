# arXiv 选题候选（2026-12-01）

范围：math.NT 与 math.CO（含交叉列出），提交日期 2026-11-17 至 2026-12-01。
筛选条件：没有附带 Lean 代码；Mathlib 里有关键引理。**本轮只调研，没有动手写 Lean。**

## 检索方法
1. arXiv API（`export.arxiv.org/api/query`，`cat:math.NT` / `cat:math.CO` 加 `submittedDate` 区间，请求间隔 4 秒）共取回 947 篇。
2. 自动排除：
   - 摘要或注释提到 Lean、formaliz*、Mathlib、Isabelle、Coq 的，共 35 篇；
   - 注释写明超过 14 页的；
   - 关键词明显超出 Mathlib 能力的（模形式、L-函数、p-adic、上同调、概率、渐近、指数和等）。
   剩 338 篇，再按标题人工挑出约 35 篇看摘要，其中 14 篇下载 PDF 读了证明结构。
3. "GitHub 上是否已有形式化"的检查方式：
   - **open-math-agents**（lefttosolve2/open-math-agents）会系统性地为新 arXiv 论文开 `arxiv-<编号>` 题目。用 `gh api search/issues` 扫了标题含 `arxiv-2611` 的全部 PR：572 个 PR，覆盖 409 个 arXiv 编号。
   - 再对每个候选按编号和关键词搜 `search/repositories` 与 `search/issues`。
   - 局限：GitHub 代码搜索够不到本会话以外的仓库，没搜代码内容；lefttosolve.com 的题目页对这些编号都返回 404，可能只有合并后才有页面。
4. Mathlib 覆盖情况：在本项目的 Mathlib（v4.37.0-rc1，2026-11-19）里 grep 核对；只核对了下面点名的引理。
5. 估计行数：凭经验粗估，误差可能达到 2 倍。

## 候选（按推荐顺序）

### 1. arXiv:2611.22795 — 分圆多项式的最大间隙（math.NT，6 页，单作者）

> **已完成（2026-12-01）**：Theorem 1.1 及两个猜想已在 Lean 中证明，见 `LeanSmallProblems/CyclotomicGap.lean` 与 `notes/cyclotomic-gap.md`。实际约 950 行。
- **主定理（Thm 1.1）**：设 m > 1 为奇的无平方因子数，p ∤ m 为素数，d = φ(m)。
  - 若 p < m，则 Φ_{mp} 系数支撑的最大间隙 < d；
  - 若 p > m，则最大间隙恰为 d，恰好出现 2⌊p/m⌋ 次，并给出位置和端点系数。
  - 这证明了 Ambrosino–Hong–Lee 猜想和 Zhang 猜想（计数部分）。
  - 另有推论：非无平方因子的 m（Cor 1.2）、偶数 m（§4）。
- **证明工具**：
  - 恒等式 Φ_m(x)Φ_{mp}(x) = Φ_m(x^p)，在间隙右端点处截断（Prop 2.1，同时给出 g ≤ d）；
  - Φ_m 在 ℚ 上不可约（极小多项式次数为 d）；
  - Φ_m 的回文性；
  - Möbius 乘积公式给出 u₁ = −μ(m)；
  - 形式幂级数 1/Φ_m = Σ x^{hm}U(x)。
- **Mathlib 覆盖**：
  - 有：`Polynomial.cyclotomic_expand_eq_cyclotomic_mul`（正好是 Φ_m(x^p) = Φ_m Φ_{mp}）、`cyclotomic_eq_minpoly_rat`、`cyclotomic.irreducible_rat`、`cyclotomic_eq_prod_X_pow_sub_one_pow_moebius`、`PowerSeries`。
  - 没找到：分圆多项式的回文性（reverse/palindrome），需要自己证，应该不难。
  - "间隙"的定义要自己写。
- **估计行数**：Prop 2.1（g ≤ d）约 200 行；Thm 1.1 全部约 700–1200 行；偶数情形另计。
- **已有形式化**：open-math-agents 没有这个编号的 PR；GitHub 按编号和关键词搜不到。
- **评价**：初等、篇幅短、和 Mathlib 现有分圆理论衔接好。可以先做 Prop 2.1，再做完整 Thm 1.1。**首选。**

### 2. arXiv:2611.37859 — Hilton 猜想：两两不可比且无补的集族（math.CO，Böttcher–Noohi–Skokan–Talbot）
- **主定理**：
  - A₁,…,A_k ⊆ 2^[n] 各自无补（A 在族中则 A 的补不在）、族间两两不可比，则 Σ|A_i| ≤ 2^{n−1}（Hilton 1976 年的猜想）；
  - 若 k ≥ 3 且至少三个族非空，上界改进为 2^{n−1} − 1，当 3 ≤ k ≤ n 时紧（Thm 1.2、Prop 1.3）；
  - 非退化情形为 2^{n−1} − 2（Thm 1.4）。
- **证明工具**：
  - Harris–Kleitman 不等式；
  - 可比图的连通分支；
  - 凸包展开 con(G) = U_G ∩ D_G；
  - 对一个坐标 x 做压缩和归纳（Lemma 3.1 起）。
- **Mathlib 覆盖**：
  - 有：Harris–Kleitman（`Mathlib/Combinatorics/SetFamily/HarrisKleitman.lean`：`IsLowerSet.le_card_inter_finset`、`IsUpperSet.card_inter_le_finset` 等）、上下集、`SimpleGraph.ConnectedComponent`、`Finset.powerset`。
- **估计行数**：Conjecture 1.1 约 1500–2500 行；全文更多。论文 913 行文本，分情形的论证较多。
- **已有形式化**：open-math-agents 没有；GitHub 搜不到。
- **评价**：解决的是一个 50 年的老猜想，分量最重；工具 Mathlib 都有，但组合论证长。适合当中期项目。

### 3. arXiv:2611.26556 — 稀疏图中有界度的边割（math.CO，5 页）
- **主定理**：
  - Thm 1：m ≤ 2n − 2 的简单图都有 2-割；
  - Thm 2：对 d ≥ 3，无 d-割图的边数满足 2(d+2)m > (d+1)(d+3)n，并有渐近上界构造。
- **证明工具**：
  - Thm 1 依赖 Fleischner 的偶因子定理（无桥、最小度 ≥ 3 的连通图有偶因子），**Mathlib 没有**；
  - Thm 2 的下界是纯计数：度数和公式，加上对独立集 I 的权重转移，约 1 页；
  - Thm 2 的上界需要 Füredi 等人的大围长双正则图存在性，Mathlib 没有。
- **Mathlib 覆盖**：`SimpleGraph.sum_degrees_eq_twice_card_edges`、`degree`、`Finset` 计数都有。
- **估计行数**：只做 Thm 2 下界约 300–500 行；Thm 1 若把 Fleischner 定理作为假设，另加约 400 行。
- **已有形式化**：open-math-agents 有**陈述** PR #99593（open，codex，只有陈述，没有证明）。GitHub 上没有其他结果。
- **评价**：下界部分短而干净，适合热身；但 open-math-agents 上已有人立题，可能有竞争。

### 4. arXiv:2611.37864 — 团隔离数序列的实现问题（math.CO，5 页，Borg–Farrugia）
- **主定理（Thm 1）**：整数元组 (a₁,…,a_k) 能实现为 (ι(G,1),…,ι(G,k)) 当且仅当 a₁ ≥ … ≥ a_k ≥ 0；并且除 a₂ = 0、a₁ ≥ 2 的情形外，都能用连通图实现。
  - 这里 ι(G,k) 是最小的集合 D 的大小，使 G − N[D] 不含 k-团。
- **证明工具**：
  - 显式构造：互不相交的团 B_j，加一棵星 T，再加边集 X、Y；
  - 单调性 ι(G,k) ≥ ι(G,k+1) 是直接的。
  - 难点是精确算出构造图的 ι。
- **Mathlib 覆盖**：
  - 有：`SimpleGraph.CliqueFree`、`IsNClique`、`neighborFinset`、`induce`；
  - 没有：控制数和隔离数的定义，需要自己写。
- **估计行数**：400–800 行。最小值的下界论证要逐个处理构造中的团。
- **已有形式化**：open-math-agents 有**陈述** PR #148967（open，只有陈述）。
- **评价**：初等，但同样已有人立题。

### 5. arXiv:2611.37002 — Letzter–Morrison 猜想：C_p² 上的约化重集（math.CO/NT，Yang–Lei）
- **主定理**：对每个素数 p，h_p(2) = 2p − 2，即 C_p² 上约化序列的最大长度为 2p − 2。
- **证明工具**：
  - 下界：显式构造 e₁^{p−1}e₂^{p−1}，初等；
  - 上界：依赖 **Peng 的覆盖定理**（c₀(C_p²) = 2p − 1，论文 Theorem 2.3，引用而未证明）。在它之上的论证约 2 页，初等。
- **Mathlib 覆盖**：
  - 有：`Multiset`、子和、`ZMod p × ZMod p`、Cauchy–Davenport（`Mathlib/Combinatorics/Additive/CauchyDavenport.lean`）；
  - 没有：Peng 定理。
- **估计行数**：把 Peng 定理作为假设，约 500–800 行；连 Peng 定理一起证，未评估，可能要几千行。
- **已有形式化**：open-math-agents 没有；GitHub 搜不到。
- **评价**：只能给出"以 Peng 定理为前提"的条件形式化，可信度要如实标注。

### 6. arXiv:2611.36354 — Banerjee–Bringmann 关于受限 overpartition 的猜想（math.NT，6 页，El Bachraoui）
- **主定理**：op₁^{[1]}(4n) ≡ ped(n) (mod 2)，由此得到 Legendre 符号判据（Cor 1.3）。
- **证明工具**：
  - 模 2 的形式幂级数操作；
  - 有限 q-二项式定理；
  - Gauss 三角数恒等式（ped(n) 的奇偶性）。
- **Mathlib 覆盖**：
  - 有：`PowerSeries`、`Nat.Partition` 及其生成函数（`Combinatorics/Enumerative/Partition/GenFun.lean`）、Pentagonal。
  - 没找到：q-二项式定理、Jacobi 三重积 / Gauss 三角数恒等式的形式版本，需要自己补。
- **估计行数**：1000–2000 行，主要花在 q-级数基础上。
- **已有形式化**：open-math-agents 没有。GitHub 仓库 `ramanujamath/banerjee-bringmann-conjectures`（2026-11-25）是另一篇对同一猜想的证明（mock theta 方法），据描述只有 LaTeX 和"验证代码"，**未核实是否含 Lean**。
- **评价**：数学短，但要补的基础设施多。

### 7. arXiv:2611.38934 — 按奇偶分离部分的划分之间的不等式（math.CO/NT）
- **主定理**：Andrews 的 8 类"按奇偶分离部分"的划分计数函数之间的一批不等式（Thm 1.4–1.9、1.12、1.13），例如 q_od^eu(n) ≤ q_eu^od(n)；全部是构造单射的组合证明。
- **Mathlib 覆盖**：`Nat.Partition` 有，但这 8 类划分的定义要自己写。
- **估计行数**：每条不等式 300–800 行；论文共 1267 行文本。
- **已有形式化**：open-math-agents 没有；GitHub 搜不到。
- **评价**：可以挑其中一条做；单射的构造在 Lean 里比较啰嗦。

## 已排除（附原因）
- 2611.32965 Boomerang 恒等式：open-math-agents 已有**证明** PR #91021（codex），#90978 已关闭。
- 2611.28776 Blackburn 猜想（非重叠码）：GitHub 已有 `yooeonwoo/blackburn-non-overlapping-lean` 等仓库；open-math-agents 有 PR #101760。
- 2611.32872 Seymour 第二邻域猜想的短证明：参考文献 [Ope26] 写明 OpenAI 的证明已在 Lean 中形式化。
- 2611.35378、2611.27275、2611.24275、2611.34736、2611.32068、2611.24315：open-math-agents 已有对应 PR。
- 2611.27126 Brandt 猜想：依赖 Andrásfai–Erdős–Sós 定理和 Goddard–Lyle 结构定理，Mathlib 都没有。
- 2611.37383 Bilu–Linial 反例：要用无限图、算子范数和紧性论证，19 页。
- 2611.37707 列表全染色反例：依赖 Alon–Tarsi 和 Häggkvist–Janssen，Mathlib 没有。
- 2611.22720 有符号奇重数划分的正性：要 theta–MacMahon 分解，q-级数基础设施不足。
- 2611.39776 k-广义 Lucas 数倒数和：解析估计繁琐，12 页。
- 其余大多是渐近 / 概率方法（2611.38923、2611.25050、2611.36338 等）或依赖重型外部定理。

## 待用户决定
- 选哪一篇动手。建议先做 2611.22795 的 Prop 2.1（g(Φ_{mp}) ≤ φ(m)）作为第一步，再推进到 Thm 1.1。
- 对 open-math-agents 上已有陈述 PR 的题（#3、#4）是否回避。
