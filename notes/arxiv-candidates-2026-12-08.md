# arXiv 选题候选（第二轮，2026-12-08）

接 `notes/arxiv-candidates.md`（第一轮，范围 2026-11-17 至 12-01，其中 #1 即 2611.22795 已完成）。
**本轮只调研，没有写 Lean。** 用户要求：尽量是两周内的新论文，且还没人形式化。

## 检索范围与方法
1. arXiv API（`export.arxiv.org/api/query`，请求间隔 4 秒）：
   - math.NT、math.CO：提交日期 2026-12-01 至 12-08，共 599 篇；
   - math.GR、math.RA、math.AC、math.MG、math.GM、math.HO、math.LO、cs.DM、cs.FL、cs.IT：2026-11-24 至 12-08，去重后 1000 篇。
2. 自动排除：摘要或注释提到 Lean / formaliz* / Mathlib / Isabelle / Coq 的；注释写明超过 16 页的；关键词明显超出 Mathlib 能力的。剩下的按标题人工筛，读摘要，约 20 篇下载 PDF 读证明结构。
3. "是否已有形式化"：对每个候选按 arXiv 编号和关键词查 `gh api search/issues`（PR 与 issue）和 `search/repositories`，间隔约 10 秒（中途触发过一次 GitHub 二级限速，已停下等待）。
   - 局限：只能查到 GitHub 已索引的标题、描述和默认分支；看不到私有仓库和未推送的工作。新论文常在几天内被机器人或团队（open-math-agents、atlas-lean、trureturing、shubhamphal 等）拿去做，**动手前应再查一次**。
4. 行数估计凭经验，误差可能达到 2 倍。

## 推荐候选

### A. arXiv:2611.40845 — 消去半群的幂半群同构（Li–Tringali–Wang，math.RA，9 页，11-30）
- **主结果**：
  - Thm 3.2：H、K 是消去半群，D、E 分别是 P(H)、P(K) 的"遗传、并封闭"子半群，则任一同构 D → E 把单点集映到单点集；
  - Cor 3.3：P(H) ≅ P(K)（或 P_fin(H) ≅ P_fin(K)）蕴含 H ≅ K。
  - 回答了 García-Sánchez–Tringali（PAMS 153 (2025)）提出的问题，是 Tamura 幂半群同构问题的一个类。
- **证明工具**：全是初等组合。
  - 方程 AX = B 在 D 中解的个数（Lemma 2.1）；
  - {a, a²}X = {a, a², a³, a⁴}b 恰有 2 个解。论文引用 Liu–Tringali 的 Fibonacci 计数，但这里只需 n = 4，可以直接枚举；
  - 每个元素都有限阶的消去半群是群；
  - 幂幺半群的单位（Prop 3.1）。
- **Mathlib 覆盖**：
  - 有：`Set` 的逐点乘法（`open Pointwise`，`Set.semigroup`）、`IsCancelMul`、`Set.encard`、`MulEquiv`；
  - 要自己写：遗传、并封闭子族的定义，"N_D(A, B)" 计数。
- **估计行数**：500–900 行，能**完整**形式化（无外部依赖）。
- **已有形式化**：编号与关键词都搜不到，open-math-agents 没有对应 PR。
- **评价**：短、干净、无外部依赖，回答一个已发表的问题，很适合"论文 → 完整形式化 → 联系作者"的路线。论文附 AI 声明：关键想法来自与 AI 的对话。**首选。**

### B. arXiv:2612.10552 — 交换对与 Harada 数（Harouni，math.GR，6 页，12-03）
- **主结果**：
  - Thm 1.1：|G| = N，共轭类数 k，则共轭类大小之积 C(G) ≥ (N/k)^{k/2}，等号当且仅当 G 交换。这是 Hida–Kiyota 提出的类大小不等式（他们只对 p-群提了猜想，并认为对所有有限群成立）；
  - 另有 D(G) ≤ (N/k)^{k/2}（D 为不可约特征标次数之积），由此推出幂零群的 Harada 猜想 II（D(G) | C(G)）。
- **证明工具**：
  - 类大小部分：数有序交换对，|Ω| = Nk，每个共轭类在每个坐标恰出现 N 次，再用 AM–GM，约 1 页；
  - 特征标部分：要用 Σχ(1)² = |G|、|Irr G| = k、χ(1) 整除 |G|、直积的特征标。
- **Mathlib 覆盖**：
  - 有：`commProb_def'`（commProb G = k/N）、`ConjClasses`、`MulAction.card_orbit_mul_card_stabilizer_eq_card_group`、`Real.geom_mean_le_arith_mean_weighted`；
  - 没有：Irr(G) 的有限集、次数平方和公式、|Irr G| = k（`RepresentationTheory/Character.lean` 只有正交性）。
- **估计行数**：只做类大小不等式（含等号情形）300–500 行，可完整证明；Harada II 部分要补特征标论，或者把次数平方和公式等作为假设做条件形式化。
- **已有形式化**：搜不到。
- **评价**：类大小不等式这一半最省力，结论是一个有名字的猜想（Hida–Kiyota）。适合当短平快项目。

### C. arXiv:2612.06367 — Tephnadze 单位根和引理的最优常数（Karlovych，math.GM，5 页，12-01）
- **主结果**：Λ_m(q) = (1/m) Σ_{j<m} |Σ_{k=1}^{q} e^{2πijk/m}| ≤ (2/ln 2)·ln(1 + min{q, m−q})，且常数 2/ln 2 最优（Tephnadze 原来的常数是 3.5）。
- **证明工具**：
  - 几何级数，|ω^d − 1|/|ω − 1| = |sin(πjd/m)|/sin(πj/m)；
  - Jordan 不等式 sin x ≥ 2x/π；
  - 单调函数的和用积分（或调和级数）放大；
  - 一个一元函数求导；
  - 最优性：q = m−1 时 Λ = 2 − 2/m，取上确界。
- **Mathlib 覆盖**：`Real.mul_le_sin`（Jordan）、`geom_sum_eq`、`Complex.norm_exp_ofReal_mul_I`、`AntitoneOn.sum_le_integral`、`harmonic_le_one_add_log` 等都有（名字已在本项目 Mathlib 里 grep 核对）。
- **估计行数**：400–700 行，能完整形式化。
- **已有形式化**：搜不到。
- **评价**：完全自包含，分量较轻（一个最优常数），但几乎没有风险。

### D. arXiv:2612.11267 — totient 与 σ 的同时跳跃（Blume–Mayle，math.NT，9 页，12-07）
- **主结果**：
  - Thm 1：8 ∤ h，n 与 n+h 都是无平方因子的合数，则 φ(n+h) = φ(n)+h 且 σ(n+h) = σ(n)+h，当且仅当 n = p(p+2a)、n+h = (p+a−b)(p+a+b)，其中四个数都是素数；并且 h = a² − b² ≥ 12。
  - Cor 2：h = 12 时，这就是 McCranie 猜想（OEIS A056777）的无平方因子情形。
  - Thm 3：n、n+h 都是三个不同素数之积时，用六个素数刻画，并且 32 | h、h ≥ 320。
- **证明工具**：初等，用 φ、σ 在无平方因子数上的乘积公式比较。
- **Mathlib 覆盖**：`Nat.totient`、`ArithmeticFunction.sigma`、`Squarefree`、`Nat.primeFactors` 都有。
- **估计行数**：600–1200 行。
- **已有形式化**：
  - 编号搜不到；
  - 但 **open-math-agents 主分支的 `reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R1.lean` 已经证了 h = 12 的无平方因子情形**（`A056777Squarefree.prime_quadruple_of_squarefree_pair`）。
  - 所以 Cor 2 不新；新的只有一般 h 的 Thm 1 和三素数的 Thm 3。
- **评价**：初等、篇幅适中，但亮点（McCranie 情形）已被别人做掉，新意打折。

### E. arXiv:2612.09658 — Daykin 最小度猜想 r = 4（Frankl–Wang，math.CO，6 页，12-06）
- **主结果（Thm 1.5）**：F ⊂ 2^[n] 是 4-wise union（任意 4 个成员的并都不是全集），则某个点至多属于 2^{n−5} 个成员；n ≥ 5 时紧。这是 Daykin 1978 年猜想的两个剩余情形之一。
- **依赖**：
  - Frankl 1991 的 Thm 2.1 和 Frankl 2019 的 Thm 1.3(ii)，论文引用而未证明；
  - Lemma 3.1 用 Walsh–Fourier，是自包含的。
- **估计行数**：以两个 Frankl 定理为假设做条件形式化 800–1500 行；连依赖一起做未评估。
- **已有形式化**：搜不到。
- **评价**：分量较重（老猜想），但只能做条件形式化，可信度要如实标注。

### F. 第一轮遗留
- **2611.37859 Hilton 猜想**（Böttcher–Noohi–Skokan–Talbot）：
  - 本轮复查编号和关键词，仍没有形式化；
  - 分量最重，适合中期项目，估计 1500–2500 行以上。
- **2611.37002 Letzter–Morrison**：仍没有形式化，但依赖 Peng 定理，只能做条件形式化。

## 次要候选（分量较轻或只能部分做）
- **2611.36043 Das，"没有两个正规子群同阶"的有限群**（math.GR，10 页）：
  - P ⇒ D、Sylow 子群全循环 ⇒ D、Lemma 2.1 都很初等；
  - 主定理（超可解群 D ⇔ Sylow 全循环）要用超可解群的标准结论和 Burnside 基定理，Mathlib 可能缺；
  - trureturing 已为论文中的 Problem 7.3（开放问题）预登记，主结果本身搜不到形式化。
- **2612.03458 Maki，减法博弈的自反性**（math.CO，6 页）：初等但意义小；可与同一作者的 2612.03786 合做。

## 已排除（附原因）
- **乘子猜想的反例**（2612.07668 Kölsch；2612.09665 Feng–Kang–Schmidt–Xiang），Hall–Ryser 1951：
  - 已有人做：facebookresearch/atlas-lean PR #25443（12-07，具体的 (765,192,48) 差集）；the-omega-institute/trureturing 有 PR #41455、#41509 和 issue #41431、#41441、#41487，在做 Kölsch 一般构造的各个引理。
  - 本地用 Python 验证过最小例子：G = F₃² × C₈₅，|D| = 192，λ = 48，2 不是乘子，乘子只有 s ≡ 1 (mod 5) 的那几个。
- **2612.05994 Belmans–Van den Bergh，5 次可除代数都是循环的**（Albert 问题）：
  - 分量极重；但要 Albert 循环判据、可分极大子域、分裂表示等中心单代数理论，Mathlib 只有 `Algebra.IsCentral`、Brauer 群定义等基础；
  - TauCeti 正在铺这方面的基础（PR #48765 循环交叉积），不宜硬碰。
- **2612.05453 Markel S₃ 猜想**：用到有理群合成因子（依赖有限单群分类）和 GAP、计算程序。
- **2612.03674 Thompson 关于幂零 injector 的问题**：要用重型可解群理论。
- **2611.38062 q-super Catalan 单峰性**：要 Fourier 估计，外加 N < 1000 的计算机检查。
- **2612.11603 中心二项式系数的 gcd**（14 页）：依赖 Granville 定理和 Baker–Harman–Pintz，"充分大"部分不可做；只有 Thm 2.1 一类片段可做。
- **2612.10191 Hardin 的 OEIS 猜想**（22 页）：用 Ehrhart 理论证明递推，基础设施不足。
- **2611.36325 F_q[X] 的覆盖系统**：23 页，太长。
- 第一轮排除的不再重复。另外，第一轮的 #7（2611.38934）现在已有 3 个仓库在做。

## 第一轮其余条目的现状
- #3 2611.26556、#4 2611.37864：open-math-agents 各有陈述 PR（第一轮已记）。
- #6 2611.36354：未复查。

## 待用户决定
- 选哪一篇。建议先做 **A（2611.40845）**：能完整形式化，没有外部依赖，篇幅可控。也可以先做 B 的类大小不等式当热身（几百行）。
- 动手前再查一次是否有人抢先。
