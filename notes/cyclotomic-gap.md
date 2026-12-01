# 分圆多项式的最大间隙（arXiv:2611.22795）工作笔记

2026-12-01。选题理由见 `notes/arxiv-candidates.md`（候选 #1）。

## 结果
- `LeanSmallProblems/CyclotomicGap.lean`，约 2400 行，`lake build` 通过。
- 无 `sorry`、无 `native_decide`、无自定义 `axiom`。
- 主要定理的 `#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`：`gap_le_totient`、`theorem_1_1_i`、`theorem_1_1_ii`、`isGap_totient_iff`、`coeff_endpoints`、`ncard_maxGaps`、`ambrosino_hong_lee`、`zhang`。
- 覆盖论文的 Prop 2.1、Lemma 2.2、Theorem 1.1 全部内容（(i)、(ii)、位置、端点系数、个数），以及由它推出的 Ambrosino–Hong–Lee 猜想与 Zhang 猜想。
- 第二轮补上了 Cor 1.2（`m` 为奇数但有平方因子，`s = rad(m)`）：`cor_1_2`、`cor_1_2_iff`、`cor_1_2_coeff`、`cor_1_2_ncard`，公理同样只有三条标准公理。
  - 做法：`h = m/s` 的素因子都整除 `s`，反复用 Mathlib 的 `cyclotomic_expand_eq_cyclotomic` 得 `Φ_{mp}(x) = Φ_{sp}(x^h)`；
  - 间隙在 `x ↦ x^h` 下一一对应、长度乘 `h`（`isGap_expand_iff`）；比较次数得 `φ(m) = h·φ(s)`，不用 totient 的乘法公式。
- 第三轮补上了 §4 的 Theorem 4.1（`m` 为偶数）：`theorem_4_1`、`theorem_4_1_iff`、`theorem_4_1_coeff`、`theorem_4_1_ncard`、`theorem_4_1_r_one`，新增 351 行（事前估计 350–450 行）。
  - 新引理：`Φ_{2k}(x) = Φ_k(−x)`（`k > 1` 奇；`−ζ` 是本原 `2k` 次根，`Φ_k(−x)` 首一且次数为 `φ(2k)`，用极小多项式整除再比次数）；`[x^n] f(−x) = (−1)^n [x^n] f`；`g(F(x^h)) = h·g(F)`。
  - 论文中的 `r`（不同奇素因子之积）定义为 `oddRad m = ∏_{q ∈ primeFactors m \ {2}} q`，`h = m/(2r)`。
- 第四轮补上了 §5（周期块中的零段）：`coeff_eq_blk`（式 (5.1)）、`prop_5_1`、`prop_5_2`，新增 834 行（事前估计 700–1000 行）。
  - 记号：`cyc m f t` 是 `f %ₘ (x^m − 1)` 在 `t mod m` 处的系数（论文的 `G[t]`）；`blockU m = (1 − x^m) /ₘ Φ_m`；`blk m p i t` 是 `G_i = U(x)P_i(x^p)` 的 `G_i[t]`。零段用"从 `t` 起连续 `ℓ` 个循环位置为零"表示，论文的"止于 `e`"即起点 `e − ℓ + 1`。
  - 基础设施：`cyc` 可加、`ℤ`-线性，乘 `x^s` 是循环移位（`cyc_X_pow_mul`，对单项式归纳）。
  - 窗口引理 `window_dvd`：把零段旋转到最高位，代表元被 `U` 整除且次数 `< m − ℓ`，于是要么为零、要么是 `U` 的常数倍，得到 `Φ_m ∣ x^s A − c`（论文 (5.2) 与 Prop 5.1 证明中的论证）。
  - Prop 5.2 用到：`Φ_m(x) = Φ_r(−x^h)`、`P_i` 与 `expand`/`comp(−X)` 交换、`−η` 是本原 `r` 次根（`η` 为本原 `2r` 次根）、`Φ_m ∣ x^{m/2} + 1`（于是 `x^L U ≡ −U`）、整数 `c = ζ^s` 推出 `m ∣ 2s`。
- 第五轮补上了论文的两个编号例子（新增约 270 行）：`example_3_1`、`example_4_2_m30`、`example_4_2_m60`、`example_4_2_m30_p13`，以及 Theorem 1.1 之后未编号的例子 `example_after_theorem_1_1`。
  - 前几项是把已证定理代入具体数字（`φ(105) = 48` 等用 `decide`，`Squarefree 105`、`oddRad 30 = 15` 等用乘积分解）。
  - Example 4.2 第三句（`m = 30`、`p = 13`：最大间隙 6、共 4 个）推不出来，要显式算 `Φ_195`：先由 `Φ_3` 得 `Φ_15`，再由 `Φ_15(x^13) = Φ_195Φ_15` 用 `ring` 验证显式多项式并约去 `Φ_15`；`Φ_195` 有一个系数为 `-2`（`x^44`、`x^52`）。间隙由 `decide +kernel` 在显式系数上检查（只依赖三条标准公理，不用 `native_decide`）。
- **未单独形式化**：§4 末尾的评注（偶且无平方因子的 `m`，`p < r` 时实际最大值），§5 末尾 `m = 2` 的一句话。论文编号的结果（Prop 2.1、Lemma 2.2、Thm 1.1、Cor 1.2、Thm 4.1、Prop 5.1、Prop 5.2、式 (5.1)、Example 3.1、Example 4.2）已全部形式化。

## 和论文证明的差别
1. **Lemma 2.2 的写法**：论文证 `|P_i(η)|² ∉ ℚ`。这里改为证 `P_i(η)·P_i(η⁻¹) ≠ C`（`C ∈ ℤ`），这样不用碰复共轭。
   - 两者等价，因为 `P_i` 的系数是实数，且 `η̄ = η⁻¹`。
   - 应用时，对 `ζ` 和 `ζ⁻¹`（两者都是本原根）分别用截断恒等式，得 `P_i(η)P_i(η⁻¹) = c²`。
2. **回文性**：Mathlib（v4.37.0-rc1）里没有 `Φ_n` 的 reverse/palindrome 引理，这里自证（`reflect_cyclotomic`）。
   - `reflect φ(n) Φ_n` 也以 `ζ` 为根（因为 `ζ⁻¹` 是本原根），所以被极小多项式 `Φ_n` 整除；
   - 再比较次数和首项系数，得到两者相等。
3. **`u_1 = −μ(m) ≠ 0`**：论文用 Möbius 乘积公式。这里改为对素因子归纳：
   - 比较 `Φ_n(x^q) = Φ_{nq}(x)Φ_n(x)` 的一次项系数，得 `u_1(Φ_{nq}) = −u_1(Φ_n)`（`n ≥ 2`），且 `u_1(Φ_q) = 1`；
   - 只证到 `±1`，没有证等于 `−μ(m)`。
4. **`1/Φ_m = Σ x^{hm} U(x)`**：没有用形式幂级数，而是证 `Φ_{mp} ≡ U·Σ_{h<p} x^{hm} (mod x^p)`。
   - 方法：`Φ_m` 乘以两者之差能被 `x^p` 整除，而 `x ∤ Φ_m`。
5. **"奇数阶的有理单位根只能是 1"**：落实为"若整数 `c = ζ^t`（`ζ` 是本原 `m` 次根，`m` 奇），则 `c = 1` 且 `m ∣ t`"（`eq_one_of_intCast_eq_pow`）。

## 陈述核对
- `IsGap f a b`：`a < b`，`f.coeff a ≠ 0`，`f.coeff b ≠ 0`，且 `a < k < b` 时 `f.coeff k = 0`。这就是论文的"支撑中相邻两元素"。
- `maxGap f = sSup {b − a | IsGap f a b}`（没有间隙时为 0）。`numMaxGaps f` 是长度等于 `maxGap f` 的间隙个数（`Set.ncard`）。
- `ambrosino_hong_lee` 的假设比原猜想弱：不要求 `p` 是最大素因子，也不要求 `p` 是奇数；包括 `m = 1`（`n` 为素数）的情形。
- 外部数值核对（`scripts/cyclotomic_gap/check_gaps.py`，Python 直接算 `Φ_{mp}` 的系数）：
  - 范围：`m < 80` 奇且无平方因子、`p < 260` 素数且 `p ∤ m`，共 1717 组；
  - 检查项：最大间隙、长度为 `φ(m)` 的间隙集合、个数 `2⌊p/m⌋`、端点系数，全部吻合；
  - `Φ₂₅₅` 的两个最大间隙为 `(7,15)`、`(113,121)`，与论文的例子一致。
  - Cor 1.2：`m < 130` 奇且有平方因子、`p < 200`，共 535 组，阈值换成 `rad(m)`，同样全部吻合。
  - Thm 4.1：`m < 130` 偶、`p < 200`，共 2810 组，全部吻合；论文 Example 4.2（`m = 30, 60`，`p = 17`）的位置与符号一致。
  - §5：`m < 70`（奇数时要求无平方因子）、`p < 60`，共 936 组：直接算出各块 `G_i` 的循环系数，核对式 (5.1)、无长为 `d` 的零段、长为 `d − 1` 的零段的起点集合，全部吻合。
  - 脚本用 Möbius 乘积 `∏(x^d − 1)^{μ(n/d)}` 计算 `Φ_n`（不依赖 `Φ_{mp}(x) = Φ_{sp}(x^h)`，与 Lean 证明的路线独立）。

## 可能的后续
- 论文是两周内的预印本，Lean 证明可以算作对 Theorem 1.1 的独立核实。是否联系作者或对外发布，由用户决定。

## 撞车检查（2026-12-01，完成后）
- GitHub `search/issues`：
  - open-math-agents：搜 "2611.22795"、"Ambrosino" 都是 0 个 PR；搜 "cyclotomic gap" 的 9 个结果都是无关题目（Erdős 1052、Beal 等的全文匹配）。
  - formal-conjectures：没有关于分圆多项式间隙的 PR 或 issue。
  - Mathlib：搜 "cyclotomic palindromic" 为 0；"cyclotomic gap"、"cyclotomic reverse" 只看了前几条结果，都无关。
  - 全站搜 "Ambrosino Hong Lee" 为 0。
- GitHub `search/repositories`：搜 "2611.22795"、"maximum gap cyclotomic" 为 0。"cyclotomic gap(s) lean" 只命中 `Caliko06/karttunen-conjecture-a401378`，内容是 Karttunen 猜想（σ(N) 的素因子），与本题无关。
- 网络搜索（两次）：没有找到这些结果的 Lean（或其他证明助手）形式化。
- 数学上的先例（不是形式化）：
  - Al-Kateeb–Ambrosino–Hong–Lee（arXiv:1911.11667，JNT 229 (2021)）证明了 `p > m` 时 `g = φ(m)`；
  - Involve 19(1)（2026-01）有一篇证明 `Φ_{3pq}` 情形的 Zhang 个数猜想，可能就是论文引用的 Benoist–Perucca [8]（全文付费，未核实）；
  - Zheng（本论文）完成了 `p < m` 的严格不等式和一般个数公式。
- Lean Zulip（2026-12-01 补查）：三次网络搜索（限定 leanprover-community.github.io）只找到 2020–2021 年关于分圆多项式定义、分圆域的讨论和 Mathlib 的 `Cyclotomic105` 反例页；直接下载归档中 maths、Is there code for X?、new members、mathlib4、general 五个频道的话题列表，按 cyclotomic/palindrom/reciprocal 筛选，命中的都是分圆域、分圆特征、定义方式、不可约因子等，没有关于系数间隙、回文性或 `Φ_{2n}(x) = Φ_n(−x)` 的话题。只查了话题标题，没查消息正文。
- 局限：GitHub 代码搜索够不到本会话以外的仓库，没搜代码内容。
