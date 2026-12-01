# 分圆多项式的最大间隙（arXiv:2611.22795）工作笔记

2026-12-01。选题理由见 `notes/arxiv-candidates.md`（候选 #1）。

## 结果
- `LeanSmallProblems/CyclotomicGap.lean`，约 950 行，`lake build` 通过。
- 无 `sorry`、无 `native_decide`、无自定义 `axiom`。
- 主要定理的 `#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`：`gap_le_totient`、`theorem_1_1_i`、`theorem_1_1_ii`、`isGap_totient_iff`、`coeff_endpoints`、`ncard_maxGaps`、`ambrosino_hong_lee`、`zhang`。
- 覆盖论文的 Prop 2.1、Lemma 2.2、Theorem 1.1 全部内容（(i)、(ii)、位置、端点系数、个数），以及由它推出的 Ambrosino–Hong–Lee 猜想与 Zhang 猜想。
- **未做**：
  - Cor 1.2（`m` 有平方因子，用根基约化 `Φ_n(x) = Φ_R(x^v)`）；
  - §4（偶数 `m`，用 `Φ_{2n}(x) = ±Φ_n(−x)`）；
  - §5（周期系数块里的零段）。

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

## 可能的后续
- Cor 1.2（`m` 奇但有平方因子）：Mathlib 有 `cyclotomic_expand_eq_cyclotomic`（`p ∣ n` 时 `Φ_n(x^p) = Φ_{np}(x)`），反复使用可得 `Φ_{mp}(x) = Φ_{sp}(x^{m/s})`，间隙整体放大 `m/s` 倍。估计 200–300 行。
- §4（偶数 `m`）：需要 `Φ_{2n}(x) = Φ_n(−x)`（`n` 奇，`n > 1`），Mathlib 里可能要自己证。估计 300–500 行。
- 论文是两周内的预印本，Lean 证明可以算作对 Theorem 1.1 的独立核实。是否联系作者或对外发布，由用户决定。
