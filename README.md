# lean-small-problems
AI-assisted Lean 4 formalization attempts on small open problems, using Mathlib

## 题目记录

| 题目 | 文件 | 来源 | 形式化陈述出处 | 验证状态 | 使用模型 | 人工核对 |
| --- | --- | --- | --- | --- | --- | --- |
| Erdős #677：`lcm(m+1..m+k) ≠ lcm(n+1..n+k)`（`m ≥ n+k`） | [`LeanSmallProblems/Erdos677.lean`](LeanSmallProblems/Erdos677.lean) | [erdosproblems.com/677](https://www.erdosproblems.com/677)（Erdős 1979） | 取自 [formal-conjectures `ErdosProblems/677.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean)（`lcmInterval` 定义与 `erdos_677` 陈述逐字照搬） | 主猜想：仅陈述（含 `sorry`，开放问题）；部分结果：已证明（见下文） | Claude Opus 5.5 | 未核对 |

## Erdős #677 详细说明

记 `M(n,k) = lcm(n+1, …, n+k)`。问题：对所有 `m ≥ n + k`，是否 `M(m,k) ≠ M(n,k)`？整体仍是**开放问题**。

### 已在 Lean 中证明（`lake build` 通过；`#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`）

| 定理 | 内容 |
| --- | --- |
| `alternating_sum_choose_div` | 部分分式恒等式 `∑_{i=0}^{k} (-1)^i C(k,i)/(x+i) = k!/(x(x+1)⋯(x+k))` |
| `prod_dvd_factorial_mul_lcmInterval'` | `(n+1)⋯(n+k) ∣ (k-1)!·M(n,k)`（等价于 `k·C(n+k,k) ∣ M(n,k)`） |
| `prod_le_of_lcmInterval_eq` | 若 `M(m,k) = M(n,k)`，则 `(m+1)⋯(m+k) ≤ (k-1)!·M(n,k)` |
| `lcmInterval_ne_of_lt` | 若 `(k-1)!·M(n,k) < (n+k+1)⋯(n+2k)`，则对该 `(n,k)` 和所有 `m ≥ n+k` 猜想成立 |
| `erdos_677_k_one`, `erdos_677_k_two` | `k = 1, 2` 时猜想成立 |
| `erdos_677_k_three_iff` | `k = 3` 的猜想 ⟺ 不存在 `m ≥ n+3`、`m` 奇、`n` 偶，使 `(m+1)(m+2)(m+3) = 2(n+1)(n+2)(n+3)` |
| `erdos_677_k_three_of_chan` | **条件结果**：假设 `ChanTheorem1`，则 `k = 3` 时猜想成立 |
| `erdos_677_k_le_30_n_le_100` | 对所有 `1 ≤ k ≤ 30`、`0 ≤ n ≤ 100` 及**所有** `m ≥ n+k`（`m` 无上界），猜想成立 |

有限验证的做法：由 `prod_le_of_lcmInterval_eq`，对固定的 `(k,n)`，只有有限多个 `m` 需要检查。可计算的检查函数 `checkFrom`/`checkRange` 的正确性在 Lean 中证明（`checkFrom_sound`, `erdos_677_of_checkRange`），计算本身用 `decide +kernel` 在 Lean 内核中完成，**没有用 `native_decide`**，不引入额外公理。

### 依赖外部结果或外部计算的部分（未在 Lean 中证明）

1. **`k = 3` 的完整结论依赖 Chan 的定理，这一步没有形式化。** T. H. Chan, *The Diophantine equation b(b+1)(b+2) = t a(a+1)(a+2) and gap principle*, [arXiv:2408.01306](https://arxiv.org/abs/2408.01306)（Period. Math. Hungar. 2025）。其 Theorem 1：`b(b+1)(b+2) = 2a(a+1)(a+2)` 的正整数解只有 `(a,b) = (3,4)`。该证明用到 Baker 型有效逼近结果。Lean 里把它写成命题 `ChanTheorem1`，作为定理的**显式假设**，没有当公理用。另见 [laaielichter/erdos-677](https://github.com/laaielichter/erdos-677)：它把问题化归为 Thue 方程 `p³ − 2q³ ∈ {−1,−2,−3,−6}`，再用 PARI 的 `thue` 求解（外部计算，非形式化）。
2. **`k = 4`**：[erdosproblemaday.com](https://erdosproblemaday.com/day/677-lcm-bridge) 声称已用 Pell 方程 `V² − 3U² = −2` 加同余覆盖解决了这一情形，并提到 Ponnudurai (1975, *J. London Math. Soc.*) 作交叉验证。但该站是 AI 辅助的项目，不是同行评审文献，本项目也**没有核实或形式化**这一结论。
3. **数值探索（仅作证据，不是证明）**：脚本在 [`scripts/erdos677/`](scripts/erdos677/)。
   - `bounded_search.py 40 1000`：利用上面的上界，对 `k ≤ 40`、`n ≤ 1000` 枚举所有可能的 `m`，没有发现反例。
   - `k3_search.c`：`X³ − X = 2(Y³ − Y)` 在 `2 ≤ Y ≤ 10⁸` 内只有 `(X,Y) = (5,4)`，对应 `M(2,3) = M(3,3) = 60`（`m < n+3`，不构成反例）。
