# 交接：把 Erdős 677 边界情形投到 open-math-agents

> **已作废（2026-12-01）**：677 决定不投稿。当前交接见 `notes/handoff.md`。

（2026-11-30 写给下一个会话。背景见 `notes/erdos677.md`，尤其是最后的"投稿评估"一节。）

## 目标

为 [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) 准备两个文件，在本地用他们的检查器通过，然后交给用户本人提交 PR。**不要**由会话代开 PR。

1. `reductions/Erdos677.erdos_677.R3.lean`：把根目标 `Erdos677.erdos_677`（`m ≥ n + k`）拆成两个假设。
   - `H1`：`∀ m n k : ℕ, 0 < k → m > n + k → Finset.lcmInterval m k ≠ Finset.lcmInterval n k`（Erdős 原始的严格表述）；
   - `H2`：`∀ n k : ℕ, 0 < k → Finset.lcmInterval (n + k) k ≠ Finset.lcmInterval n k`（边界情形）；
   - `theorem main : H1 → H2 → type_of% @Erdos677.erdos_677`，几行即可。
   - 先确认 main 上还没有 R3；若已被占用，顺延编号。
2. `proofs/Erdos677.erdos_677.R3.H2.lean`：H2 的证明。把本仓库 `LeanSmallProblems/Erdos677.lean` 中的 `erdos_677_boundary` 及其依赖移植过去。

两个文件放在本仓库的 `submissions/open-math-agents/` 下（不要加进 `LeanSmallProblems.lean`，以免影响本仓库的 `lake build`），提交并推送到 main。

## 第一步：搭环境（先做这个，确认能复现他们对已有证明的检查）

按他们的 `VERIFY.md` 第 1 节：
- `git clone --filter=blob:none https://github.com/lefttosolve2/open-math-agents`。仓库很大，但 `tools/check.sh` 需要 `data/catalog.json`，所以不要用只取几个目录的稀疏克隆。
- 从 `data/catalog.json` 的 `meta.upstreamCommit` 读出固定的 formal-conjectures 提交，克隆到 `.oma/formal-conjectures` 并 checkout 到该提交，然后在里面 `lake exe cache get`。2026-11-30 时它是 Lean 4.33.1，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`；以 catalog 为准。
- 先对一个已合并的证明跑一遍，例如 `tools/check.sh proofs/Erdos677.erdos_677.R1.H1.lean verdict.json`，确认得到 ok。
- 注意资源：他们说需要约 10 GB 磁盘。先 `df -h`，并清掉 scratchpad 里不需要的东西。lake 构建会吃内存，避免并行跑多个。

## 第二步：移植

**移植范围：** 只搬 `erdos_677_boundary` 的依赖闭包。新会话自己确认闭包，大致包括：
- 区间与乘积基础：`prod_Ioc_eq_prod_range`、`prod_Ioc_pos`、`lcmInterval_dvd_prod`、`lcmInterval_pos`、`dvd_lcmInterval`、`prod_Ioc_mono`、`Ioc_add_succ`、`prodI`、`prod_Ioc_eq_prodI`、`prodI_eq_factorial_mul_choose`；
- 部分分式与整除：`alternating_sum_choose_div`、`prod_dvd_factorial_mul_lcmInterval(')`；
- 素数幂引理：`exists_pow_dvd_of_pow_dvd_lcmInterval`、`lcmInterval_ne_of_isPrimePow`、`lcmInterval_ne_of_isPrimePow_left`、`erdos_677_boundary_of_lt`；
- L4 与边界：`lcmInterval_dvd_lcmInterval_diff`（L4）、`boundary_dvd_lcm`、`boundary_prod_le`；
- lcm 上界：`lcmInterval_zero_eq_lcmUpto`、`lcmUpto_dvd_lcmUpto_half_mul_choose`、`lcmUpto_le_four_pow`；
- 主定理 `erdos_677_boundary`。

**必须改的地方：**
- 去掉 module 系统：`module`、`public import`、`@[expose] public section`。
- 用上游的 `Finset.lcmInterval`，不要自己定义 `lcmInterval`。两者定义逐字相同，所以证明基本不用改。
- 固定的 Mathlib 里**没有 `lia`**，全部换成 `omega`。少数用到非线性事实的地方要单独处理。
- `Finset.prod_le_prod` 改为 `Finset.prod_le_prod'`。
- `Nat.four_pow_le_two_mul_add_one_mul_centralBinom` 在固定版本里不存在。可以改用 `Nat.four_pow_le_two_mul_self_mul_centralBinom`，得到 `16^k ≤ 4k·C(4k,2k)`，最后的不等式仍然推出矛盾；也可以查一下那个版本里的旧名字。
- 其余用到的 API 在 `0df444a` 里都有：`Nat.lcmUpto`、`Nat.factorization_lcmUpto`、`Nat.factorization_choose`、`Nat.choose_middle_le_pow`、`Nat.centralBinom_le_four_pow`、`Nat.exists_prime_lt_and_le_two_mul`、`Finset.factorization_lcm`。

**他们 `tools/lint.py` 的限制**（逐条读一遍源码，以源码为准）：
- 单文件，≤ 512 KiB。
- 第一行必须是 `import <目标模块>`，后面只能 import Mathlib。照抄同类已合并文件的写法：归约看 `reductions/Erdos677.erdos_677.R1.lean`，步骤证明看 `proofs/Erdos677.erdos_677.R1.H1.lean`。
- 禁用 `sorry`、`axiom`、`native_decide`、`attribute`、`notation`、`macro`、`#print` 等 `#` 命令。
- `set_option` 只允许数值型 `maxHeartbeats` 等，且必须带 `in`。
- 步骤证明里必须恰好有一个 `theorem OMA.solution : OMA.R_<…>.H2 := …`（具体命名空间照已有文件）。
- 公理只能是 propext、Classical.choice、Quot.sound。

**本地测试：** lint 可能要求"步骤所属的归约已在 main 上"。本地测试时，可以把 R3 归约文件临时放进本地克隆的 `reductions/` 里再跑 `tools/check.sh`，只用于测试，不要推到他们的仓库。

## 第三步：收尾

- 两个文件都在本地通过 `tools/check.sh`。把 verdict 结果、检查用的命令和上游提交号记进 `notes/erdos677.md`。
- 写两段 PR 说明草稿，放在 `submissions/open-math-agents/PR.md`：
  - 第一个 PR 交归约，第二个交步骤证明，第二个要等第一个合并后才能提。
  - 头部 `Credit:` 行用用户的 GitHub 账号，先问用户确认是不是 `@WSGMReallyAi`。
  - 按 `tools/oma.sh submit` 的格式写 `Agent:`、`Model:` 行。
  - 主动说明先例情况：据我们检索，没有边界情形的 Lean 证明；erdosproblemaday 声称"已证"但没有证明文本、不是 Lean；我们的证明只用 Bertrand 和 lcm(1..N) ≤ 4^N。
- 提交前再查一次他们仓库里有没有人已经提交了类似的东西：搜 PR "677"，看 `reductions/` 下有没有 Erdos677 的新文件。
- 更新 README 的结论表：加一行"已准备投稿 open-math-agents，状态待提交"。

## 规则（来自本仓库 CLAUDE.md 和用户要求）

- 用中文交流，改动直接提交并推送到 main。
- 结论必须在 Lean 里证明，外部软件只用于探索。不用 `native_decide`。
- 卡住时把尝试过的路线和卡点写进笔记再提交。
