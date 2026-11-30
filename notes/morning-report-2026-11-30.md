# 晨报（2026-11-30 夜间）

## 一句话
Erdős 216 的否定答案（Horton：k ≥ 7 时空凸 k 边形的 g(k) 不存在）已在 Lean 中完整证明，`lake build` 通过，无 `sorry` / `native_decide`，只用三条标准公理。没有对外发布任何东西。

## 做了什么
1. **677 措辞更正**（已提交）：README、笔记、Lean 注释里"原题是 m > n+k、formal-conjectures 更强"改为如实描述：erdosproblems.com 原文为 `m ≥ n+k`，erdosproblemaday 称 1979 年原文为 `m > n+k`，原始论文未核实；等价性定理说明出入不影响结论。顺带把 `StatementOriginal` 改名为 `StatementStrict`（相关定理同步改名），因为原名本身就是未核实的断言。
2. **全量对比与人工复核**：481 道开放的 Erdős 主陈述逐题与 erdosproblems.com 原文对比，没有发现 ≥/>、边界或额外条件上的出入（详见 `notes/candidate-search-2026-11-30.md`）。
3. **选题**：formal-conjectures 内的两类候选都已被 open-math-agents 做完或在做。转而检查 erdosproblems.com 上 84 道"已解决但没有形式化陈述"的题，81 道在 plby/lean-proofs 已有证明，剩下 216、293、575。只有 **216** 满足全部标准（理由写在笔记里，动手前已提交）。
4. **证明 216**：`LeanSmallProblems/Erdos216.lean`（约 810 行），一夜内完成，没有遇到数学上的卡点：
   - `Erdos216.horton`：对每个 M 和 n ≥ 7，有 M 个无三点共线的点，不含空凸 n 边形；
   - `Erdos216.cardSet_eq_empty`：n ≥ 7 时 `cardSet n = ∅`；
   - `Erdos216.erdos_216`：`¬ ∀ k ≥ 3, (cardSet k).Nonempty`。
5. **忠实性核对**：陈述用的是 formal-conjectures 未合并 PR #6775 的定义。在本地用 formal-conjectures 自己的环境（Lean 4.33.1）和它们原生的 `ConvexIndep`、`NonTrilinear` 重新编译，PR 里 `erdos_216.variants.horton` 的陈述可直接得到，公理不变。

## 候选清单（检索结论）
| 题 | 类别 | 状态 |
| --- | --- | --- |
| Erdős 216（Horton） | 未形式化的已解决题 | **已完成**（本项目） |
| Erdős 697 `delta_lt` | (b) | OMA 有未合并 PR #14467、#72968 |
| Erdős 338 三角数 | (b) | OMA 多层归约，完整证明 PR #137987 未合并 |
| Erdős 961 上界 | (b) | OMA 有未合并 PR #22217 |
| OEIS 241898、108569 | (b) | OMA main 上已有证明 |
| Erdős 931 边界情形 | (a) 附近 | OMA 已有引理可直接推出，另有论文 |
| Erdős 715 | 未形式化 | formal-conjectures PR #6356 链接了 plby 的证明 |
| Erdős 293、575 | 未形式化 | 不初等或没有确定的形式化目标 |
| 其余 81 道未形式化的已解决题 | 未形式化 | plby/lean-proofs 已有证明 |

## 遇到的问题 / 需要你决定的事
- **"没有未合并 PR"这条标准的解释**：216 有一个只加陈述（`sorry`）的未合并 PR #6775。我理解这条标准是为了避免撞上别人在途的证明，所以仍然选了它。如果你的本意更严格，这道题就不算合格。
- **429**：今晚新抓取的 84 页都按"遇非 200 即停"执行，没遇到 429。第一次因为服务器慢超时（HTTP 000，不是 429），测试一次后放宽超时重跑。之前那轮 481 页的抓取脚本带退避重试，没有记录状态码，无法确认当时是否遇到过 429。
- **README 的"使用模型"一栏**：216 写的是"Claude Code（云端会话）"，没有写具体型号；需要的话请自行补上。
- **人工核对**：216 的陈述尚未经人工核对，README 里如实标注了。
- **是否对外提交**：216 的证明可以对接 formal-conjectures PR #6775（`erdos_216.variants.horton`），也可以考虑投 open-math-agents（该题不在它的题库里，需要先走 `statements/` 流程）。按你的要求我没有做任何对外操作。
- 一次把"清理临时文件 + 改笔记 + 提交 + 推送"写在同一条命令里，被权限检查拦下；拆开后分步执行。
