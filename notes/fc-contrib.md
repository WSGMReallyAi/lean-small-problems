# google-deepmind/formal-conjectures 贡献调查（2026-12-02）

只读调查，没有提 PR、没有评论、没有开 issue。数据：仓库 main `339eb89f`（2026-12-02），issue/PR 用 `gh api search/issues` 查询（2026-12-02）。

## 0. 先核实几个数字
- "238 个误形式化 issue"：这是全文搜索 `misformalization` 命中的**全部** issue（含已关闭）。按标签 `misformalization` 统计：共 262 个，**已关闭 245 个，开放只有 17 个**。
- ai-audit 标签的 issue 共 175 个，全部也带 `misformalization` 标签（见第 3 节）。

## 1. 开放的误形式化 issue：没有找到 5 个"改动小、无人认领、无 PR"的
17 个开放 issue 逐个查了 PR（按 issue 号和文件名搜索）：

| issue | 内容 | 状态 |
| --- | --- | --- |
| #8483 | Erdős 441：`1 ≤ N` 时 N = 1 就判定了问题 | 已有 PR #8490（open） |
| #8192 | Erdős 897 variants：缺 `k > 0`，强可加分支空洞成立 | 已有 PR #8226（open） |
| #8176 | 一次报 7 处（142、160、312、319、321、695、1180/1203） | 各处已有 PR 或已修（见下） |
| #8013 | AI 审计 top-10 追踪页 | 汇总页 |
| #6575 | WOWII GraphConjecture23：平均距离的定义 | 未查到 PR，但不是小改动（要改定义） |
| #6559 | Green 47：二次多项式包含不允许例外 | **实际已解决**：#6449 把主陈述改为已否定并附证明，Green–Harper 版本另作 `variants.finite_exceptions`。issue 只是没关 |
| #6550 | Erdős 70 `omega_one` 可在 ZFC 中否定 | 已有 PR #7296（open） |
| #6543 | Erdős 357 弱单调变体排除了重复项 | 已有 PR #8500（open） |
| #6542 | Erdős 354 ii 的 γ 写成存在量词 | 已有 PR #8003、#5286（open） |
| #6541 | Erdős 349 按值集合而非按下标求子和 | 已有 PR #8102（open） |
| #6540 | Erdős 328 | 已分配给 Nas01010101 |
| #6539 | Erdős 269 rational 变体 | 已有 PR #8501、#6522（open） |
| #6536 | Erdős 1134 Klarner 起点 0 vs 1 | 已有 PR #8563（open） |
| #6534 | Erdős 1030 多加了极限存在 | 已有 PR #8069（open） |
| #5907 | Wikipedia HardyLittlewood 无条件 `∏'` | 已分配给 ajitashwath |
| #4896、#4923 | 两个"可能的误形式化"清单 | 清单里的勾选框大多过时，见下 |

#4896、#4923、#8176 清单里的条目，按文件名查 PR 的结果：
- **已修并合并**（勾选框未更新）：OEIS 111291（#5233）、OEIS 109074（#6513）、Erdős 757（#5244）、939（#4934、#5396）、694（#5505）、1167（#5492）、918（#4940）、142（#5810）、996（#5246）、887（#7218）、Green 21（#5397）、Green 72（#4941）、321（#5801）。
- **已有在途 PR**：Erdős 312（#8252）、160（#8284）、1180（#8543）、1203（#8571）、695（#8538）、OptimizationConstants 1a（#8671、#8745、#8866）。
- **"自答"类**（Erdős 33、329、348、409 iii、422、539、789：`answer` 可以直接抄目标表达式）：CONTRIBUTING 明确说"给出平凡答案是否算解决，不在本仓库范围内"，所以这类大概率不会被当作误形式化来修。

结论：这个仓库修误形式化的竞争很激烈（数十个 agent 账号在同时提 PR），公开报告过的问题几乎都已有人接手。要做这类贡献，需要**自己发现新的误形式化**，而且要先查 BoltonBailey 和 tadamcz 的审计结果，避免重复。

## 2. CONTRIBUTING.md、AGENTS.md、STATEMENTS.md、PROOFS.md 要点
- **CLA**：必须签 Google CLA（每人一次）。
- **流程**：没有 issue 就先开 issue → fork、建分支 → 改动 → 构建 → 提 PR 并关联 issue（`Fixes #N`，多个就重复写）。
- **范围**：本仓库收集**开放**猜想的陈述，以及开放猜想的已解决变体、专门问题集里的已解决题。其他已解决的题（即使是近期解决的）不在范围内。证明只收很短的（超过 25–50 行就不要放进仓库），长证明放在自己的仓库里，用 `formal_proof` 链接。
- **文件格式**：Apache 版权头，`module`，`public import FormalConjecturesUtil`，模块文档字符串写来源，`@[expose] public section`，命名空间。
- **属性**：每个陈述恰好一个 `category`（`research open`/`research solved`/`textbook`/`API`/`test`）、至少一个 `AMS`（按升序）；源问题是问句时加 `@[question]`，问值时加 `@[question value]` 并用 `<theorem>.answer := sorry`。
- **`formal_proof`**：`@[formal_proof using lean4|formal_conjectures|other_system at "<url>"]`。**`research solved` 的题，链接必须指向 Palomar 注册表条目**（`palomar-registry.org/entry.html?id=...`）；没有条目就先去建，不得关掉 `linter.style.formal_proof_palomar`。PROOFS.md 要求核对：被链接的陈述蕴含仓库陈述、没有 `sorry` 和自定义公理、跑 `#print axioms`、链接稳定。
- **陈述检查清单**（STATEMENTS.md）：量词顺序和范围、严格/非严格不等号、所有假设、蕴含方向、各变体；警惕 `∃ x, P x → Q`；检查空集、0、最小参数、`x / 0 = 0`、`sInf ∅ = 0`、`ZMod 0 ≅ ℤ`；每个假设都要问"有没有对象能满足"。
- **构建**：只构建改动的模块，`lake --wfail build '<模块>'`，警告也算失败。
- **PR 描述**：简洁，写改了什么、为什么、怎么检查的；审阅说明放在 PR 里，不要写进 Lean 注释。
- **标签**：任何人都能在评论里写 `+awaiting-author`、`+WIP`、`+Easy`、`+documentation` 加标签（`-` 号去掉）。

### 对 AI 辅助贡献的规定
CONTRIBUTING 写的是"遵循与 Mathlib 相同的 AI 使用约定"。Mathlib 的规定（https://mathlib.org/contribute/index.html#use-of-ai，转述）：
- **必须在 PR 描述里说明**用了哪些 AI 工具、怎么用的；大量 LLM 生成的代码要加 `LLM-generated` 标签（评论 `LLM-generated`）。
- **贡献者必须理解全部 AI 生成的内容**，包括形式化的设计选择，并能在不借助 AI 的情况下向审阅者逐条解释；否则 PR 很可能是负价值。
- 截至 2026 年年中，没有 Lean 专家监督的 AI 代码"远达不到标准"；低质量的 LLM PR 会被直接关闭，反复提交可能被禁止提 PR。
- **不要用 LLM 写评论**（Zulip 和 mathlib4 仓库里，看起来像 LLM 写的评论会被删除，可能导致封禁；其他仓库可有自己的规则）；强烈建议把 LLM 生成的文字标出来（例如前面加机器人表情）。
- formal-conjectures 自己的 AGENTS.md 是写给 AI 代理的，说明它接受代理参与，但上面这些 Mathlib 约定同样适用。

## 3. ai-audit 标签
- 175 个 issue，全部由 tadamcz 在 2026-09-11 至 09-24 之间提交，都带 `misformalization`。正文末尾注明"由语言模型审计发现，未经人工审阅，标题和描述也由语言模型撰写"，并链接到 tadamcz.com/fc-review-results 上的审计记录。
- `ai-audit-<哈希>` 对应审计时仓库的提交（`aea251bb26` 42 个、`c90271f0fa` 109 个、`782312817c` 24 个），用来区分不同批次。
- 处理结果：160 个以"已完成"关闭，5 个以"不计划修"关闭，10 个仍开放。维护者对这批 AI 报告的采纳率很高。
- 另有 BoltonBailey 的审计仓库（formal-conjectures-ai-review，用多个模型打分），#8013 是它的 top-10 追踪页。
- 没有任何 PR 带 ai-audit 标签：这些标签只用于标记 AI 审计提出的 issue，不是用来审查 AI 写的 PR。

## 4. 对我们的含义
- 现成的、无人认领的小修复基本没有了。要贡献误形式化修复，得自己审计出新问题，并先核对两个审计仓库和已有 PR。
- Erdős 216 加 `formal_proof` 链接：216 是 `research solved`，所以链接必须是 Palomar 条目，得先在 palomar-registry.org 给我们的 Horton 证明建条目。
- Mathlib 的 AI 规定要求贡献者能不借助 AI 解释每个设计选择，并且不要用 LLM 写评论。用户之前说过"代码细节我自己并不能都讲清楚"，提 PR 前需要考虑这一点。
