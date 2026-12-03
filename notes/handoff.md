# 交接（2026-12-03，写给下一个会话）

先读本文件，再按需读其他笔记。`notes/handoff-open-math-agents.md` 已作废，只作历史记录。

## 仓库现状
- Lean 4 + Mathlib（v4.37.0-rc1）项目，`lake build` 通过。唯一的 `sorry` 是开放问题 `erdos_677` 本身。
- 三个题目文件，主要定理都只依赖 `propext`、`Classical.choice`、`Quot.sound`：
  - `LeanSmallProblems/Erdos677.lean`：Erdős 677 的部分结果（k ≤ 2、k = 4、边界情形 m = n+k、≥/> 两种写法等价）。这条线已结束，笔记 `notes/erdos677.md`。
  - `LeanSmallProblems/Erdos216.lean`：Horton 定理（k ≥ 7 时 g(k) 不存在）。笔记 `notes/erdos216.md`。
  - `LeanSmallProblems/CyclotomicGap.lean`（约 2700 行）：arXiv:2611.22795（Qi-Yang Zheng，分圆多项式最大间隙）**全部带编号的结果**：Prop 2.1、Lemma 2.2、Thm 1.1、Cor 1.2、Thm 4.1、式 (5.1)、Prop 5.1、5.2、Example 3.1、4.2，以及 Ambrosino–Hong–Lee、Zhang 两个猜想。Example 4.2 第三句用显式计算的 Φ₁₉₅（`decide +kernel`，不用 `native_decide`）。未形式化的只有两处无编号评注。笔记 `notes/cyclotomic-gap.md`；Python 核对脚本 `scripts/cyclotomic_gap/check_gaps.py`（共 5998 组）。
- README：三行的"使用模型"和"人工核对"已按用户要求填写。CyclotomicGap 的独立复核据用户告知在另一个会话中进行，仓库里没有记录（README 已注明）。注意：那次复核早于 Example 3.1/4.2 的加入。
- Zenodo 存档（README 顶部有表）：v1.1 DOI 10.5281/zenodo.24717597（提交 `2bec90f`，含全部例子）；v1.0.0 DOI 10.5281/zenodo.24714306。元数据 `.zenodo.json`，作者 WSGMReallyAi，Apache-2.0，含 AI 使用说明。

## 进行中 / 待用户决定
1. **给 Zheng 的邮件**：完整草稿已在对话中给用户，由用户本人发送。作者邮箱 zhengqy29@mail2.sysu.edu.cn（来自其 2022–2023 年论文，不确定仍有效；2611.22795 本身没写邮箱）。不要代发。
2. **formal-conjectures PR #6775（Erdős 216）**：用户在下面评论过（只有这一条评论，没有 fork、没有 commit）。PR 仍开放未合并，标签 `erdos-problems`、`formal-proof`、`awaiting-author`。`formal-proof` 不是自动化加的，大概是维护者看到形式证明后手动加的，在等 PR 作者 AItoBit 修改。
3. **Palomar 条目**（`notes/palomar.md`）：formal-conjectures 要求 `research solved` 的 `formal_proof` 链接必须指向 Palomar 条目。Palomar 上目前没有 Horton/216 条目。建议为 216 单独建一个小仓库（Challenge.lean 只 import Mathlib、Solution.lean、comparator.json、formalization.yaml、LICENSE）；作者栏只能写人（用户），AI 写在 `automation.methods`。用户还没决定是否做；提交必须由用户在浏览器里完成，注册前要用户明确同意。
4. **formal-conjectures 贡献调查**（`notes/fc-contrib.md`）：带误形式化标签的开放 issue 只有 17 个，几乎都已有 PR 或已认领，没有现成的小修复可接。要贡献得自己审计新问题。该项目遵循 Mathlib 的 AI 规定：PR 描述必须说明 AI 使用，贡献者要能不借助 AI 解释每个设计选择，不要用 LLM 写评论。
5. **open-math-agents**：查过，三类结果都没有对应的未解题（677 的 k=4 已被别人证掉，216 和 arXiv 论文不在题库）。暂不投稿。

## 规则（CLAUDE.md 和用户要求）
- 中文交流；改动直接提交并推送到 `main`（会话分支也推一份，否则停止钩子会提醒）。
- **给 Google 项目（如 formal-conjectures）的 commit**：作者和提交者都用用户本人签了 CLA 的身份（邮箱开始前问用户，不写进公开仓库），**不加** `Co-Authored-By: Claude` 和 `Claude-Session` 尾注，AI 使用写在 PR 描述里。本仓库的 commit 照常加 Claude 尾注。
- 只用标准公理，不用 `native_decide`、不加 `axiom`；可信度如实标注。
- 不对外发布任何东西（PR、评论、邮件、注册条目），除非用户明确要求。
- 不把未核实的说法写成事实；和仓库记录冲突时先问用户（本会话两次这样做过：216 复核日期、677 边界情形先例）。
- 抓取外部网站要限速，遇到 429 就停。

## 环境提示
- SessionStart hook 自动装 elan、拉 Mathlib 缓存；冷启动时第一次 `lake env lean` 可能要 8–9 分钟，之后几秒。
- `gh api` 只能直接访问本仓库；其他公开仓库用 `gh api search/issues`（查询必须带 `is:issue` 或 `is:pull-request`），文件用 `git clone --filter=blob:none` 或 raw.githubusercontent.com。GitHub 网页 PR 页面经 web-fetch 常返回 500。
- `gh pr` 等 GraphQL 命令被代理拒绝；无法替用户 fork 或开 PR。
