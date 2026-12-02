# Palomar 注册表调查（2026-12-02）

背景：formal-conjectures 规定，`research solved` 题目的 `formal_proof` 链接必须指向 Palomar 条目（见 `notes/fc-contrib.md`）。Erdős 216 的 PR #6775 已被打上 `formal-proof` 标签，所以要链接我们的 Horton 证明，需要先有 Palomar 条目。本次只调查，**没有建条目、没有提交任何东西**。

资料来源（2026-12-02 读取）：palomar-registry.org 的 About、How to submit、llms.txt 页面；数据 API `data.palomar-registry.org/api/v1/results`；GitHub 上 PalomarRegistry/PalomarPolicy 的 `CONTRIBUTING.md`、`docs/governance.md`、README；PalomarRegistry/PalomarTemplate 的 `formalization.yaml`；PalomarRegistry/PalomarSubmission 的 `toolchains.json`。

## 1. Palomar 是什么、由谁维护
- **用途**：公开、可检索的 Lean 形式化注册表。每个条目指向某个公开 GitHub 仓库的一个固定 commit（完整 40 位 SHA），记录被检查的形式陈述、依赖、证明检查结果和一份自动审查报告。它是"注册表"不是"仓库"，代码仍在你自己的仓库里；Palomar 会保留一个公开备份 fork。
- **检查方式**（全自动，没有人工审稿）：
  1. 机械检查：用 Comparator 核对 Solution 里的证明确实证明了 Challenge 里的陈述，只用三条标准公理（不允许 `sorryAx`、`native_decide` 带来的 `Lean.ofReduceBool`、自定义公理；普通 `decide` 可以），再用 Lean 内核和独立内核 NanoDa 重放。
  2. AI 编辑审查：语言模型判断形式陈述是否忠实于文字说明，并检查"研究兴趣门槛"：这个结果是否可能值得一篇研究论文或严肃的研究笔记，是否能找到可信的研究领域和读者。两条都要满足，不满足直接拒绝。
  3. 披露检查：`formalization.yaml` 是否写清作者、来源、自动化方法、局限、审查情况。
- 审查结果先私下给提交者看，提交者再决定注册还是撤回；撤回不留公开记录。**不是同行评审，不是期刊，不证明新颖性。**
- **治理**（PalomarPolicy `docs/governance.md`）：
  - 技术维护者：Terence Tao、Matthew Ballard、Nestor Guillen、Jaume de Dios；
  - 版主：Jeremy Avigad、Matthew Ballard、Jaume de Dios、Nestor Guillen、Bryna Kra、Kim Morrison、Terence Tao、Ravi Vakil、Akshay Venkatesh；
  - 另有科学顾问委员会。
- 截至查询时共 1816 个结果、1374 个项目。

## 2. 有没有 Erdős 216 / Horton 的现成条目：没有
用数据 API 搜索 `Horton`、`Horton set`、`empty convex`、`empty polygon`、`empty hexagon`、`Erdős 216`、`erdos 216`、`convex polygon points general position`、`holes point set`：
- 没有任何关于 Horton 定理或 Erdős 216 的条目。
- 命中的相关条目：
  - PALOMAR-2026-08-29-000013（sneed-and-feed/lean-theorems-1）：Erdős–Szekeres 凸多边形定理，不是 Horton；
  - PALOMAR-2026-08-31-000006（同一仓库）：Lovász 彩色 Helly 定理。
- 顺带查到：Erdős 677 有一个条目 PALOMAR-2026-11-29-000011 "Partial LCM collision exclusions for Erdős #677"（别人的部分结果，未细看）；arXiv:2611.22795 没有条目。

## 3. 建条目要准备什么、怎么审核、对 AI 证明的要求
### 仓库结构（常规布局，项目根目录）
```
lean-toolchain        # 不早于 v4.35.0-rc2；用 Mathlib 时必须和 Mathlib 自己的 lean-toolchain 完全一致
lakefile.toml         # 或 lakefile.lean
lake-manifest.json    # 必须提交
formalization.yaml    # 结构化元数据（见下）
Challenge.lean        # 只放陈述（可以含 sorry），给数学读者审阅；硬上限 1000 行 / 100 KiB，建议 300 行 / 32 KiB 以内
Solution.lean         # 同名同类型的声明，带完整证明
comparator.json       # 列出要比较的定理和定义
LICENSE               # 已接受的开源协议
```
- Challenge 的传递 import 只能是 Lean core、Mathlib（或 Tau Ceti、CSLib），**不能 import 项目自己的文件**。所以陈述用到的定义（`HasEmptyConvexNGon`、`cardSet` 等）要直接写在 Challenge 里。
- 仓库里**每个** Lean 源文件都必须是 `module` 文件，且不超过 10,000 行（包括没用到的文件）。
- 一个 comparator 配置对应一个条目；可以在一个配置里列多个定理。
- 整个仓库检出后不超过 500 MiB，不能有子模块、Git LFS、编译产物。

### `formalization.yaml` 的必填项（v0.4 格式，有官方模板）
- `project.name`、`project.description`（即公开摘要）、`project.authors`、`project.license`、`project.responsible_maintainers`；
- `classification.arxiv`（1–2 个，如 `math.CO`、`math.MG`）、`classification.msc2020`（如 `52C10`、`52A10`）；
- `sources`：结果来源及其关系，取值为 `formalizes`、`adapts`、`independently-proves`、`background`、`other`；
- `automation.methods`：每种自动化方式一条，`method` 取 `manual`、`copilot`、`agent`、`autonomous`、`other`，并写明 `models`、`framework`、`tool_setup`；
- `review.status`：提交前实际做过的审查，如 `unchecked`、`agent-reviewed`、`self-assessed`、`author-verified`；
- 另有 `status.scope`、`sorry_count`、`axioms`、`fidelity.divergences`、`alignment` 等。
- 文字说明（可放在 yaml、Challenge 文档或 README）要写清：每个被比较定理的白话解释、与来源的出入、原创与改编的部分、与已有形式化的关系、**作者身份与制作过程（包括 AI 参与和人工审查）**、协议。没有做过文献检索就不要声称新颖。

### 提交和审核流程
1. 把最终版本推到公开 GitHub 仓库，记下完整 commit SHA。
2. 在 submit.palomar-registry.org 的表单填仓库和 SHA，声明自己是该形式化的负责作者或维护者（或已获其同意）。
3. 证明对仓库有写权限：浏览器里用 GitHub 登录（推荐）；代理提交时则在该 commit 推一个临时 tag，再发一个秘密 gist。
4. 保存状态页链接（Palomar 不发邮件、没有账号）。机械检查在公开的 GitHub Actions 里跑；审查报告私下给你看。
5. 看完审查后决定注册或撤回。被拒的可以修改后过一段等待期再交，重复提交等待期会变长；不能申诉。
- 对代理的规定：代理不得自行驱动浏览器表单，必须先把审查结果给用户看、说明注册会永久公开什么、得到用户明确指示后才能注册。

### 对 AI 生成证明的规定
- **允许**：形式化可以由人写、由 AI 写，或混合。
- 必须在 `automation.methods` 里如实记录用了哪些模型、框架和工具。
- 提交者必须是负责作者或维护者，或得到其同意。

## 4. "作者"怎么写
Palomar 的规定（PalomarPolicy CONTRIBUTING §3.1，依据 Leiden 宣言的"人类作者"原则）：
- `project.authors` 和 `project.responsible_maintainers` **只能写人**，不能写 AI 模型、代理、系统或会话。
- AI 的实质贡献写在 `automation.methods` 和文字说明里。

按这个规定，我们的情况建议这样写：
- `project.authors: ["<你的名字或 GitHub 名 WSGMReallyAi>"]`
- `project.responsible_maintainers: ["<同上>"]`
- `automation.methods`：
  ```yaml
  - method: agent
    models: ["Claude Opus 5.5"]
    framework: "Claude Code"
    tool_setup: "Lean proof written by the agent in a Claude Code cloud session; the human operator chose the problem, ran the agent and checked compilation and axioms"
  ```
- `review.status: agent-reviewed`，`review.reviewers: ["a separate Claude instance"]`。`review.notes` 如实写：另一个独立的 Claude 实例阅读了定义和陈述，从零重新编译并运行了 `#print axioms`（2026-12-01）；仓库所有者没有逐行审阅 Lean 代码。
- `sources`：
  - Horton 1983（J. D. Horton, *Sets with no empty convex 7-gons*, Canad. Math. Bull. 26 (1983) 482–484），关系写 `formalizes`。我们用的是标准的 Horton 集构造和论证，由本项目重新推导后形式化。
  - erdosproblems.com/216 写 `background`。
- `related_formalizations`：EmptyHexagonLean（g(6)=30），关系 `independent`；formal-conjectures PR #6775 的陈述，关系 `other`。

这样写符合规定：署名和责任在人，AI 的作用在披露字段里写清楚。

## 5. 对我们仓库的具体影响（建条目前要做的事）
- **版本**：本仓库 Lean v4.37.0-rc1，高于最低要求 v4.35.0-rc2；Mathlib 固定在 v4.37.0-rc1，与工具链一致。
- **布局**：本仓库是多题目项目，没有 Challenge/Solution/comparator.json/formalization.yaml，且 `Erdos677.lean` 里有开放问题的 `sorry`。比较干净的做法是为 216 单独建一个小仓库（或本仓库里的子项目），里面放：
  - Challenge.lean：PR #6775 的定义（展开写，只 import Mathlib）和陈述；
  - Solution.lean：现有证明；
  - comparator.json、formalization.yaml、LICENSE、README。
- **研究兴趣门槛**：Horton 定理是发表过的离散几何结果，应能过门槛；但 Palomar 的 AI 审查结果事先无法保证。
- **提交**：浏览器表单和 GitHub 登录要你本人做。我可以准备仓库和文件，审查结果出来后由你决定是否注册。
