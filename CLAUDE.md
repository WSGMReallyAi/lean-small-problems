# CLAUDE.md

## 交流

- 始终用中文与用户交流。

## Git 工作流

- 改动直接提交并推送到 `main`，不开新分支。

## 给外部仓库（Google 等要求签 CLA 的项目）的提交

- 适用于给 google-deepmind/formal-conjectures 等需要签 CLA 的仓库准备的 commit（推送到用户自己的 fork，由用户在网页上创建 PR）。
- commit 作者用用户本人的名字和已签 Google CLA 的 outlook 邮箱（开始前向用户确认，本文件不写邮箱，因为仓库是公开的）。
- **不要**加 `Co-Authored-By: Claude …`、`Claude-Session: …` 等尾注：CLA 检查会核对每个 commit 的作者和共同作者，Claude 的邮箱无法签 CLA，会卡住合并。
- AI 的参与要在 PR 描述里如实写明：改动由 AI 代理（Claude Code）完成，用户负责检查。PR 描述草稿交给用户。
- 本仓库（lean-small-problems）自己的 commit 照常保留 Claude 署名尾注。
- 不在外部仓库发评论、开 issue 或 PR，除非用户明确要求。

## 题目组织

- 每道题放在 `LeanSmallProblems/` 下的单独文件里，并在 `LeanSmallProblems.lean` 中 import。
- `README.md` 按题目记录以下信息：
  - **来源**：题目出处（论文、网站、问题集等，附链接）
  - **形式化陈述出处**：Lean 陈述是自己写的，还是取自已有项目（附链接）
  - **验证状态**：例如 未开始 / 仅陈述（含 `sorry`）/ 已证明（`lake build` 通过且无 `sorry`）
  - **使用模型**：参与证明的 AI 模型
  - **人工核对情况**：陈述是否经人工核对与原题一致、核对人与日期

## 构建

- `lake build` 构建项目；`lake exe cache get` 拉取 Mathlib 预编译缓存。
