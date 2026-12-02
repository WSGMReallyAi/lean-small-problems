# CLAUDE.md

## 交流

- 始终用中文与用户交流。

## Git 工作流

- 改动直接提交并推送到 `main`，不开新分支。

## Google 项目的 commit 用用户本人的身份

- 凡是给 Google 的项目（如 google-deepmind/formal-conjectures，包括用户 fork 上准备合并进去的分支）做的 commit：
  - **作者（author）和提交者（committer）都设为用户本人**，即用户签了 Google CLA 的那个名字和邮箱（开始前向用户确认；本仓库公开，这里不写邮箱）。可用 `git -c user.name=… -c user.email=… commit`，必要时同时设 `GIT_COMMITTER_NAME/EMAIL`。
  - **不要**加 `Co-Authored-By: Claude …`、`Claude-Session: …` 尾注。
- 原因：Google 的 CLA 检查会核对每个 commit 的作者、提交者和共同作者，只有用户本人签了 CLA；出现 Claude 的身份或邮箱，检查就会失败，PR 无法合并。
- AI 的参与在 PR 描述里如实说明。
- 本仓库（lean-small-problems）的 commit 照常保留 Claude 尾注。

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
