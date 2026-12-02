# CLAUDE.md

## 交流

- 始终用中文与用户交流。

## Git 工作流

- 改动直接提交并推送到 `main`，不开新分支。

## Google 项目的 commit 不加共同作者

- 凡是给 Google 的项目（如 google-deepmind/formal-conjectures）做的 commit，**不要**加 `Co-Authored-By: Claude …` 和 `Claude-Session: …` 尾注。
- 原因：Google 的 CLA 检查会核对 commit 的作者和共同作者，Claude 的邮箱无法签 CLA，检查会失败，导致无法合并。commit 作者用用户本人已签 CLA 的身份。
- AI 的参与在 PR 描述里说明。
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
