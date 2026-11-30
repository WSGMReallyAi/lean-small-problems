# CLAUDE.md

## 交流

- 始终用中文与用户交流。

## Git 工作流

- 改动直接提交并推送到 `main`，不开新分支。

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
