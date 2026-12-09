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

## 给论文作者写邮件

用户要求联系论文作者时，按下面的规则和格式起草。

- **只起草，不发送。** 邮件由用户本人发出。
- **邮件正文直接写在对话里**，不要只给文件（用户的网络打不开会话里的文件）。
- **邮件正文不放进本仓库**（仓库公开，邮件是用户的私人信件）。交接笔记里只记"已起草 / 已发出 / 已回复"，不写回信内容，也不写对回信态度的评价。
- **收件地址照抄论文**（通常在最后一页或首页脚注）。论文里没有就不要猜，请用户在 arXiv 摘要页 "Submission history" 里点 "view email" 查看。
- **语言**：默认英文；作者是中文母语者时问用户用中文还是英文。
- **署名** `WSGMReallyAi`。提醒用户检查发件邮箱的**显示名**是不是真名。
- **代码链接**用 Zenodo 版本 DOI，加上固定到某个提交的 GitHub 链接（不要用 `main`）。如果形式化在最新存档之后，先更新 `.zenodo.json`，再请用户发 release 生成新 DOI。用户发 release 后，用 GitHub API 确认 release 已发布、不是草稿。
- **开头一句就把限制说清楚**，不要写成"全部结果都已形式化"，然后在后文才补充例外。
- **论文陈述有问题**（缺条件、反例等）时写进邮件：给出具体反例，说明对主定理有没有影响，以及 Lean 版是怎么处理的。没有发现问题就明说没有发现。
- 如实说明 AI 的作用：证明由 AI 代理写，用户负责选题和运行代理，用户本人不能讲清代码的每个细节。

格式（按需增删段落）：

```
To: <论文中的地址>
Subject: Lean 4 formalization of "<论文标题>" (arXiv:<编号>)

Dear <作者全名，多位作者用逗号和 and 连接>,

I apologize for writing out of the blue. I found this email address in your arXiv preprint; I hope this message is not an intrusion.

<第一段：哪些结果在 Lean 4（based on Mathlib）中形式化了，限制在同一句里说明；然后列出覆盖的结果，以及主定理的形式化表述。>

Archived snapshot (DOI): https://doi.org/10.5281/zenodo.<版本号>
Code: https://github.com/WSGMReallyAi/lean-small-problems/blob/<完整提交哈希>/LeanSmallProblems/<文件名>.lean

The file compiles in full, with no sorry and no native_decide. Running #print axioms on the main theorems shows that they depend only on Lean's three standard axioms (propext, Classical.choice, Quot.sound).

<论文陈述的问题（具体反例、对主定理的影响、Lean 版的处理）；或者 "No problems with the statements in the paper were found during the formalization."。>

If you have time to check whether the formal statements match your intent, I suggest starting with the following:

• Definitions: <Lean 定义名（对应论文里的什么）>;
• Main theorems: <Lean 定理名>.

There are a few places where the formalization differs from the paper in presentation or proof:

• <和论文写法或证明不同的地方，每条一项>

<没有形式化的部分及原因。>

I should be candid: the Lean proofs were written by an AI agent (Claude Code); my role was to choose the paper and run the agent. The definitions and theorem statements were also checked by an independent AI instance. I cannot explain every detail of the code myself. <如果文件注释是中文：> Also, the comments in the file are in Chinese; I can provide a version with English comments if that would help.

The repository is under the Apache 2.0 license, and you are free to cite or use it. If any definition or statement in the formalization differs from what you intended, I would be glad to hear about it.

Best regards,
WSGMReallyAi
```
