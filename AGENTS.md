# Claude Code / OpenAI Codex

## 交流

- 始终用中文与用户交流。

## 多变量问题的研究顺序

遇到多个参数都要求“任意”的问题，优先找能一次覆盖整族的结构和定理。先分清哪些量固定、哪些可调整，区别任意有限个、逐维成立和常数也统一。检查对称性、缩放、共用算子、守恒量及能量估计，把共同条件尽量一次证明。可用特例检验猜想；当共用结构已提取或出现具体障碍，再分别研究例外模式、退化边界和反例。保留尚未验证的连接步骤，避免把抽象条件定理外推为完整物理解。

拿到共同方程后，优先从同一个可行域提取单个参数的完整范围、哪些子集能同时独立取任意值、怎样判定整个给定区间内的所有组合。标明固定量与允许跟随调整的量。各坐标分别无界不保证能联合任意取值。

## 寻找可形式化的论文

- 用户未限定学科时，除数学外，也考虑离散数学、理论计算机科学（尤其算法）、理论物理、量子物理、编程语言、形式语言与自动机、计算复杂性、元数学、经济理论、信息论、运筹优化、量子信息、广义相对论与量子宇宙学、博弈论、系统与控制、计算机逻辑、理论化学、统计与机器学习理论等等领域。按具体定理是否适合用 Lean 验证来筛选。
- 优先找陈述明确、能复用现有库、可从小结果切入的论文。查找已有形式化工作，区分覆盖全篇、部分重合和暂未查到，说明预计工作量及是否需要枚举。

## 枚举前确认

- 开始枚举前，先说明目的、范围、预计规模和能否中断续跑，等用户明确同意后再运行。证明所需的枚举和额外交叉检查都适用。已获同意的范围内无需重复询问。

## Git 工作流

- 改动直接提交并推送到 `main`，不开新分支。

## 工作记录与交接

- 接手仓库任务时，先读 [`notes/handoff.md`](notes/handoff.md)，再按需查阅专题笔记。
- 每项有实质进展的任务在结束前主动更新交接笔记。简要记录做了什么、结果和验证情况，以及需要后续处理或由用户决定的事项。选题筛查、复核结论和用户决定即使没有代码改动，也要记录。已有相关条目时，直接更新该条目。
- 详细推导、排查过程和检索记录放在 `notes/` 下的对应专题笔记，从交接笔记链接过去。正式结果、验证状态和存档版本按下文规则更新 `README.md`。
- 把笔记连同对应改动一起提交并推送到 `main`。只有笔记更新时，单独提交并推送。单纯回答问题、没有产生值得交接的新信息时，无需补记。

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
  - **独立 AI 复核**：在 README 表格记录复核范围、提交和结论，省略复核模型名。给作者的邮件默认省略独立 AI 复核情况。
  - **人工核对情况**：陈述是否经人工核对与原题一致、核对人与日期

## 构建

- `lake build` 构建项目；`lake exe cache get` 拉取 Mathlib 预编译缓存。

## 给论文作者写邮件

用户要求联系论文作者时，严格按本节的规则和模板起草。模板里固定的句子照抄，`<…>` 是要填的内容，`[可选：…]` 视情况保留或删除。段落顺序不要变。

### 规则

- **只起草，不发送。** 邮件由用户本人发出。
- **不要在对话里直接粘贴邮件草稿或邮件中的链接。** 用户从 App 复制时可能混入不可见字符，导致仓库链接失效。将收件地址、主题、正文和署名保存为仓库外的 UTF-8 纯文本（无 BOM）.txt 附件，对话中只提供附件下载入口和简短中文说明。
- **交付前检查最终文本文件。** 每个网址单独占一行，不加 Markdown 标记或尾随标点。检查并清除零宽字符、字节序标记、替换字符（U+FFFD）等异常字符，确认文件中的网址与核对过的原始网址逐字符一致。单独提供邮件所需的代码链接时也用这种方式。
- **邮件正文不放进本仓库**（仓库公开，邮件是用户的私人信件）。交接笔记里只记"已起草 / 已发出 / 已回复"，不写回信内容，也不写对回信态度的评价。
- **收件地址照抄论文**（通常在最后一页的作者信息里，或首页脚注）。论文里没有就不要猜，也不要按学校邮箱规律拼，请用户在 arXiv 摘要页 "Submission history" 里点 "view email" 查看。
- **语言**：默认英文。作者是中文母语者时，问用户用中文还是英文（中文模板见下）。
- **署名** `WSGMReallyAi`。每次都提醒用户检查发件邮箱的**显示名**是不是真名。
- **称呼**用作者全名（"Dear <全名>,"），不猜 Prof./Dr. 等头衔。多位作者写成 "Dear A, B, and C,"。
- **代码链接**用 Zenodo **版本** DOI，加上固定到完整提交哈希的 GitHub 链接。
- **每次写邮件，包括先单独提供代码链接时，都要直达对应的 `.lean` 文件。** 按固定提交核对文件路径，链接以 `.lean` 结尾。仅在用户明确要求时附加行号。涉及多个文件时，按内容分别列出直达链接。
- **存档更新**：如果这篇的形式化在最新存档之后，先更新 `.zenodo.json`（标题、简介、关键词、`related_identifiers`），再请用户发 release 生成新 DOI。用户发 release 后，用 GitHub API 确认 release 已发布、不是草稿，并更新 README 顶部的存档表。
- **开头一段就把限制说清楚**，不要写成"全部结果都已形式化"，然后在后文才补充例外。
- **论文陈述有问题**（缺条件、反例等）时必须写进邮件：给出具体、可以手算验证的反例，说明对主定理有没有影响，以及 Lean 版是怎么处理的。没有发现问题就明说没有发现。不写琐碎的排版问题（如页眉），除非用户要求。
- **定义名、定理名**必须是 Lean 文件里真实存在的名字，写之前用 grep 核对。
- 如实说明 AI 的作用：证明由 AI 代理写，用户负责选题和运行代理，用户本人不能讲清代码的每个细节。模板中按实际参与证明编写的情况填写 `Claude Code`、`OpenAI Codex` 或两者。两者都参与时，英文模板把 `an AI agent` 和 `the agent` 分别改为 `AI agents` 和 `the agents`。
- 起草后在对话里附上简短的中文说明：收件地址出处，邮件里提到的问题（如有），需要用户决定的地方。

### 英文模板

段落顺序：① 开场致歉 → ② 形式化了什么（含限制） → ③ 存档与代码链接 → ④ 编译与公理 → ⑤ 论文陈述的问题（或"未发现问题"） → [⑥ 条件定理的假设] → ⑦ 建议先核对的定义和定理 → ⑧ 与原文写法或证明的不同 → ⑨ 未形式化的部分 → ⑩ AI 说明 → ⑪ 许可与结尾 → ⑫ 署名。

```
To: <论文里的邮箱地址；多位作者用逗号分隔>
Subject: Lean 4 formalization of "<论文标题>" (arXiv:<编号>)

Dear <作者全名>,

I apologize for writing out of the blue. I found this email address in your arXiv preprint; I hope this message is not an intrusion.
[多位作者时改成 "these email addresses"；地址来自 arXiv 的 "view email" 时改成 "I found your contact through your arXiv preprint"。]

<② 二选一：>
<全部做完：> All results of your paper "<论文标题>" (arXiv:<编号> v<版本>) have been formalized and verified in Lean 4 (based on Mathlib).
<有限制：> All numbered results of your paper "<论文标题>" (arXiv:<编号> v<版本>) have been formalized in Lean 4 (based on Mathlib), with <数量> qualifications explained below: <限制 1>, and <限制 2>.
<接着：> This includes <逐项列出带编号的结果，如 Lemma 2.1, Proposition 2.3, Theorem 3.2 …>. <主定理在 Lean 里的表述，一两句。> [<推论或附带结果，如 "X follows as a corollary.">]
[结果多、需要逐条写出具体公式时，改用列表：]
[• <结果编号>: <公式或一句话说明>;]

Archived snapshot (DOI): https://doi.org/10.5281/zenodo.<版本 DOI 号>
Code: https://github.com/WSGMReallyAi/lean-small-problems/blob/<完整 40 位提交哈希>/<仓库内相对路径>.lean

The file compiles in full, with no sorry and no native_decide. Running #print axioms on the main theorems shows that they depend only on Lean's three standard axioms (propext, Classical.choice, Quot.sound).

<⑤ 二选一：>
<未发现问题：> No problems with the statements in the paper were found during the formalization.
<发现问题：> During the formalization I noticed one point in the statement of <结果编号>. As stated, <论文的写法>. However, <缺了什么、为什么不成立>. For example, take <具体反例>. Then <验证过程>, so <结论不成立>. This does not affect <主定理>, because <原因>. In the Lean version, I added the hypothesis <假设> to <结果编号> (<为什么这个假设够用>). Apart from this, I found no problems with the statements in the paper.
[若影响主定理，如实说明影响范围，不要淡化。]

[⑥ 有条件定理时：]
[On <哪一侧>: Mathlib currently has neither <缺少的概念> nor <缺少的定理>. The formalization therefore takes these as an explicit hypothesis, <Lean 名>. This hypothesis says that <假设的内容>. <各结果额外的假设>. Under these hypotheses the following are proved: <列出条件定理>. For <真正的对象> these hypotheses are standard facts of <理论>, but they are not proved in Lean.]

If you have time to check whether the formal statements match your intent, I suggest starting with the following:

• Definitions: <Lean 定义名> (<对应论文里的什么>), <Lean 定义名> (<…>), …;
• Main theorems: <Lean 定理名>, <Lean 定理名>, ….

There are a few places where the formalization differs from the paper in presentation or proof:

• <不同 1：论文怎么写 / 怎么证，Lean 版怎么写 / 怎么证，为什么>;
• <不同 2>;
• <…>.

[⑨ 有未形式化的部分时：]
[<结果编号>: only <做了的情形> is formalized: <具体说明>. <没做的部分>, which <论文引自哪里 / 为什么没做>, is not formalized.]
[或：Not formalized: <结果 1> (<原因>); <结果 2>; ….]

I should be candid: the Lean proofs were written by an AI agent (<Claude Code / OpenAI Codex>); my role was to choose the paper and run the agent. I cannot explain every detail of the code myself. [文件注释是中文时：] Also, the comments in the file are in Chinese; I can provide a version with English comments if that would help.

The repository is under the Apache 2.0 license, and you are free to cite or use it. If any definition or statement in the formalization differs from what you intended, I would be glad to hear about it.

Best regards,
WSGMReallyAi
```

### 中文模板

段落顺序与英文模板相同。

```
收件人：<论文里的邮箱地址>
主题：论文《<论文标题>》（arXiv:<编号>）的 Lean 4 形式化

<作者全名> 您好：

冒昧打扰。这个邮箱地址是我从您的 arXiv 论文中找到的，不确定是否仍在使用；如果打扰到您，还请见谅。

您的论文《<论文标题>》（arXiv:<编号> v<版本>）中<所有带编号的结果 / 限制说明>，已在 Lean 4（基于 Mathlib）中完成形式化验证，包括 <逐项列出>。<主定理的形式化表述或附带结果。>

代码（固定版本 <版本号>）：
https://github.com/WSGMReallyAi/lean-small-problems/blob/<完整 40 位提交哈希>/<仓库内相对路径>.lean
Zenodo 存档：DOI 10.5281/zenodo.<版本 DOI 号>

文件可完整编译，没有 sorry，也没有使用 native_decide；对各主要定理运行 #print axioms，结果都只依赖 Lean 的三个标准公理（propext、Classical.choice、Quot.sound）。<形式化过程中没有发现论文陈述有问题。/ 发现的问题：具体反例、影响、Lean 版的处理。>

如果您有时间核对形式化陈述是否符合原意，建议先看以下几处：

• 定义：<Lean 定义名（对应论文里的什么）>；
• 主要定理：<Lean 定理名>。

有几处与原文的写法或证明不同：

• <不同 1>；
• <不同 2>。

<未形式化的部分及原因。>

需要如实说明：Lean 证明由 AI 代理（<Claude Code / OpenAI Codex>）完成，我负责选题和运行代理。代码的细节我自己并不能都讲清楚。

仓库采用 Apache 2.0 协议，您可以自由引用或使用。如果形式化中的某些定义或陈述与您的原意有出入，欢迎指出。

祝好！
WSGMReallyAi
```
