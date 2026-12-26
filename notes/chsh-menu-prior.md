# 最优 TV 设置数的专项查重与可复用结论

**核对时间**　2026 年 12 月 26 日。对象是[二元伙伴稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/1001f87f2434fc92b5baa4de68cee9cf7964ea85/notes/chsh-binary-menu.md)和[一般菜单稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/1001f87f2434fc92b5baa4de68cee9cf7964ea85/notes/chsh-exact-menu.md)。以下约定 Alice 固定，无额外旧题，剩余两方可使用共享随机性。伙伴输入 $j$ 的答案数为 $d_j\ge2$，共有 $n\ge2$ 个输入。旁观者输入称行，每行至多 $B\ge2$ 个答案。两侧菜单先取有限。

## 01　三个问题应分别列出

写 $Z=\prod_jd_j$，$K=Z-\sum_j(d_j-1)$。$\mathcal L$ 为 Bell 局域集，$P_{\mathrm{p}}$ 表示伙伴边缘。定义

$$D(P)=\min_{Q\in\mathcal L}\max_{x,j}\operatorname{TV}(P_{xj},Q_{xj}),\qquad
 D_{\mathrm{fix}}(P)=\min_{\substack{Q\in\mathcal L\\Q_{\mathrm{p}}=P_{\mathrm{p}}}}
 \max_{x,j}\operatorname{TV}(P_{xj},Q_{xj}).$$

1. **检测。** 仅要求非局域表有非局域子表。最小统一行数恰为 $K$，包括不同 $d_j$ 与有限维量子输入。已有文献证明，见第 2 页。
2. **保留距离。** 可以为每张表另选行。精确保留 $D_{\mathrm{fix}}$ 或至少保留一半 $D$ 均恰需 $K$，见第 5 页。精确保留 $D$ 时，前稿在 $d_j=2,n\ge3$ 得到 $B=2$ 需 $K$，$B\ge3$ 需 $Z$。后一个数严格更大。
3. **保留单个得分。** 已知 Bell 函数时，可以最优化归一化或研究删除设置后的得分。最优 TV 涉及对全部允许函数同时寻优。第 3 页给出直接联系。

本次未检出覆盖前稿完整正距离分界的定理。**该判断只针对核对到的文献**。局域检测、紧行秩、正依赖、范数归一化和若干特例均有直接先例。

## 02　最接近的定理与下界来源

**异构菜单。** [Zhang，v1.1](https://yuxuanzhang1995.github.io/assets/pdf/agentic/five-setting-bell-locality-v1.1.pdf) 用固定观测边缘的赋值分布和 Helly 证明检测上界 $K$，给出三二元对面的五行例。[Steffinlongo–Renner，§VI](https://arxiv.org/abs/2612.17107v1) 给出单侧 Bell 多面体方法和同一上界。[配套程序](https://github.com/AnnaSteffinlongo/One-sided-Bell-Polytope) 的目标是判定局域性。

**直接可用。** [Yang–Qian，《Generation of Bell facets and exact quantum bounds》，定理 4.1](https://arxiv.org/abs/2612.25647v1) 允许其余各方每个输入答案数不同。设这些方共有 $N$ 个联合确定性串，响应矩阵秩为 $D_0$，则局域多面体的刻面在指定方至多用 $N-D_0+1$ 个输入。每个至多这么多行的限制局域就推出全局域。更强的是，有限维量子例用二元行取等，删除任一输入或合并某一输入的任意两个答案后落入较小局域多面体的相对内部。单个伙伴时 $N=Z$，$D_0=1+\sum_j(d_j-1)$。

**同构菜单。** [Zambrini Cruzeiro–Gisin，定理 1](https://arxiv.org/abs/2611.37893v1) 的公式为 $A^X-X(A-1)$，并证明无信号取等。[Yang–Qian，《Schmidt rank and the attainment of maximal Bell violations》，定理 2.1](https://arxiv.org/abs/2612.25533v1) 给出正有理的量子取等例，§3 讨论特定格点不等式在删除约束下的最优违反量。

同一检测下界还有 [He 的预印本](https://zenodo.org/records/24766538)、[Petkov 的手稿](https://hexagonmath.org/pdf/2612.03323v1)、[公开项目中的证明候选](https://github.com/n1stal/conjecture-lab/blob/44d34dd6faf8246ba6e22a1718453003421e9a74/research/quantum-setting-sharpness/PROOF.md)。不需要依赖这些平行证明。Petkov 的链接采用 Hexagon Math 自身的编号。

## 03　已有的距离与 Bell 得分归一化

[Amaral–Terra Cunha，定义 12，式 (24)](https://arxiv.org/abs/1709.04812) 已定义最大情境距离。对情境分布求最大就是取最坏情境。在 Bell 场景取 TV 即上文的 $D$。[Brito 等](https://arxiv.org/abs/1709.04260) 的主要度量取均匀平均。两种度量在删行时的归一化不同。

[He 关于混合相关的公开摘要](https://synapsesocial.com/papers/6b0fb5c41931a5f3d92ba589) 已明确写出双方各两输入、二元射影和两量子比特目标的 $D=\max(0,S-2)/8$。这里 $S$ 是最大 CHSH 值。该项只核到网页摘要。应承认交叠，引用时保留其模型限制。

**已有优化问题。** [Araújo–Hirsch–Quintino，式 (29)–(30)](https://arxiv.org/abs/2005.13418) 对 Bell 系数加无信号等式后，最小化各情境振幅之和。它正是本项目所需的对偶代价。设 $V$ 为归一化无信号表的平移空间，$\|U\|=\max_{x,j}\frac12\sum_{a,b}|U_{xjab}|$，则

$$\sup_{U\in V,\ \|U\|\le1}F(U)
=\min_{H\in V^\perp}\sum_{x,j}
  \left(\max_{a,b}(F+H)_{xjab}-\min_{a,b}(F+H)_{xjab}\right).$$

证明是先只保留逐情境总和为零的限制，此时各块独立，把一单位质量从最低移到最高即取等。对 $V$ 上的泛函用有限维保范延拓，所有代表相差 $V^\perp$。再对局域紧凸集分离即得距离公式。前稿双方二元的额外步骤是把这个最小化消成一次容量割，并用其紧割控制最少行数。

[Faleiro 等](https://arxiv.org/abs/2610.06799) 已证明确定性胜负事件的游戏一般不足以检出全部非局域表。距离对偶应允许 $0\le G_{xjab}\le w_{xj}$ 取中间值。前稿使用零一事件构造特殊下界，任意最优证书的形式由严格符号另证。

## 04　平局、秩与量子扰动的交叠

**平局和未取顶串。** [Yang–Qian，引理 2.1，式 (2.4)–(2.5)](https://arxiv.org/abs/2612.25647v1) 已对一般紧面写出维数亏损公式。若 $T$ 为取顶串集，刻面活跃行数至多为 $|T|-D_0+1$。§3 从逐行胜者的平局线性系统出发，在模去仿射函数后的高度空间用正依赖生成刻面。定理 3.3 显式计入 $|X\setminus T|$，§7–8 还处理一方有二元和多元两个输入时的阈值结构。这些方法应优先引用。

**距离问题多出的条件。** 取最优得分后仍需满足 TV 对偶预算。伙伴边缘系数在预算中有代价，直接商掉仿射项会丢失信息。例子是三个二元伙伴输入、三答案旁观者。局域刻面只需五行，最优有界得分却可能必须使用八行。最优法向可以是多个刻面法向的组合。前稿二元上界的附加断言是有效紧割的微分秩至多为缺失串数 $m$。子模紧集用链张成的办法属于标准消交叉方法，参见 [Lau–Ravi–Singh](https://www.cs.mcgill.ca/~mohit/COMP760A/notes_iterative_methods.pdf)。进一步的反号面计数、全容量化和秩抵消需要另证。

**量子内部点。** [Cerf–Ollivier](https://arxiv.org/abs/2603.26875) 用邻近经典策略的微扰研究量子几何，包括经过确定性点的固定二维截面。[Escolà–Calsamiglia–Winter](https://arxiv.org/abs/1908.06669) 研究全相关刻面的量子违反。Yang–Qian 定理 4.1 使用刻面上的相对内部局域点与量子违反者混合。前稿需要由平局图保证一整个无信号仿射球可以用有限量子比特策略的凸包覆盖，进而选择指定方向的扰动。本次未见直接给出这一充分条件或同一半径公式的文献。

## 05　直接推论与多伙伴版本

**推论。** 对任何固定伙伴菜单、$B\ge2$ 及任意 $0<\theta\le1/C$，精确保留 $D_{\mathrm{fix}}$、保证 $D(P|_J)\ge\theta D(P)$，甚至同时要求这两件事，三者的最小统一行数都为 $K$。这里 $C<2$ 为[边缘稿第 8–9 页](https://github.com/WSGMReallyAi/lean-small-problems/blob/1001f87f2434fc92b5baa4de68cee9cf7964ea85/notes/chsh-marginal.md)的菜单常数，故包括 $\theta=1/2$。有限维量子表和无信号表的结论相同。

**证明。** 固定伙伴边缘后，隐藏分布所在仿射空间维数至多 $K-1$。每一行在容差 $d$ 下给出一个凸约束，其辅助变量是该行把同一串的质量拆到各答案的非负份额。取所有 $d<D_{\mathrm{fix}}$，用 Helly 和有限子集个数有限，得到保留 $D_{\mathrm{fix}}$ 的至多 $K$ 行 $J$。于是

$$ D(P)\le D_{\mathrm{fix}}(P)=D_{\mathrm{fix}}(P|_J)\le C D(P|_J). $$

Yang–Qian 定理 4.1 给出 $K$ 行的量子表，其全表距离严格正，任一真子表局域，两种距离都归零。这个下界适用于任何 $\theta>0$，旁观答案只需二元。

**推广。** 有多个固定伙伴时，设其完整联合边缘本身局域。要求局域近似精确保持这份联合边缘。若其确定性响应矩阵 $\Phi$ 有 $N$ 列、秩 $D_0$，同样的论证给出 $N-D_0+1$ 行。取定理 4.1 的非平凡各方假设，这个数也最小。取等例的固定联合边缘确实局域，因为删去一行后留下非空局域表。若联合边缘非局域，固定边缘优化本身不可行。

只保持线性统计量 $Aq$ 时，只要目标在可行像中并保持归一化，维数上界相应为 $N-\operatorname{rank}[\mathbf1^\top;A]+1$。若已知可行串支撑，可先限制列。这里仅断言一般上界，未把单伙伴的二倍界套用到多伙伴。

## 06　多伙伴的正比例保证与复核范围

可以给多伙伴一个依赖菜单的正比例。设 $\Phi q$ 取各联合输入的整块概率，使用最大情境 TV。由有限维 Hoffman 误差界，对固定矩阵有常数 $H_\Phi$，使一切可行联合边缘 $p$ 与一切概率 $q$ 满足

$$\min_{q'\ge0,\ \Phi q'=p,\ \sum q'=1}
  \operatorname{TV}(q,q')\le H_\Phi\|\Phi q-p\|.$$

这里把非负性、归一化与线性等式写成固定左端的有限不等式，$q$ 已满足前两类，右端常数由有限维范数等价吸收。参见 [Hoffman (1952)](https://nvlpubs.nist.gov/nistpubs/jres/049/jresv49n4p263_A1b.pdf)。对最近局域模型的隐藏分布 $q$，右侧残差至多 $D$。换用 $q'$ 并保留各行的条件回答，零质量串上任意补全。每个情境最多变化 $\operatorname{TV}(q,q')$，故 $D_{\mathrm{fix}}\le(1+H_\Phi)D$。第 5 页的同一批行至少保留 $1/(1+H_\Phi)$ 比例，行数下界仍取等。未声称这个比例最优。

### 检索与核查范围

- 用 Exa、alphaXiv 和 GitHub 检索，主题包括 Bell setting cutoff、positive circuits、total variation distance to the local polytope、preserving distance under deletion、optimal games、tight responses、quantum interior、perturbative method、one-sided Bell polytope。沿主要论文回查正文，区分摘要、公开证明候选及带定理编号的原文。没有独立重证被引论文。
- 公开代码还查了 Bell、quantum setting sharpness、Zambrini、cutoff、nonlocality、total variation 及 Lean 组合。未找到直接形式化前稿正距离分类的公开项目。这不涵盖未索引项目或私下手稿。
- 第 5–6 页是引用现有定理加上本文归约的纸笔推论。这里没有声称证明了指定 $\theta>1/C$ 时的一般最优行数，也未把这些推论声称为 Lean 结果。
