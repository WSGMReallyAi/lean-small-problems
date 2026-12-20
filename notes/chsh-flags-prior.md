# 可见标志、最坏 TV 与带噪预测的公开研究核查

**核查对象**　[可见标志稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/6e188b14e1173f28360130dedc0366a817999d24/notes/chsh-flags.pdf) · [双设置稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/6e188b14e1173f28360130dedc0366a817999d24/notes/chsh-pathbound.pdf) · [上次共享随机性查重](https://github.com/WSGMReallyAi/lean-small-problems/blob/6e188b14e1173f28360130dedc0366a817999d24/notes/chsh-shared-prior.md)

## 01　先划清哪些结论可以引用

**最接近的公开项目是 Bell 设置数截断。** Cruzeiro 和 Gisin 的问题已经吸引了多组公开解答，包括 Lean 代码。它们能给我们的最小截断数提供量子下界。对保留正的最优距离，原定理的上界还差一步。第 3 页给出可直接使用的定量推论。

**最需要调整归属的是测量预测。** 二元测量的欧氏球兼容界、反交换实例和固定 Clifford 编码的最优价格均有先例。建议把研究贡献落在旧题约束、同一个源的联合实现、有限词长证书与整表 TV 的关系上。第 5 页给出从二次母测量得到的不同答案数公式。

### 三个比较口径

- **逐表距离** $D(P)=\min_{Q\in L}\max_{i,y}\tfrac12\|P_{iy}-Q_{iy}\|_1$。一次选择整张局域表 $Q$，各输入共用隐藏分布。Alice 只有一个可见标志时，三种共享随机性模拟规则在这里都给出局域集 $L$。
- **通过源的最坏距离** $E(S)=\sup_{\sigma\text{ 通过 } S}D(P_\sigma)$。额外报告与观测输入分开，每一道旧题用一个报告同时满足该行的无条件成功率下界。
- **最坏预测价格** $\gamma_S(w)=\inf_{\sigma\text{ 通过 } S}\max_F\sum_i w_i c_i^\sigma(F)$。新报告 $F$ 在该源允许的伙伴代数中选择。固定源的解、对所有通过源的保证和构造一个取等源是三项不同任务。

### 核查结论

已查到同一距离定义、同一零误差判据、设置数截断及量子下界、测量后信息猜测和兼容性工具。**在下列资料范围内，尚未定位到同时给出可见标志逐表区间公式、量子表所需的 $r+1$ 个设置和带旧题约束的二分支闭式最坏值的文献。** 该判断不构成优先权证明。

本报告第 3、5 页标为“推导”的结果由本项目在核查时整理，未经独立同行复核或 Lean 验证。正文中的页码按本报告 PDF 排版。

## 02　同一道公开问题及其 Lean 项目

把文献中的 Alice 对应到本项目的**伙伴**，其测量输入数为 $X$，每个输入有 $A$ 个答案。文献中的 Bob 对应到**旁观者**。本项目的可见标志另记为 $a$，这里先取常数。令

$$K=A^X-X(A-1).$$

[Zambrini Cruzeiro 与 Gisin，定理 1、式 (15)、§§3–4、11](https://arxiv.org/abs/2611.37893v1) 证明，任意无信号表只要每个至多 $K$ 个旁观设置的限制都局域，整表就局域。他们在无信号类证明了必要性，并提出量子类能否达到同一截点。仓库此前在不同问题中引用过原文，此处重点是量子后续和距离推论。

### 公开解答的证据层次

**Zixuan He** 的[公开稿，定理 1](https://zenodo.org/records/24766538) 声明所有 $X,A,B\ge2$ 都存在有限维量子表，恰需全部 $K$ 个旁观设置，甚至各联合概率都可严格为正。构造先找违反指定面的量子点，再与面内局域点混合。核到了论文中的定理和构造说明。

**Jad Nasser** 的[论文与补充包](https://zenodo.org/records/25050734) 也给出全参数构造、一个具体五设置见证和 BellCutoff/Universal.lean。核到了稿件和 Zenodo 文件清单。下载补充压缩包时 Zenodo 返回 403，未读该压缩包内的 Lean 代码。

**Jaime Nistal** 的 [Conjecture Lab 固定版](https://github.com/n1stal/conjecture-lab/blob/eb7f1020635b1a00a308cf35d8c1ec24d97e2e4b/PalomarPackages/QuantumSettingSharpness/Solution.lean) 公开了 SettingSharp.palomar_main_result。已读声明和[实量子模型定义](https://github.com/n1stal/conjecture-lab/blob/af10cc2a189bec8624fc78208b017848ad4a829f/research/quantum-setting-sharpness/lean/SettingPhysical.lean)。前者明确要求**同一张表**非局域且每个真子集都局域。两条链接分别指移植版声明和研究目录中的模型。

**riderdecade** 的 [Results.lean](https://github.com/riderdecade/bell-setting-bound/blob/6e334b2c6d016bc360947e4506cc6e14230debd8/BellSettingBound/Results.lean) 与 [QuantumBellModel.lean](https://github.com/riderdecade/bell-setting-bound/blob/6e334b2c6d016bc360947e4506cc6e14230debd8/BellSettingBound/QuantumBellModel.lean) 给出另一套形式化。已读主定理和定义。IsQuantum 使用有限维复矩阵、密度矩阵与局部 POVM，LocalOn 用同一组非负归一权重覆盖保留的所有输入。各删除情形可以更换权重。

这些工作围绕[同一个公开问题](https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound)。另有 [PhantasticUniverse](https://github.com/PhantasticUniverse/formal-research/tree/fb02f9263255822527fe6db945a3c6e1c0d3b799/physics/sharp-quantum-bell-setting-bound) 和 [AlexDevFlow](https://github.com/AlexDevFlow/open-problems/tree/c3b743c4379fdfca04a5266c1566980afa06faa4/bell-sharp) 的项目说明。未在本机重编这些外部工程，也未据项目数量推断彼此独立。

## 03　把公开截断结果用于正误差

### 可直接得到的逐表下界

设 $N$ 为保证每张有限量子表能选出至多 $N$ 个旁观设置、精确保留其最优 TV 的最小统一上限。假定独立 Alice，无额外限制，旁观输入数可增长，答案数固定为任意 $B\ge2$。由上页量子例子和我们已有的单纯形截断，

$$ A^X-X(A-1)\ \le N\le A^X. $$

左边因完整局域集紧，非局域表的距离严格为正，删掉任一设置后为零。右边用隐藏伙伴赋值单纯形上的 Helly 定理。三个二元输入给出 $5\le N\le8$。此处保留一张指定表的距离，若允许另选一张表达到同一个最坏值，下界不能直接移植。

### 本次推导　较小设置数下的近似保证

允许每个伙伴输入有不同答案数 $d_y$，记 $Z=\prod_y d_y$，$K'=Z-\sum_y(d_y-1)$。对有限无信号表，令 $D_{\mathrm{fix}}$ 是要求模拟器逐个保持伙伴边缘的版本。共同隐藏分布由 $Z$ 个赋值概率组成，固定归一化及单点边缘后仿射维数至多 $K'-1$。独立性可由全基准赋值及每次只换一项的赋值见证。

给定容差，每个旁观输入对隐藏分布施加紧凸条件。Helly 给出某个大小至多 $K'$ 的子集 $J$ 精确保留 $D_{\mathrm{fix}}$。固定输入列表有限，因此可取子集最优值最大的一个。又有

$$D(P)\le D_{\mathrm{fix}}(P)\le 2D(P).$$

取一个最优局域表。每个伙伴输入的模拟边缘与目标边缘的 TV 至多 $D(P)$。在伙伴本地按该输入作最大耦合后处理，将模拟边缘精确改成目标边缘。每个情境改变的概率至多 $D(P)$，仍为局域表。三角不等式即得上界。用同一论证于 $J$ 上，有

$$\boxed{\quad \tfrac12 D(P)\le D(P|_J)\le D(P),\qquad |J|\le K'.\quad}$$

例如，伙伴有三个二元输入时，五个旁观设置保证至少保留一半距离。若要求保留任何固定的正比例，前页量子例子又排除了四个设置，所以这个近似目标下五个设置恰好最少。

### 可见标志的扩展

若强制保持每个 $(a,v_y)$ 联合边缘，按 $r$ 个标志分别固定质量和边缘，仿射维数至多 $r(K'-1)$。故受限距离只需 $r(K'-1)+1$ 个设置。对两个二元伙伴输入，$K'=2$，正好得到 $r+1$。这解释了维数来源。**要把它变成原始 TV 的精确等号，仍需证明固定边缘没有损失。** 本项目双二元区间裁剪恰好保持这些边缘。一般情形不能单凭维数推断等号。

## 04　哪些 TV 和博弈结论已存在

### 指标本身和两个二元输入

[Amaral 与 Terra Cunha，定义 12、式 (24)](https://arxiv.org/abs/1709.04812) 定义了 $D_{\max}$。对全部情境概率分布取最大等于选择一个最坏情境。将每个情境的距离选为 TV，非情境集取 Bell 局域集，便是这里的逐表指标。应直接引用这一定义。

[Brito、Amaral 与 Chaves，式 (7)、(23)–(25)](https://arxiv.org/abs/1709.04260) 主要计算均匀输入平均 TV，包括 CHSH 解析式和 CGLMP 的固定违背量问题。平均距离给最坏输入距离的下界。其文也讨论改变输入分布。固定均匀分布时不能直接把其一般值与最坏输入值相等同。[Bierhorst，式 (18)](https://arxiv.org/abs/1511.04127) 对四个输入对的 TV 求和，引用时需换算因子。

[Pironio，All CHSH polytopes，定理 1](https://arxiv.org/abs/1402.6914) 已证明一侧只有两个二元测量、另一侧任意有限设置和答案时，所有非平凡面均为 CHSH 型。故我们无标志区间判据的零误差部分有直接先例。正误差还需给出同时适用于所有输入的匹配近似。

### 对后续推导有直接约束的工作

[Araújo、Hirsch 与 Quintino，定理 1–2、式 (30)](https://arxiv.org/abs/2005.13418) 将 Bell 泛函化为概率计分博弈，用线性规划优化指定泛函的间隙。这可用于检查 TV 下界的计分范围。一个给定博弈能否达到最优距离仍要证明。

[Faleiro 等，定理 2](https://arxiv.org/abs/2610.06799) 及[配套代码](https://github.com/FlavienHirsch/Nonlocal-games-vs-Bell-inequalities-) 给出重要限制。在若干规格中，包括双方各四个二元输入，有非局域量子表不违反任何确定性胜负谓词博弈。一般理论必须允许 $[0,1]$ 中间分数，或证明所研究的特殊场景可简化。我们对标志模型的平衡计分恰好使用了 $3/4$ 的空闲分数。

[Wang，§2.2](https://arxiv.org/abs/2605.25516) 的博弈分离论证也使用 TV 和极小极大，但被比较的集合来自给定关联的兼容扩张。它不能直接替换局域多面体。[Schleppy 与 Soljanin，定义 5、定理 IV.1](https://arxiv.org/abs/2608.17201) 的三 Pauli 轴 $5/6$ 是一次抽一人猜测的游戏值，不能当作完整概率表误差。


## 05　带噪预测已有工具和不同答案数推论

[Bluhm 与 Nechita，定理 5.7、7.7、8.8](https://arxiv.org/abs/1807.01508) 给出二元测量兼容区域与矩阵菱形的对应以及欧氏球界。选出各项最好的伙伴猜测，按系数 $s_i\ge0,\sum_i s_i^2\le1$ 混入公平猜测，即可共同测量。令 $R_i$ 为各列最高要求的非负优势，沿 $w_iR_i$ 选方向，得到 $2\gamma_S(w)-\sum_i w_i\ge\|wR\|_2$。这是已有兼容性定理的直接应用。下述显式平方构造还能直接用于任意维可调用代数。

[Gopal 与 Wehner，式 (8)–(13)、引理 III.2](https://arxiv.org/abs/1003.0716) 的 Clifford 编码允许任意先验设置权重和反向的两根向量。对正交方向乘 $R_i$，带符号加权和范数恒为 $\|wR\|_2$，这已给出对应固定编码的最优价格。[Carmeli、Heinosaari 与 Toigo，命题 1、定理 2](https://arxiv.org/abs/1804.09693) 解释了将所有猜测组成一个元组及化为普通态判别。其[推广，定理 1](https://arxiv.org/abs/2107.11873) 允许更一般得分。

### 本次推导　不同答案数和权重的共同报告

[Designolle，§IV.A、式 (16)–(20)](https://arxiv.org/abs/2509.10381) 用投影和的平移平方构造母测量。下面将平方中的系数逐项分开。令第 $i$ 列有 $d_i\ge2$ 个答案，$P^i_j$ 是其猜测投影，成功率至少为 $r_i\ge1/d_i$。一般 POVM 先在不同辅助寄存器上扩张，最后压回初态。令 $z_i$ 独立均匀，$Y_i=d_iP^i_{z_i}-I$。对非负系数取

$$ H_z=aI+\sum_i b_iY_i,\qquad N=a^2+\sum_i(d_i-1)b_i^2>0,\qquad
 F_z=\frac{H_z^2}{N\prod_i d_i}. $$

因 $\mathbb E Y_i=0$ 且 $Y_i^2=(d_i-2)Y_i+(d_i-1)I$，有 $\mathbb E H_z^2=NI$。固定 $z_i$ 再平均，其余交叉项消失，第 $i$ 个边缘恰为 $s_i P^i_j+(1-s_i)I/d_i$，其中 $s_i=(2ab_i+(d_i-2)b_i^2)/N$。由 $(a-b_i)^2\ge0$ 知 $s_i\le1$。无需不同测量对易。

写 $u_i=w_i(r_i-1/d_i)$，以 $a,\sqrt{d_i-1}\,b_i$ 为变量，得

$$\gamma_S(w)\ \ge\ \sum_i w_i/d_i+\lambda_{\max}(M),\qquad
 M_{0i}=\frac{u_i}{\sqrt{d_i-1}},\quad M_{ii}=\frac{(d_i-2)u_i}{d_i-1}.$$

$M$ 对称，其他项为零。其 Rayleigh 商可取非负向量，原因是逐项取绝对值只会增加或保持分子，分母不变。此处 $r_i$ 须是所有通过源均能单独达到的列保证。全二元时恢复上面的欧氏界，等答案、等 $u_i$ 时恢复文献的二次构造。一般情况只给下界。若各 $d_i=d$ 且各列同权、同优势，$n$ 列的共同保留比例为 $(d-2+\sqrt{d^2+4(n-1)(d-1)})/(2n(d-1))$，可与原文式 (20) 交叉核对。

## 06　改稿与复核清单

### 直接引用的内容

1. 逐表最坏情境 TV 的定义引用 Amaral 与 Terra Cunha。双二元零距离的面分类引用 Pironio。CHSH 与 CGLMP 数值比较注明平均或最大以及归一化。
2. 隐藏赋值、固定边缘与 Helly 截断引用 Cruzeiro 与 Gisin。量子下界注明 He、Nasser 和公开 Lean 项目的对应命题。区分逐表距离、非局域检测和约束类最坏值。
3. 二元兼容欧氏球、Clifford 编码价格和二次母测量分别引用 Bluhm–Nechita、Gopal–Wehner 和 Designolle。一般多答案可继续参照 [Matrix Jewel，定理 5.5](https://arxiv.org/abs/1809.04514)。[McNulty、Facchi 与 Pascazio，定理 1、推论 1](https://arxiv.org/abs/2611.06592) 处理固定 Pauli 族的反对易图，图的对象与我们的旧题冲突图不同。

### 留给独立复核的候选贡献

- 可见标志下的精确区间距离，包括允许模拟器改变标志概率时的下界，及恰好需要 $r+1$ 个设置的量子构造。
- 二元标志、每对单独同要求旧题的最坏 TV 与最优分支概率。需要核对同一个源怎样通过全部旧题，不能只看每个条件分支。
- 任意双二元源的平方优势凸性、特定旧题量词下的价格取等、截断矩层级的有效程度。**母测量的多项式次数和旧题矩层级的词长应分别核对。**

### 检索范围和限制

按项目名、Lean 命名空间和数学内容检索了 Exa、alphaXiv、GitHub 与 Zenodo 公开材料，回查了仓库中的既有文献笔记。检索词包括 “visible flags and prediction”、 “single-receiver compression”、 “CHSH.Quantum.Shared”、 “sharp-quantum-bell-setting-bound”、 “contextuality distance D-max”、 “post-measurement information”、 “matrix diamond”、 “universal parent measurement”。按项目名和命名空间未定位到仓库外相同完整实现。以公开问题标识检索则能找到多组同题代码。

本报告核对了所列论文中的陈述和部分证明，以及明确列出的外部 Lean 定义和主定理。没有逐行验证全部外部证明，没有运行外部代码、枚举或 SDP。不同版本的定理编号可能变化。本文是文献定位及数学比较，不是学术优先权或正确性认证。
