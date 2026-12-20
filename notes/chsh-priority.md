# 统一压缩与三人判据的第二次查重

[原定理与 Lean 范围](chsh-operators.md) · [第一次查重](chsh-literature.md) · [平面推广](chsh-plane.md)

## 判断与最小可比命题

本轮没有定位到一篇文献同时覆盖以下量词。共同 Alice 的两输入 A,D 允许任意维自伴压缩，任意接收者各有两列独立标签，保留每个标签的带符号投影和同一个 p=(1+Re⟨Aw,Dw⟩)/2，输出为单个纯两比特态及其他方的标量压缩。再允许各子问题自行选 p，检查三名接收者充要且两名不足。不能据检索阴性断言首创。

尤其需要避免只用“CHSH 圆盘”“两个比特足够”“从两两约束推出联合可行”“用 Helly 降维”概括新意。这些说法都有直接先例或近似先例。任意指标集本身也容易由上确界或紧性处理。

### 共同角度只需要两条最强约束

把各人两列绝对值的上确界记为 uᵢ,vᵢ，空集取 0，总上确界为 U,V。先排除无界或单项超 1。若 U+V≤1，则 p=U/(U+V) 可行（全零任取），甚至同主也满足椭圆，乘积策略足够。若 U+V>1，必有 uᵢ+vⱼ>1。异主则这两人已经失败，因为固定 p 的椭圆推出 uᵢ+vⱼ≤1。

否则可取同主 k 满足 uₖ+vₖ>1。若与 k 的任何一条异主和界失败，仍是两人失败。剩下 U=uₖ、V=vₖ，令 U′,V′ 为去掉 k 后的上确界，含 0。只需检查

    p ∈ I(U,V′) ∩ I(U′,V)，
    I(a,b) = {p∈[0,1] | a²≤p，b²≤1−p，(1−p)a²+p b²≤p(1−p)}。

因为每条异主约束至少一项来自 k 外，故由单调性覆盖。反向由上确界和闭性。a,b≥0 时若 a+b>1 则 I 为空，否则端点为

    (1+a²−b² ± √((1−(a+b)²)(1−(a−b)²)))/2。

这是二次方程求根，端点 0 和 1 处保留个体界。两个闭区间不交时有正间隙，从外侧各选一名充分接近上确界的人就已失败，外侧为零时无需额外的人。由此得到另一种三人证明。普通一维 Helly 直接用于所有有序对只会给出四人，降到三人依赖这一步共同主导者论证。[两两不足的固定例](../LeanSmallProblems/CHSH/Quantum.lean)为 (0.9,0.3)、(0.4,0)、(0,0.1)。这里始终另有 Alice。

## 原文逐项核对

| 文献和定位 | 已有覆盖 | 与本问题的边界 |
| --- | --- | --- |
| [Toner–Verstraete 定理 1 与式 (13)–(14)](https://arxiv.org/pdf/quant-ph/0611001) | 两个 CHSH 总分完整圆盘，取等态的第三方已可分离 | 复制弱侧局域策略即可推任意多个总分，合并两列会丢失需要判定的逐项信息 |
| [Masanes 定理 4](https://arxiv.org/pdf/quant-ph/0512100) | 每方两个二值输入时极点可由纯 N 比特实现 | 结论针对完整分布的极点，每方仍有比特，未给任意标签投影的单对实现 |
| [Kurzyński 等](https://arxiv.org/pdf/1010.2012)、[Woodhead、Acín、Pironio 式 (212)–(213)](https://arxiv.org/pdf/2007.16146) | 反对易平方和及不同接收者 Z、X 相关值的交叉不等式 | 直接覆盖归一化必要条件，反向还需同一态同时覆盖所有标签 |
| [Xu、Schwonnek、Winter 定理 6](https://arxiv.org/pdf/2308.00753) | 只强制图边反对易时，平方期望向量集等于 Lovász theta body。两列异主交叉图为二分图，故团约束足够 | 这是最接近的抽象充分性。它允许任意图表示，未要求每个算符分解成共同 Alice 轴乘以拥有者的局域算符，亦未给一对纠缠及固定 p 的保留 |
| [Zambrini Cruzeiro、Gisin 定理 1、引理 3](https://arxiv.org/pdf/2611.37893) | 将 Alice 一侧的潜在联合分布放入固定维仿射空间，用 Helly 限制另一侧所需设置数 | 两方的局域多面体与面不等式。这里检查的是异主两列的量子投影，可同时有任意多方 |
| [Schleppy、Soljanin 第 15 页、定理 III.2、IV.1–2](https://arxiv.org/pdf/2608.17201) | 逐人猜测游戏中定义去掉一人后裁判与余者解耦的值，并证明两人猜测三条空间正交 Pauli 轴优于此值 | 对线性得分，这一基准与单对分支上确界一致。解耦者以外的各人只有乘积边缘，纯化可给特殊方。其游戏选择概率按基和人分解，三条空间轴与平面三轴不同 |
| [Haapasalo 定理 2](https://arxiv.org/pdf/2207.03226) | 给定两个 POVM 和指定联合 POVM 时存在广播通道的算符判据 | 接收端测量和完整联合测量已指定。本文只给标量目标并优化所有接收测量 |
| [Niu、Griffiths 式 (2.1)、§III–V](https://arxiv.org/pdf/quant-ph/9805073) 与[另一文式 (3.5)–(3.7)](https://arxiv.org/pdf/quant-ph/9810008) | 两个输出比特的可区分度椭球。后文的两组平面半轴 (sin γ,sin δ)、(cos δ,cos γ) 平方正是 (λ,μ)、(1−μ,1−λ) | 直接给出平面逆构造的参数。用 Choi 态取平面输入、吸收转置并优化输出方向就得到相同上限。前文式 (2.1) 把两个输出都设为比特。此次没有找到任意维对易接收者必须同时受同一个 T 支配的陈述 |
| [Sarubi 等 §III、图 3、式 (15)](https://arxiv.org/pdf/2608.08329) | 广播 2→1 随机访问码的分数圆弧，文中说明显式策略与 SDP 上界在数值精度内一致 | 与相位协变克隆相接。制备可优化的通信模型和固定方向的逐项判据有不同量词，不能把这里的证明直接当作该一般模型的上界 |

## 固定 Pauli 串时，哪个平方和判据成立

这条支线有直接的已有结果，不能用来代替原模型的充分性。把图边设为反对易，非边全部对易。令 C 是期望值向量逐坐标任意翻号后取凸包的正象限部分，E 是所有非负权的对角二次上界在正象限的交。

- [Xu 等 v1，第 5 页命题 1、定理 4](https://arxiv.org/pdf/2511.13531v1) 的 BETA 是平方以后向下封闭取凸包。完美图时 BETA=STAB。第 5 页右栏在图 2 后还说 ℏ-perfect 图的翻号凸包由这些椭球决定。按 C=E 的字面理解会遇到下面的 P₄ 障碍。该区别不影响关于 BETA 的定理。
- [McNulty、Facchi、Pascazio 定理 1、推论 1、命题 3、命题 7](https://arxiv.org/pdf/2611.06592) 已把 C 精确识别为 Pauli 兼容区域，给出带符号谱支持函数，并证明 η(P₄)=2/3。路径问题由该文覆盖。[He 定理 1](https://doi.org/10.5281/zenodo.24871057) 的公开索引原文还给出图联结时兼容区域的欧氏合成律，本轮直接下载 Zenodo PDF 返回 403，核对限于检索所见正文。

**可直接推出的分类。** 对有限严格 Pauli 图，C=E 当且仅当无诱导四点路径，亦即 cograph。这也等价于仅用各团内平方和≤1 就精确得到 C。可由上述文献结合标准 cograph 分解推出，公式本身不宜单独主张优先权。

必要性有很短的独立验证。若有诱导路径 A—B—C—D，在四点上都取 1/√2，其余取零。平方向量是两个独立集 {A,C}、{B,D} 指示向量的均值。每个独立集内可取共同本征向量，故通过所有非负权平方上界。但任意翻号后

    (A+B+C+D)² = 4I+2(AC+AD+BD)。

括号中三个自伴对合两两反对易，故范数为 √3。四项和至多 1+√3<2√2。这个较弱界已经排除所给点，精确共同值见上引命题 7。

充分性可直接对 cograph 的不交并与全联结归纳。对非负权，考虑所有翻号加权算符和的最大范数，允许任意非零有限维严格对合表示。单点显然。不交并时两个和对易，上界是两个支持函数相加。先取第一组达正端点的翻号和本征空间，第二组各算符保持此空间，归纳在其中达到第二个正端点。全联结时两个和反对易，平方相加。第一组和的平方的最高本征空间由第二组保持，再在其中对第二组使用归纳，达到两支持函数的平方和开根号。所有权同时反号可交换正负端点。这正是团约束区域的递推，因为最大团平方和在不交并时取最大、在全联结时相加。支持函数相等给出结论。这里用到了非边对易，原 CHSH 模型允许接收者自己选择测量，旁观者使用标量时同主的两个乘积算符甚至也可反对易。

## 检索范围和局限

用 Exa、alphaXiv、arXiv 原文、GitHub 代码检索交叉检查。检索词包括 CHSH monogamy、two dichotomic observables、many Bobs、star network、Helly Bell locality、one-at-a-time guessing、super bipartite advantage、phase covariant cloning、optimal copying distinguishability、broadcast QRAC、planar steering、trine、frustration graph、joint numerical range、cograph、Pauli compatibility。通过 Niu–Griffiths 与 McNulty 两条文献线复查不同术语。GitHub 的 CHSH + Helly、monogamy、Pauli + anticommutation + clique 和 phase covariant cloning 配合 language:Lean 检索，找到[局域多面体相关代码](https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME/blob/af759668110289481568d925188b1db4cf1ef001/FrontierLean/AIRR/YM_ARR-2026-1X82H8DY11914SK5__AllChshPolytopes.lean)等，未定位到完全匹配的形式化。没有验证外部仓库。检索未穷尽未索引预印本、各语种或全部引文网络。平面推广是查重中形成的推导，尤其需要后续独立复核。

## 第三次核对，闭直角、互补矩阵与高维障碍

本轮聚焦[闭直角等价判据和新增形式化](chsh-sector.md)。除前表外，再按“一个方向一个标量”“同一人可以有多个不对易测量”“输出维数自由”“所有标签分配”核对。没有定位到公共矩阵必要性加三比特充分性、四标签最优规模或普遍两两判据与闭直角等价的完整先例。对任意维自旋推广只做了初筛，不能作优先权认证。

| 相关工作 | 与本项目的交集和差别 |
| --- | --- |
| [Yoshino 等定理 1.3](https://arxiv.org/pdf/2609.38836)、[Andrejic 与 Kunjwal §III、§V](https://arxiv.org/pdf/2003.00785) | 联合可测性及 Specker 结构有直接先例。前者平面无偏二值 POVM 的充要条件为 ±Bloch 向量凸包周长≤4。给完整向量比只给一个投影更强。这里还允许一人有多个不对易测量 |
| [Karthik 等](https://arxiv.org/pdf/1610.04540v4) | 赤道测量的导引不等式和相容性、单系统顺序测量的相关。未见按所有者分组的逐标签实现条件 |
| [Pepper 等摘要与图 1](https://arxiv.org/pdf/2308.02296) | 已用单对纠缠做可扩展的多方导引。其操作目标为构造导引网络。这里要求保留任意输入策略给定的全部目标，并限制旁观者只用标量 |
| [Sarubi 等定理 1 与式 (68)](https://arxiv.org/pdf/2606.28632) | 无接收端输入的制备广播情形有经典模拟，制备端受维数限制。不能直接对每人有多个设置的模型应用 |
| [Ćwikliński 与 Studziński 摘要](https://arxiv.org/pdf/2609.22047) | 维数 d≥3 的正交群轨道上两个输出平均单份保真度的完整区域。这里 d 表示实方向空间维数时，目标和输出空间均与该克隆优化不同 |
| [Zhou 定理 1–2、补充材料 §S2–S3](https://arxiv.org/pdf/2612.28187) | 允许广泛输入集的公共概率补全和空间张量积模型，另分析正交方向的特定导引阈值。一般补全判据不能直接给出小矩阵、两两检查规模及单对压缩 |
| [qubit-cloning-lean 的 Challenge.lean](https://github.com/JD-Jones-ASES/qubit-cloning-lean/blob/f619a52e67849f80205127e3ba7877f7f7658e50/Challenge.lean) | 已有 1→2 比特通用克隆的 Lean 陈述，读到的目标是 Kraus 通道、平均保真度及其最优性。没有把该仓库当作逐方向投影的形式化，也未在本地验证它 |

新增检索包括 Exa、alphaXiv 的 acute/quadrant coplanar pairwise compatibility、Bloch projection、distinguishability complementary output、optimal copying great circle、one-at-a-time guessing、steering single pair、prepare and broadcast、Clifford anticommutation monogamy、Specker arbitrary directions。GitHub 组合 monogamy + Helly、planar + qubit + monogamy、cloning + Bloch + Pauli、CHSH + quantum + pairwise，均限制 language:Lean。没有把关键词未命中当作不存在证明。最需保留的先例仍是 Niu–Griffiths 的互补半轴、Schleppy–Soljanin 的单对资源分离问题及既有联合可测性理论。
