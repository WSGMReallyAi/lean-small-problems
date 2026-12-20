# 交接（2026-12-03 起，12-08 更新；写给下一个会话）

先读本文件，再按需读其他笔记。`notes/handoff-open-math-agents.md` 已作废，只作历史记录。

Codex 接手后，仓库说明集中在 [`AGENTS.md`](../AGENTS.md)，`CLAUDE.md` 引用该文件。邮件草稿和邮件所需链接改用仓库外的纯文本附件交付，勿直接贴进对话，交付前按 AGENTS.md 检查不可见字符。给论文作者的中英文邮件模板按实际参与情况填写 Claude Code 或 OpenAI Codex。有实质进展的任务结束前更新本笔记，随对应改动提交并推送到 `main`。只有笔记更新时单独提交。

科研任务的[启动与同步](../AGENTS.md#开始或恢复科研任务)、[工具与离线检索](../AGENTS.md#云端科研工具)已集中到仓库 AGENTS.md。已验证环境激活、版本查询与 leanref 定向检索。以下为此前的 MCP 使用记录。曾通过 `lmcp -` 持续会话使用诊断、目标查看和公理验证。

## 多变量问题的研究顺序

已在研究目标前加入[总原则](../AGENTS.md#总原则)。取得局部结果后主动考察能否消除额外假设、继续推广。区分当前方法的局限与已证明的不可能性，遇到本质约束时争取刻画可行条件。

[多变量研究方法](../AGENTS.md#多变量问题的研究顺序)分开说明目标、范围和方法。数学结构统一研究规律，数学取值统一分别研究可能性与实现。范围区分单变量、固定多个、任意有限多个和无限多个变量。已用总量分配和有限支撑序列说明三个方向及有限到无限的区别。四条研究路线可交替使用。

[四条研究路线](../AGENTS.md#四条可交替使用的研究路线)均可先证存在、先找构造或同时推进。区分单个构造的覆盖范围与完整可行域，未覆盖时考察改进构造、另找构造或证明不可实现。

每轮采用这一方法汇报成果时，在对话中贴出[各个变量的最新进展](../AGENTS.md#各个变量的最新进展)表，逐项说明覆盖范围与证明状态，另列同时指定各变量的进度和原问题仍缺的步骤。

## 跨学科选题

[带符号的图同态多项式](hom-profile.md) 对照 OpenAI、Anthropic 的 VP 与 VNP 分离、Wang 及 Alderliefste 新稿。排除特征零单图及正系数已有结果，转向 DPS §4 线性体积问题。用秩一代入按两侧度数分组，组内系数成正有理比例、每侧不同度数种数有固定幂次余量时，纸笔得到电路、分支程序和公式的宽度判据，依赖 OpenAI 小图下界。HomProfile 六个恒等式全仓构建通过，仅标准三公理，MCP 诊断及 profile、recover 核验通过。未重编外库，未枚举。[任意系数与局部子式](hom-local.md) 已将同组异号纳入。先最小化收缩数，再以候选图最大阶分离非零系数。每侧有固定比例余量时得到公式判据，电路及分支程序还要局部见证。复数域另得压缩长链及统一挂叶推广。复杂度归约仍是纸笔。HomIsolation、HomChannels、HomLeaves 验证非零系数、路径传递和由单变量幂和推出混合幂和，全仓构建和 Lean MCP 抽查通过，10 项只用标准公理。未枚举。[不规则树枝与稀疏幂和](hom-sparse.md)用少量位置测试和距离指数覆盖连通有界度图中可压缩长链上的任意有界总大小树枝。极不平衡时在大侧用偏导与幂和筛选，纸笔得到特征零、项数多项式、总体积至多 n 时简单图的完整公式判据，推广至重数 O(n^(1−ρ))。HomWords、HomMoments 证明 4 条组合引理，全仓构建及 MCP 抽查通过，仅标准公理，未枚举。[最大匹配与带平移幂和](hom-pins.md)用混合偏导固定匹配端点，纸笔给出最大匹配数 k 时 O((1+k log n+log T)²) 阶的线性无关性（T 项，边数多项式）。体积至多 n+O(n^α)、α<1/2 时的公式判据现允许任意重数，另两行仍需局部模型或小匹配。[连通装饰与双轨梯子](hom-blocks.md)用单位根检查块连通，按桥及团分隔确定块序列，覆盖了挂四边形例子。第 6 节用未标记副本和带平移幂和去掉竞争项连通性要求，若见证只在不连通项中出现，另给余图有标签余量时的充分条件。HomSieve 在显式 Blocks 前提下证明递归筛选，HomPorts 验证单位根、分隔嵌套及唯一性。五项只用标准公理，构建和 Lean MCP 抽查通过。短插值、图编码及下界归约仍为纸笔。未枚举，待独立复核、人工核对和查重。[逐方向幂和](hom-rays.md)发现通用平方对数行数界由初等对称式达到。逐方向筛选配合最大匹配增广路、最低次数及指定标签，使多项式项数的小匹配判据推进至 k=O(n^(1−η))。体积至多 n+o(n/log² n) 的公式判据允许任意匹配数，另两行的局部模型门槛放宽到任意固定 β<1。k=O(log n) 时下界允许 log T=o(√n)，而 K_(n+1,r) 的单侧分拆给出 exp(Θ(√n)) 项内部线性无关、输出为星图的例子。HomRays 在 Blocks 前提下实现两参数行及预算，HomAugment 验证增广路和度数，HomNewton 验证递推到星图。七项仅标准公理，全仓构建及 Lean MCP 抽查通过。短插值、完整图归约、分拆合并仍为纸笔，未枚举，待独立复核和查重。[加法代入](hom-additive.md)把平方对数筛选推广到同次数的线性无关齐次多项式。由此小匹配要求可放到每个连通分量上，删去常数个点后块的带挂点边数及目标度数种数有固定幂次余量的见证项也足够。由 DPS 8.7 给出近 n 时树宽达到固定正幂的推论。[多轨切口](hom-strip.md)用规则短段、两色距离和两轮少量位置测试处理非团分隔及普通块内部跳边。支持图含体积 Cn、匹配数线性的例子。HomSieve.additive 在 Family 前提下证明递归，原 sparse 接口不变。HomStrip 和 HomOrient 验证七条切口及顺序引理。全仓构建、九条公理检查及 MCP 抽查通过，仅标准公理。短插值、图建模和整体复杂度归约仍为纸笔。未枚举，待独立复核与查重。[有界度树与低圈秩](hom-forest.md)取后代过半主链，用有序张量的乘积预算和无序偏导相消的支持下界，得到任意有界度树的次线性检验。2 核按槽编号，稀疏位置筛选加凹性控制挂树总费用。按分量度数记录过滤后，一张目标图每个分量有 O(n) 点、度数有统一常数上界、圈秩 O(n^(1−η)) 即可对任意竞争项分离。纸笔给出三行宽度推论。HomForest 和 HomBudget 六条仅标准公理，全仓和 MCP 抽查通过，图编码和完整归约未形式化。未做枚举、独立复核或优先权确认。[线性圈秩的局部识别](hom-orbit.md)以重叠记录加权张量检验、完整前缀删除下界容许任意有限局部对称群，用闭游走最低同色次数恢复有限球。固定同邻点合并规则及短圈类上界后，若关联图圈秩有固定幂次余量，纸笔得三行分类，包含线性圈秩三正则无割点例子。须对支持统一适用，或另加该行宽度有界的项。第 11 节在较小闭游走计数值的种数有界于小幂次时给出连通单目标分离。HomProjection、HomOrbit 八条仅标准公理，全仓及 MCP 抽查通过。图编码、递归与归约仍为纸笔。未枚举、未独立复核、未确认优先权。[多变量视图与全局割](hom-views.md) 对局部报告用 Hall 上集条件，按真类型直方图的低次联合插值消去潜在误报的不合格项。先取全图报告再用分量标记，允许不连通目标。双层四圈改接例中，总数插值需线性次，联合只需二次。穿过目标的共线例仍需线性次，但两例都能用平衡桥直接分离。多色分割还排除含线性大小统一扩展子图的竞争项。HomViews 七条仅标准公理，全仓通过，MCP 诊断与四条抽查通过。图实现与复杂度归约仍为纸笔，未枚举、未独立复核或确认优先权。[整数流与分块唯一性](hom-flow.md) 对无割点商图用块内模流和一条块外路保护端口，固定一条跨边后分块唯一。商图自同构数计入预算。符合条件的连通目标对任意竞争项分离，含无桥且四圈类无界的线性圈秩例。另用有限差分在张成集上检测大分量系数。该版的不连通推广要求逐组非零，已由下一份笔记放宽。HomFlow、HomPackets 十九条仅标准公理，全仓构建和 MCP 诊断及七条抽查通过。图编码、混合递归和下界仍为纸笔。未枚举、未独立复核或确认优先权。

[问题 C 第八份笔记](hom-routing.md) 先固定大分量矩阵，再从非零词中选择少量小分量记录，用三块直和的指定次数分离，只需一个词系数非零。已按顶点数处理线性体积和多项式重边。对目标大分量用不同阶数与零总权检验，费用按实例相加。第 10 节另给出固定系数下最小非零阶数的双向界。纸笔将有固定幂次余量的整图线性无关性归约到连通版，未宣称原始复杂度分类与此等价。HomRouting 与 HomSlots 十九条、全仓构建通过，仅标准三公理。MCP 两文件诊断和八条核验成功，退出时有 Python 异步清理警告。图实现、前置插值、复杂度归约仍属纸笔，未枚举、未重编外库、未独立复核及查重。一般 Cn 开放，下一步可集中研究连通图，尤其是弱端口连通性、大商图对称群或没有便宜分块的情形。

[k 偶数博弈](even-game.md) 的 EvenGame.initial 已证放宽间隔模型下 2k−3 轮，另证局部威胁的计数不等式。全仓构建及 Lean MCP 抽查通过，11 项仅标准公理。原博弈翻译及 k ≥ 4 时后手至少能答 2k−1 轮的加强为纸笔，待独立复核和人工核对。用户同意本轮 k=4 在至多 40 个连续偶数及相邻奇数、3000 万局面内搜索及复核，实际不到 1100 万。未找到初态必胜策略。脚本列出权重至多 5 的局部最小威胁。下一步可形式化受控区间的应答引理，或分析总权重超出 2k−4 后的防守。此博弈不能直接代替 balance game。后续评估见 §5，若后手能守住 k=4 就能守住所有更大的 k。补了固定回合有限化的纸笔推导。用户已要求暂停 B。

[概率自动复杂度及可计算性选题](gill.md) 已在 Gill、GillGap、GillBound 证明 Gill 问题 1.4 的固定正间隔无界性，pumping 对有上下文的两段重复字母给出定量下界，exact_unbounded 用最小状态数。原表至少二元时 alphabet_independent、transfer 和 separation 分别处理零间隔、一般折半和 ab 的 1/2 分界。作者主页稿有一元例外，不能称完整解决 arXiv 猜想 4.15。全仓构建通过（已有 Erdos677 警告），24 项标准三公理，Lean MCP 诊断与抽查通过。未枚举，待独立复核、人工核对和深入查重。[aⁿbⁿ 增长率](gill-growth.md) 已得固定正间隔下 Θδ((log n)²/log log n)。GillPeriod、GillLandau、GillMod 分别证明有限时间近似周期、两段换长下界、互素模数上界。GillLower、GillUpper 和 GillGrowth 已用切比雪夫估计完成全部渐近换算，主定理 Gill.two_runs_theta。全仓构建和 Lean MCP 三项诊断及验证通过，另在空输出目录重编 9 个 Gill 模块，报告相同。scripts/gill/Check.lean 检查严格间隔和最小性，10 项仅标准三公理。已自行核对原稿与有限时间下界。[英文四页说明](gill-two-runs.pdf) 及同名 .tex 已备，链接固定到 7afdece，尚未联系作者。已另备[六页独立审稿版](gill-review.pdf)与同名 .tex，附 14 个公式编号、逐项审稿问题及 Lean 对照。确认九个模块与 7afdece 一致，重新构建 GillGrowth 并运行 Check.lean 通过，十项仅标准公理。用户转交独立 AI 对 7720fa0 六页稿的首轮审阅，未发现内部数学错误，未检查源码、Gill 原文或优先权。已在另行检出的 7afdece 上复编并增加 SourceAudit.lean，将矩阵乘积、有限竞争集最小值、状态最小值与原定理对应，十加九项仅标准公理。[第二轮材料](gill-review2.txt)已获独立 AI 静态核验，未见实质性问题，未独立重跑。见[单版本复现及命题 4.8](gill-audit.md)。已补 two_runs_uniform 和 gill_uniform，常数和阈值统一于字母表。GillSmallGap 修复非空串证明，给出该机器的精确分差，等长时 0≤δ<1/(64n²) 恰两状态。十个模块从空输出复编，四脚本 34 项仅标准三公理，Alphabet 单列猜想 4.15，尚未独立复核增补证明。[变化间隔第三版](gill-shrinking-v3.pdf)及[复现说明](gill-growth.md#第三版与-lean-复现)已完成。Gill.Variable.two_runs_uniform 对任意 0<δ₀<1 统一覆盖 0≤δ≤δ₀、n≥1 和不同字母，尺度为 n√δ。bounded_iff 给出 n²δ 有界判据。GillReview.gill_variable 还原 Gill 双重最小值。Gill.Power.common_period 得到 16386k⁷d/(t+1) 幂差界。上界改用两状态偏移恒等式和局部模数测试。全仓构建通过（仅原有 Erdos677 警告），20 个 Gill 模块从空输出复编，7 脚本 61 项仅标准三公理。未枚举。A+ 待独立审查及人工核对，勿把 A 的两轮审阅算入。[文献核查](gill-prior-art.md)与[英文稿](gill-variable-paper.pdf)已完成。未见同一完整结论，未确认首创，公开引文链有缺口。已纠正第三版的一般零间隔仍开放说法，Kjos-Hanssen 定理 1.2 给出三状态上界。区分 Ritt 型估计、条件周期覆盖及一元遍历类周期。[加强与复现](gill-growth.md#最优分差与幂差加强)已在 914d338 核验。幂差常数 1794 蕴含 8193，解析捷径 897 仅纸笔。GillOptimal 证明固定 k≥2 的最大分差可取到且为 Θₖ(n⁻²)，SourceAudit 按 §6.2 复述。21 模块复编、8 脚本 74 项仅标准三公理。十页英文稿固定到 914d338，作者栏空白，保留 AI 说明，未投稿。已更新 Zenodo 元数据，待发布新版本。给 Gill 的邮件已由用户发出。待独立审稿及人工核对。另核了 VP 与 VNP 分离的 Lean 陈述及可复用的 Hamilton 圈下界，本次未依赖该库。

[理论物理选题与旋转黑洞热响应](rotating-heat.md) 已在 RotatingHeat 从质量公式证明 Kerr–Newman 和 Kerr–Sen 的完整归一化区域、成对等电荷 STU 的符号判据与逐温度最优自旋修正。2610.35264 式 (7) 的直接旋转外推失败，原文讨论静态情形。2207.08833 已含关联质量界的 Kerr 反例。Lean MCP 诊断和主定理验证通过，全仓构建通过（保留原 Erdős #677 警告），24 项仅标准三公理，未枚举。待独立复核、人工核对和深入查重。三等电荷情形已纳入下述四电荷结果。另两题 Myers–Perry 下界和涨落定理同时取等只做了纸笔分析。

[独立电荷与完整取值区域](many-charge-heat.md) 已在 ManyChargeHeat、ChargeThermodynamics、ChargeEnvelope、ChargeStatic 完成。任意有限 n≥2 静态 U(1)ⁿ 的正温区间为 [Lₙ(z),1]，四个独立非负 boost 的旋转 STU 为 [L₄(z),H(z)]。任意 n 等权旋转模型已证 [Lₙ(z),H(z)]，尚无任意 n 旋转时空的证明。0<z<1 时下界随 n 严格下降，另证零温代数边界。全仓构建通过（原 Erdős #677 警告保留），66 项仅标准三公理，Lean MCP 诊断与主定理抽查通过。未枚举，待物理换元、文献优先权和独立复核。

[多电荷一阶慢旋转与加权静态区间](slow-rotation.md) 已在 SlowRotation、RotationSystem、SparseRotation、WeightedStatic 完成约化系统唯一性和角速度比较。无轴子理论下，等权 n 个场中 0<s<n 个等大非零电荷与上轮预测一阶吻合当且仅当 4s=n。非零权重和至多 1/4 且非零电荷大小不全相同时严格偏低。n≥5 时全正互异电荷的偏差覆盖零附近开区间，Lean 明列连续性及边界假设。场方程约化、一般一阶存在性和参数连续性为纸笔推导。未求有限旋转，结论不外推至含轴子 STU。任意正实权重静态区间已证，原 n 换成最小权重的倒数。Lean MCP 检查与全仓构建通过（原 Erdős #677 警告保留），36 项仅标准三公理。未枚举，待物理推导与独立复核、人工核对和查重。

[旋转轴、视界端点和无穷远](rotation-edge.md) 针对前稿极小映射，将普通轴与端点约为同一齐次模型。纸笔得到局部能量小量改善、源的 Newton 势有限与解析消失阶的等价判据，可能坏点长度为零。远端自动小，给出渐近平坦端的质量通量公式。固定电磁场数及行长上限时，有界电荷与 J 可共同选充分大 h。五个 Lean 模块 29 项，标准三公理，Lean MCP 诊断及抽查、全仓构建通过。§§5–7 的紧性和球壳拼接、§9 一致性、远端与物理识别为纸笔，未枚举。下一步优先排除点态源势发散或构造反例。零长度不排除指定端点，未得固定 h 的全强度正则解，待独立复核与查重。

[任意耦合和有限旋转的共同变分问题](rotation-direct.md) 改用正能量直接法，给出固定 h>0、任意有限 Q、J、矩阵的有限能量极小映射证明草稿。Q、J 为轴势跳跃，质量未固定。好切片恢复轴值，视界段内部用球面角度压缩得到能量 O(R^(4/3))，开域和段内解析性为纸笔。Gram 序等价于保留全部指数的线性收缩。强耦合下用矩形路径携带扭转，固定非零电荷时最小能量趋零当且仅当各带电行长度均趋无穷，只有旋转时看最大行长。RotationDirect、RodDecay、CoupledValue、Screening 共 34 项仅标准三公理，全仓构建和 Lean MCP 抽核通过。紧性、完整边界变分与几何识别未形式化。优先攻旋转轴的重整化能量估计、交点及无穷远衰减。未建立任意强度正则时空或闭式，未枚举，待独立复核与查重。

[有限旋转下的任意阶统一递推](rotation-forest.md) 固定四维非极端 Kerr–Newman 背景及总电荷平方，电荷比例和耦合矩阵方向任意。保留单行解析性与公共有界逆等前提，纸笔导出森林展开、局部统一半径条件及多参数盒判据。整体量第 2n 阶只需前 n−1 次矩及沿均值方向的一个 n 次矩（n≥2）。另得固定阶时关于标量维数的线性压缩界，压缩会改变各电荷。每个至多 2n 行的辅助模型可用来提取通用系数。[脚本](../scripts/rotation_forest.py) 精确核验四、六阶重建权重。六个 Lean 模块 33 项证明覆盖表达式、分层递推与尾界、正权重压缩、最高次矩差值式、四阶重建和差分引理。全仓构建及 Lean MCP 诊断与主定理抽查通过，仅标准三公理。未枚举。物理连接、具体解析提升、线性压缩界、六阶表和完整图提取仍为纸笔。下一步解两组四阶基准响应并复核边界条件。未得到全强度闭式，待独立复核、人工核对与查重。

[固定面积的质量比较与多电荷二阶响应](rotation-feedback.md) 在光滑定常时空分支及扩展第一定律前提下，固定面积、角动量及全部电荷，Gram 导数半正定则质量不增。任意多电荷的耦合二阶只需一组引力与 Maxwell 联立方程及一组横向 Maxwell 方程。质量二阶、归一化电势差及横向标量荷三阶用同一标量能量，给出初等函数双边界。RotationGramMass、FieldSplit、MassBounds、ChargeFeedback 共 22 项只用标准三公理，Lean MCP 诊断与主定理抽核、全仓构建通过。原 Erdos677 警告无关。scripts/rotation_feedback.py 六项符号核对通过，含静态已知解，未枚举。几何连接、变分边界及分支为纸笔前提，未证任意耦合下分支存在。后续优先看 §4 的横向场 V，§8 电势给出非零边界检验。仍待独立复核与查重。

[有限旋转与独立电荷的标量响应闭式](rotation-pole.md) 固定四维非极端 Kerr–Newman 背景，对 λ α 在 λ=0 求导，得到全外区的平方根和对数公式。电荷与自旋不截断。移动复极点使二维算子化为端点差，亦可对一族任意阶单极点源显式求逆。非平衡且自旋非零时，赤道径向导数有对数分支，给定解析族前提下仅至多可数个参数值可能有代数径向导数。未排除一般闭式。RotationPole、LogKernel、AlgebraicSlice 共 22 项只用标准三公理，全仓构建及 Lean MCP 诊断和抽核通过，旧 Erdos677 警告无关。scripts/rotation_pole.py 的六个符号检查和 rotation_response.py 的手算例通过，无枚举。几何、分支与超越性连接为纸笔，待独立复核和查重。优先把耦合二阶 Maxwell 与引力源分解，检查共轭极点乘积及对数源能否显式求逆。不可把任意导数方向当作已取任意耦合强度，也未消除完整定常零模。

[任意矩阵的静态解与小旋转延拓](rotation-flow.md) 允许电场轮廓分开，改用指数势弱式全局逆。纸笔推导覆盖每个 D≥4、任意有限耦合行和带符号电荷、任意 h>0。令 γ=2(D−3)/(D−2)，C=2√γ‖Q‖。自主方程的两轨道比较给 M>C 时 h 唯一，M=C 时本族有非极端解当且仅当 ∑Qᵢ²αᵢ 非零。用 h=1、tQ 的静态曲线对场与去规范算子分别增广，条件性得到任一 B>inf M(h) 上 M≥B 至多有限个待查质量，其余可开小旋转。RotationGlobalInverse、ExponentialFlow、FlowComparison、RegularMass 共 20 项只用标准三公理，全仓构建及 Lean MCP 诊断和主定理抽核通过，旧 Erdos677 警告无关。未枚举。积分实例、端点、几何及临界分类未完整形式化，待独立复核与查重。下一步优先查完整定常核和几何假设，另查 M(h) 在共同界下是否单调。不要把无穷远数据的极限当作光滑极端解。

[任意多个耦合参数的有限点判据](rotation-affine.md) 将直线三点判据推广到仿射 k 参数。固定电荷平方占比、正目标且 k≥1 时最少 k+2 次。占比仿射维数 d≥1 且有横向标量方向时最少 (k+1)(d+1) 次。下界限于只返回精确通过与否的逐点检查。多轮廓可按最大占比维数同步检查，再独立选取各组比例。RotationCouplingSimplex、CouplingLower、CouplingSigns、CouplingProfiles 共 23 项，仅标准三公理，全仓构建及 Lean MCP 诊断和主定理抽核通过，旧 Erdos677 警告无关。未枚举。自由度计数、近似误差及八维例子为纸笔推导。待独立复核与查重。一般矩阵超出精确代入时，优先检查横向线性化与延拓障碍，不能用本判据否定其他解。

[旋转方向的联合任意性](rotation-spins.md) 与[六维交互页](rotation-spins.html) 讨论 Kunz 等的 Kaluza–Klein 显式族。在固定质量与允许的电荷下，恒为零的自旋平面数 k 满足 2k>e 当且仅当其余可同时任意，其中偶维 e=1，奇维 e=2。总电荷幅度和自旋的对称范围用一个角点判定。RotationSpinDomain、RotationFreeSpin、RotationFixedBoost 共 22 项，全仓及 Lean MCP 主定理抽核通过，仅标准三公理。原 Erdos677 警告独立。未枚举。原论文已讨论六维和高维无界现象。正根简单性、仿射推广、球形极值、物理归一化及多场代入为纸笔，待独立复核。一般耦合矩阵仍需另一套强场估计。后续优先识别破坏精确合并后的横向零模及延拓条件。

[给定质量、电荷和角动量的统一局部构造](rotation-prescribed.md) 继续推进统一路线。将时间与角向 Killing 通量写成同一固定球面公式，质量修正须减去末端常电势。辅助质量 μ 进入反馈 k=μ^p j 和单场响应 μ²F。对每个固定 D，在几何分析条件下，Λ(Q)/M² 与 ‖J‖/M^p 同时足够小就能指定质量，故每组有限数据对应每个充分大的 M。常数独立于标签数，未给出跨维数值。RotationUniformResponse、RotationMassControl、RotationPrescribedData 共 9 项已证，Lean MCP 诊断与主定理抽核通过，全仓构建通过，仅标准三公理。旧 Erdos677 警告独立，未枚举。几何逆、通量、ADM 识别、局部视界与外区 Cauchy 切片均属待复核纸面论证。优先复核该分析链及质量通量归一化，再研究沿分支延拓的一致先验估计。固定质量强场覆盖和完整内部未解决。

[任意维静态黑洞背景的线性逆](rotation-vacuum.md) 继续前稿 §12 的 H。标量、一形式和二张量共用径向屏障与紧扰动论证。用 Kodama §2 的球谐方程把两类高阶零模合并成一条能量引理，另处理固定周期、奇部、低阶和残余规范。RotationVacuumInverse、RotationVacuumGauge 共 9 项，Lean MCP 诊断和主定理抽核、全仓构建与逐项公理检查通过，仅标准三公理。旧 Erdos677 警告与本项无关。几何约化、椭圆分析及残余规范为待复核纸面证明，未枚举。后续优先核对这些连接并统一处理含转角、电势的末端和非线性边值映射，另查通量及实时间延拓。尚无一般矩阵固定尺度全局解。

[多电荷旋转黑洞的统一构造与尺度定理](rotation-unified.md) 回应用户希望优先统一变量的方向。用加权 Gram 行和求最粗一致分组，对单一 Maxwell 轮廓得 Gp=β²1 检验，精确提升 Kunz 等的 Kaluza–Klein 旋转解。允许质量随目标变化，特殊耦合行可给任意 D≥4、全部旋转平面与任意有限电荷。对一般矩阵，给出行和控制的抽象统一存在估计和大尺度转移。任意维物理分支仍以 §§12–18 的有界逆、参数块、规范和延拓为条件，不能用 Kodama 定理直接代替。五个 Lean 模块 34 项仅标准公理，全仓和 Lean MCP 抽核通过。[精确程序](../scripts/rotation_unified.py) 用一个指定三电荷例子恢复五维，未枚举。真空线性算子与残余规范的后续推导见上条。固定尺度、临界三重根、完整内部和任意矩阵闭式解未解决，纸面论证待复核及查重。

[任意阶慢旋转](rotation-orders.md) 在固定非极端轴段长、纯电荷与渐近标量时，用轴向调和映射给出任意阶递推和小 J 解析分支证明稿，第 n 阶只用 ℓ=n,n−2,…。RotationModes 已证约化后所有角向模式零核、共同幂权屏障与 Kerr 二阶源，RotationBranch 从单位减紧算子型导数、解析性和零核给出解析局部解及唯一性。上轮全仓构建通过，12 项仅标准三公理。

[任意阶收敛证明](rotation-convergence.md) 覆盖固定非极端背景、任意有限个带符号电荷、小 J 的约化边值问题。RotationSeries 用有限和归纳证明递推绝对收敛、逐阶误差和极限方程。RotationConvergence 用解析性与 Fredholm 理论导出正半径。RotationResidual 写出四组非线性方程并证明解析性与线性化。RotationMoments 通过幂矩归纳连接径向零核，主定理为条件定理。具体加权 Hölder 空间、三角同构、紧余项、投影与端点条件由纸笔证明给出，尚未在 Lean 中实例化。优先独立复核这些输入和上轮多场约化，时空重建与数值半径仍待研究。Lean MCP 诊断及主定理检查通过，全仓构建通过（保留原 Erdős #677 警告），新增 45 项仅标准三公理，未枚举。

[任意指数耦合与平衡电荷](rotation-coupling.md) 分开电荷、耦合和旋转范围。RotationCoupling 把出发点改为 Schwarzschild，允许任意实指数耦合矩阵。已证约化残差在中性点导数对角化，给定对角同构后有联合解析逆及所有单位电荷和角动量方向共用的收敛半径。RotationBalance 证明平衡向量代数、旧权重族的 Gram 约束和二阶径向方程。RotationKerr 检查平衡电荷 Kerr–Newman 嵌入的 Maxwell、扭转和引力多项式恒等式。具体同构和两条路线接合用纸笔证明。Lean MCP 主要定理检查和全仓构建通过，22 项仅标准三公理，未枚举。未解决一般不平衡电荷的有限旋转闭式解。优先复核物理约化并继续非恒定标量场的时空重建。

[非极端 Kerr 约化分支](rotation-kerr-branch.md) 改在任意固定非极端 Kerr 上加小电荷，固定轴段长度和角动量，质量可变。RotationJacobi 的平方和及角平均通量给出条件分支，RotationScalar 直接求导验证任意自旋下的电荷二阶场及源项阈值。RotationRemainder 和 RotationBarrier 分别证明保留平衡因子的解析估计与退化边界比较原理。纸笔部分用独立标量源连接 Kerr–Newman 试探场，推出小电荷下完整约化解在有限外部点的严格投影符号。优先复核三角紧扰动、通量投影和辅助源解析性，再做四维重建。单场远场主项与 Pacilio 式 (24) 相容。Lean MCP 主定理及全仓构建通过，27 项仅标准三公理，未枚举。[视界图](kerr-latitude.html) 已检查桌面和移动宽度及控件。

[从平衡到独立电荷](rotation-bridge.md) 在非极端 Kerr–Newman 平衡族上分解线性化。RotationSplit 的两组平方和允许最大奇异值等于一，覆盖旧加权模型的等绝对值电荷方向。RotationBridge 给出条件正则性、紧族统一解析逆及误差估计。RotationParameters 处理耦合矩阵联合变化，RotationExceptions 由局部增广矩阵推出固定平衡射线在有界区间内至多有限个线性化不可逆的参数值。纸笔论证连接静态、Kerr 和平衡旋转三族，并用远场估计给出标量场范数与电荷不平衡量的双边界。Lean MCP 核对主定理，全仓构建通过，26 项仅标准三公理，未枚举。优先复核几何投影、带电三角比较算子与远场下界，再尝试量化扰动半径。四维重建和一般大幅不平衡仍待处理。

[电荷展开半径与响应](rotation-radius.md) 固定 h、J，RotationRadius 验证复割线距离、根的幂级数与单根障碍、分母判据及算例夹界。纸笔由视界轴点反推整组显式场沿平衡直线的精确半径，零耦合时覆盖所有实电荷方向。双电荷等比例例半径在 0.99476 与 0.99477 之间。RotationResponse 证明移位二次式、正则化长度判据和比较估计，应用于只调第一个电荷时得到标量一阶响应小于 1.11。RotationCertificate.certified 用近似左逆余量、方向与非线性系数界证明真解收敛及截断误差。下一步需控制带电背景加权 Hölder 范数的逆缺陷和非线性常数，逐点响应不能直接当作不平衡半径。Lean MCP 核对主定理，全仓构建通过，25 项仅标准三公理，未枚举。

[非零耦合独立电荷的显式下界](rotation-energy.md) 换用归一化差场的加权一致收敛和局部梯度能量。RotationPotential 用同一比较函数控制场值和能量，RotationEnergyFrame 核对扭转消项及背景常数，RotationEnergyRadius、RotationEnergyOrders、RotationEnergyExample 从逐阶乘积界得到半径和截断误差。纸笔代入非极端平衡背景，保留最大奇异值 ≤ 1 和逐阶正则性输入。双电荷例任意实单位方向的充分半径为 1/1587520，改动至多 10⁻⁷ 时标量八阶误差不超过 2×10⁻¹¹ h/r。Lean MCP 核查主定理，全仓构建通过，34 项仅标准三公理，未枚举。优先复核扭转项中 βp 的界、§4–5 逐系数估计和内部正则性，继而处理轴与视界消失因子的除法。尚未把这个数推广到原加权 Hölder 范数和四维重建。

[轴与视界正则性及四维重建](rotation-spacetime.md) 在前稿逐阶可解、约化方程和能量界的输入下，保留显式充分半径。纸笔论证用辅助双曲平面与二球的乘积和 0、1、2 阶角向模式、对数截断、调和替换与解析除法恢复端点，再积分重建四维渐近平坦外部解。两轴无锥缺陷，局部分叉 Killing 视界可跨越，包括两极。RotationLift、Ends、Weyl、Corner、Horizon 五个模块由 Lean MCP 核查主定理，全仓构建通过，38 项仅标准三公理，未枚举。优先独立复核 §2–4 的模式、正则性与衰减，§6–8 的张量求导和角点延拓。全局事件视界判定仍开放。推广宜先看五维双轴，六维起对易旋转通常不足以留下二维轨道空间。

[有限旋转下的强耦合、零模式与局部分叉](rotation-strength.md) 从实际 Kerr–Newman 梯度和 √x 比较得 4(s_max²−1)₊q² < P(√h+√k)² 的充分条件，统一允许 s_max²≤5/4。原旋转例改为 ±2 时任意实单位电荷方向充分半径 1/21553496640。固定带电平衡背景缩放耦合时，纸笔通过赤道试探和紧自伴消元得到非零加权耦合下无穷多个离散临界点，§7–8 给出允许耦合变化的局部分叉论证。RotationStrength、Absorb、StrongExample、Spectrum、Schur、Crossing 共 32 项仅标准三公理，Lean MCP 抽查和全仓构建通过，无枚举。优先独立复核 §4 的二次变分、§6 的弱核及衰减、§7 的作用量与余核配对。待定位首个临界值和分析固定临界耦合下的独立电荷扰动，不宣称动力学失稳或固定质量非唯一。

[首个临界耦合](rotation-first.md) 固定平衡双电荷 M=1、a=4/5、q=1/2，耦合 ±s。按前稿谱与弱核对应，有 3<s₁≤s₊<6.27，分别为定常轴对称及其保赤道反射子空间的首个核。径向 Riccati 比较及移动电磁标架给下界，固定多项式试探场给上界。脚本 scripts/rotation_first.py 用 SymPy 精确求积，已逐位比对两个积分的六个整数。RotationFirst、RadialGap、AngularGap、Window 由 Lean MCP 核查主定理，全仓构建通过，21 项仅标准三公理。未作参数枚举。优先独立复核 §3 的角向转动、§5 扭转项及前稿弱核对应。后续夹界、反射性与重数见下一条，仍未判定动力学失稳。

[首个零模式与独立电荷](rotation-parity.md) 在前稿输入下，双电荷算例满足 6.265370 < s₁ = s₊ < 6.265383，首次核一维、保赤道反射。固定 h、J、s₁ 穿过背景的可微解曲线必有电荷差导数为零。§8 另给任意有限耦合及任意平衡背景的局部连续选解，允许 h 或 J 之一微调，含临界点。脚本 scripts/rotation_parity.py 修正电磁通量、配方交叉项与梯度下界后，以 Jacobi 对角比较和 288 位 Arb 验证 30、33、33、1 维矩阵的符号，不扫描参数。RotationCompression、Parity、Motion 用 Lean MCP 检查，全仓构建通过，13 项仅标准三公理。具体 PDE、区间证书与 Lean 假设的连接待独立核对。固定参数的后续见下一条。

[旋转双电荷黑洞的临界三次项](rotation-cubic.md) 在上篇背景和前稿解析变分输入下，固定 h、J、首个临界耦合，按核振幅约化为电荷差。四次系数 κ 在 (0.418,0.419)，共同电荷斜率 ν 在 (−1.924,−1.923)。因此所有小电荷组合局部有解，固定电荷和时有立方根律，正共同电荷增量时出现三支，整个二维邻域不可能连续选解。仅此算例。scripts/rotation_cubic.py 读取同名 txt，复用上篇比较型，以 33 维压缩、固定 Jacobi 试探场和 256 位 Arb Gauss 求积核验两组残差。已修正自动微分整数倒数的浮点隐患，重跑新旧证书通过。RotationCubic、RotationCusp 经 Lean MCP、全仓构建和 9 项标准公理检查。图见 [三次近似](rotation-cusp.html)。无参数枚举。优先独立复核 §4–10 的扭转项、清分母次数、误差乘积和上篇谱对应，多维推广见下一条。

[多电荷首临界点与反例](rotation-moments.md) 在前稿解析及谱对应下，将符号局部延拓至临界面。scripts/rotation_moments.py 和同名 txt 给 C₃∈(−0.125,−0.124)、额外电磁四次项 η∈(0.479,0.481) 及 λ<0。单标量首临界点的局部覆盖等价于三阶矩消失，强度 (2s*,−s*/2)、电荷比 1:2 给出单侧障碍。全部标量同时临界且三阶矩张量为零可调全部小电荷，成对族共同增荷后有 3^r 个解。满秩单形族局部度为轻子集交错和，等权时非零。Lean MCP 检查 RotationCriticalMoments、KernelLift、Pairs、Simplex，全仓通过，27 项仅标准三公理，三套区间证书已重跑。未扫描参数。优先复核 §3–7 的多场变分与系数符号、§9–11 的拓扑度及半权方向。次临界修正和度为零的单形族见下条。

[任意耦合矩阵的局部可解性](rotation-classification.md) 固定 h,J 和平衡 KN 背景，沿用前稿解析 Fredholm 输入。用 j² 阶 Taylor 多项式在电荷半径 t^j、容差 t^(j²) 下检验覆盖，正反幂界保证最终等价。有效耦合有界族在固定维数及几何下存在共同阶数，固定谱的覆盖集相对半代数，一般尚无可计算截止。首临界面给出双标量同时临界的五类和任意维加权单形的充要条件，最小权能否使某一组跨过一半决定覆盖，严格跨过、仅端点、失败分别给平方、立方、零半径，见[交互图](rotation-weights.html)。次临界块的四次修正有负极点，两标量四电荷可在三阶矩为零时消掉四次项并有单侧障碍，且有同谱同背景可覆盖的对照。Lean MCP 检查 RotationDecision、RotationPivot、RotationDetuning，22 项仅标准三公理。全仓构建通过，旧 Erdos677 警告不变，三套区间程序重跑 Verified。无参数扫描。优先独立复核 §§4、7、10–12 的缩放、公共数据与变分补空间，后续研究有效停机界和更高共振。

[首临界面上的有限阶判定](rotation-window.md) 在三次梯度零方向四次项严格正的条件下，用负集约化同调给立方级覆盖、缺失协向量给线性残差缺口。两类可用 B₄ 或三阶容差检验。判完三元三次式、低维直和及任意维线性因子族，普通实二重点给覆盖。scripts/rotation_ternary.py 做精确有理数判定，rotation_ternary_check.py 符号核对行列式与四权公式。基准点次临界块统一四次正性的最优分界在 (5.1836,5.1840)，最小非零权至少 1/4 可放宽到 5.6。新 rotation_window.py 只核验 5.18381 的固定响应表，四套区间程序均 Verified，无参数扫描。Lean MCP 检查 RotationCutoff、RotationTernary、RotationMixedBound，全仓构建通过，新增 19 项只用标准三公理，旧 Erdos677 警告不变。优先独立复核 §§3–4 的负层投影、§§6–9 的几何穷尽与 §§12–14 的误差。一般不可分高维三次式、混合四次项消失及更高谱共振的有效停机阶数仍待研究。

[四次抵消与最优覆盖幂次](rotation-fifth.md) 在两条临界曲线稿的 N≥6 指定族内补齐两个次临界强度例外。下临界点由相对同调及边界指标计数得到二次开球。上临界点求出横向移动后的五次项，抵消强度在 (6.123,6.126)，由[区间程序](../scripts/rotation_fifth.py)整段核验固定多项式响应。五次分子范数试设 1000 不足，改 2000 后求积误差仍小于 1e−7。上临界点统一半径与 R³(|τ−τc|+R) 同阶，[分支图](rotation-fifth.html)显示正路径合并。四个新模块共 26 项仅标准三公理，Lean MCP 抽核，全仓通过。未枚举。纸面与数值证明待独立复核，优先审横向逆、五次场展开、首核一致界及边界同调。放宽间距的进展见下段。

[临界曲线合并与覆盖失效](rotation-collision.md) 用有符号第一坐标和驻值微分替代两个最小相邻间距，保留可由端点核对的尾部条件。上临界抵消时五次符号可反转。负号时恰在单一强度失效，统一半径与 d min(R,d)³ 同阶，d 为强度偏差。前三项同值、尾部同值且异于第四项时，另得两层分类。RotationCollision 和 RotationPuncture 合计 20 项仅标准公理，Lean MCP 诊断、抽核及全仓构建通过。[区间程序](../scripts/rotation_collision.py) 复算两组指定输入，其中七个分量互异的负号例子见 §16。未枚举。[交互图](rotation-collision.html) 已核对切换与相切。纸面分析及既有物理约化仍待独立复核。对称族同号分支见下段。t=0 且五次为零时的六次项仍待分析。

[两个局部电荷覆盖区间](rotation-windows.md) 在第二、三高度相等、尾部高度相等的子族去掉尾部小量条件，纸笔给出光滑情形的充要判据。用倾斜电荷方向证明中间缺口。b>0 且 0<j≤b² 时三个端点按各自抵消强度判完。小 b 下第二个开区间的临界比 j/b² 为 27/4−27b/8+O(b²)，宽度有 3/2 次幂律。RotationTailPolar、RotationTwoWindows 的 27 条代数及不等式仅标准三公理，Lean MCP 诊断和抽查、全仓构建通过。[程序](../scripts/rotation_windows.py) 用 Arb 二分一个固定输入的三个根，修正首对节点 d²=p/2 后核对两条约束及横向梯度，未枚举。[交互图](rotation-windows.html) 已检查桌面和手机视口。拓扑、物理约化和解析分类待独立复核。下一步优先处理 Δ=0 且驻值为零的三重根，或去掉第二、三分量交换对称。一般矩阵分类仍未完成。

[混合矩阵与临界曲线](rotation-wall.md) 给出共同增荷和横向增荷的两个矩阵，横向系数非零时配方后单坐标原像使五维 Hessian 核维数条件 G3 必失败。对 N≥6、k=N−2 的指定权重与小混合族绕开该条件，用单调根、限制惯性、Morse 添撤柄得到两条曲线，超过上曲线才不覆盖。七电荷原例 δ=1/2500 的分界 λ≈0.5016069517767，见[图](rotation-wall.html)及[Arb 复算](../scripts/rotation_wall.py)。RotationMixedJet、RotationChargeWall、RotationWallBounds 共 24 项仅标准三公理，Lean MCP 抽核，全仓通过。解析及拓扑部分待复核。两个四次抵消点见上方后续稿。没有枚举或作一般物理矩阵分类声明。

[五元三次式与七电荷](rotation-blowup.md) 在五个临界振幅、两个一阶无效的电荷方向上作加权放大，G1–G3 下局部覆盖等价于整族梯度加线性项满射。环境系数的一般性用七点切向关系证明，不能转称物理一般性。§§14–16 给出两条关系各列两两独立的七电荷覆盖与失败例及显式扰动界，见[两参数图](rotation-blowup.html)。[生成器](../scripts/rotation_seven.py) 的 A、B 两组有理正交检查通过。§§17–18 另给任意维共用径向二次项族的带等号规则。RotationBlowup、RotationFibers、RotationHinge 共 30 项仅标准三公理，Lean MCP 抽核，全仓通过。高层证明与物理输入待独立复核。后续见上方混合矩阵稿。未枚举，未声称已完成任意耦合分类。

[立方和的拓扑与局部电荷覆盖](rotation-circuit.md) 沿用前稿约化及奇异方向四次正性。对 k≥2、k+1 个共轭稳定立方项且唯一关系系数全非零的族，得负集约化同调非零当且仅当覆盖。有实项时先排除归一化实系数异号，其余看最小实权能否跨半。全共轭时恰半给普通二重点，否则两组轻集族的差给相邻两维 Betti 数，见[示意图](rotation-circuit.html)。此族覆盖四元系数空间稠密开集，scripts/rotation_penta.py 用二次微分关系、五维商空间、迹及根隔离判定有理输入，退化须另查。固定算例 rotation_penta_check.py 通过。Lean MCP 检查 RotationCircuit、RotationLightSets、RotationPenta，全仓构建通过，22 项仅标准三公理，旧 Erdos677 警告不变。没有参数扫描。优先复核 §§6–7、9–11 的截断、开覆盖和 Morse 贴附，§§13–15 的表示恢复与区间分离。后续可研究五面体退化的四元式、五元以上多条线性关系或三次梯度奇异方向上的四次退化。

[有序 top-k 投票的精确阈值](top-k-golden.md) 已完成。TopKGolden 用最早达标深度和前一档做两票比较，复用 TopKLinear.two_sets、TopKPaper、TopKBarrier。对 2≤k≤n，exact_iff 证明 Wₖ(n)=2n/k−1 当且仅当 n≥(3+√5)k/2，least_cutoff 给 Nₖ=⌈(3+√5)k/2⌉−1，plurality 给 N₁=0。分界以下有统一上界 2+√5。[查重及定义复核](top-k-review.md)已修正，Frank–Peters 2608.28340v1 定理 3 加短计数论证直接蕴含充分性，不能声称首解。必要性见[一般整数反例](top-k-linear.md)和两张相反票。未定位整个判据的在先陈述。全仓构建通过（原 Erdős #677 警告），五模块隔离重编后 60 项公理输出与仓内一致，均在标准三公理内。MCP 初次检查曾报 sorryAx，重启后复查 least_cutoff 和 plurality 正常。未枚举。待独立复核、人工核对及必要性的进一步查重。分界以下的精确失真仍待研究。

[同文 §6 第 1 问的进一步推广](top-k-omissions.md)。s=n−k。TopKOmissions、TopKTen 已证 s=3 且 n≥10，或 s≥4 且 29s≤5n+33 时分离，Wᵖᵒˡ₇(10)=(9+√353)/8。TopKTwoOmissions 给 s=2、n≥7 的 polar 精确常数，TopKPolarLimit 给 3≤s=o(n) 的不同极限及误差界。全仓构建通过（保留无关 #677 警告）。隔离工程重编 11 模块，旧 76 项与新增 85 项类型及公理报告均与仓内一致，Lean MCP 抽查通过。该轮未枚举。另有 Wᵖᵒˡ₆(9)=7/2<Wᵇⁱᵃˢ₆(9) 的纸笔证明，含轮换 6000 票的下界，尚未形式化。下一步先独立核验九人推导，尤其是按树分类与两个加权和，再补 Lean 及专项查重。最小性、一般等价分类和 s=2 的 biased 值未定。旧七页稿保持不变，另有八页英文研究笔记，未联系作者或投稿。

[续攻 s=2 的 biased 上界](top-k-biased-two.md)。TopKBiasTwo 已证 n≥7 时任意二值核心集合、再加入低覆盖率零点或无 Cross 的实数半径，精确值仍为 1+2β。remaining 给出同一赢家的剩余失败条件。全仓通过（无关 #677 旧警告），32 项仅标准公理，Lean MCP 无诊断，抽查 5 项。另有七人十票固定赢家分离的纸笔例子。用户批准 n=7 时 3–5 名特殊候选人加普通块轮换、每名赢家至多 243 个三值模板的 LP 筛选，未找到全体失败票型，不作证明。[后续的短循环与三选民定理](top-k-cycles.md)已证每票最多漏两人、L≥1.2 时覆盖率达标者的任意实数半径失败图没有二环或三环，并给出三人候选集的全局充分条件。恰有三名选民、k≥1 时，至少一人上两票则最优 biased 失真≤3，三票两两不交则为 5。新增 TopKCycles、TopKThreeVoters，全仓通过（无关 #677 旧警告），35 项仅标准公理，Lean MCP 两文件诊断为空、7 项抽查通过。[后续长环归约](top-k-path.md)处理任意长度的终点路径并排除四、五环。n≥7、k=n−2 时若全体失败，必有至少六人简单有向环，且从该环不能到达低覆盖率者。新增 TopKPath、TopKSquare、TopKLongCycle、TopKProjection，全仓通过（#677 旧警告），40 项仅标准公理，Lean MCP 四文件无诊断、抽查各一项。LongCycle.reduction 有显式 Local 前提，四项前提由纸笔及 Python 标准库复算 21,742 份整数证书，未在 Lean 内核逐项核验。用户批准四环、五环和终点路径在 3–5 个名字上的分批投影筛选与证书，范围不含六人枚举。[四个例外名字](top-k-cut.md)用 Hall 分配、双份票签和共同遗漏计数，证明 n≥7、k=n−2 时固定赢家的剩余攻击必须把所有零点限制在至多四个名字内，并证明删至多四点后失败图无环。等频上榜时 1≤k<n 有上界 4n/(k+1)−1，k=n−2 且 n≥9 有 3+4/(n+1)。TopKLoad、TopKMirror、TopKCut 及 Cycles.witness_nonneg 无外部证书前提，保留旧 witness。全仓通过（#677 旧警告），52 项仅标准公理。Lean MCP 三文件诊断为空、13 项抽查通过。无新增枚举。一般等价性仍未定。[联合半径与三个小半径](top-k-joint.md)用同一凸包刻画任意半径子集的投影、整盒安全、逐组可攻击和共同零点。n≥4、k=n−2 时有固定赢家对所有 L≥1.2 同时有效，三个半径≤赢家半径的 (L−1.2)/(1+L) 倍即安全，三个零点时失真≤3.4。TopKJoint、TopKTriple 目标构建通过，32 项仅标准公理，Lean MCP 两文件诊断为空，12 项抽查通过。无新增枚举，未改预印本、未专项查重或独立复核。

[任意多个小半径与共同赢家](top-k-many.md) 继续处理 n≥4、k=n−2。固定 r≥2 和票型，Pairs.ranked 对任意 t∈[0,1) 和至少 r 人半径≤赢家半径的 t 倍同时给出界。至少 r 个零点时上界 1+(3+√(16r²−8r+9))/(2r)，三零点降至约 3.392969，双零点约 3.637459，后者仍未到 polar 目标。Many.uniform 证明 n≥2r 时随 r 一致趋于 3。Unified.common 另选基准 1.2052，四人例外与三零点上界 3.4104 可以共用赢家。n≥7 在 polar 阈值处，只剩例外集内一个或两个极小半径的情形，其他坐标仍连续可变。TopKPairs、TopKUnified、TopKMany 目标构建通过，33 项仅标准公理，无 Local 前提。Lean MCP 三文件诊断为空、13 项抽查通过。无新枚举，未改预印本、未专项查重或独立复核。

[双零点与例外集内的半径](top-k-block.md) 在 k=n−2、n≥4 下把双零点最坏失真上界降到 25/7，r≥3 降到 1+(1+√(4r²+1))/r。局部配对只计尚存的共同遗漏对，保留赢家排在目标前的比例下界。Block.common 的同一赢家给出四人例外与三零点上界 3.4，和各 r 单独优化的赢家可以不同。n≥5 时 Window.region 给出正半径范围。n≥7、B=β 时，任何严格失败须使 F 外半径全部超过赢家半径的约 0.2525%，F 内第三小超过约 10.98%，第四小超过约 24.43%（若存在）。下一步控制只有一两个名字接近零、其余半径有这些下界时的攻击，双零点界仍高于目标。调整 TopKPairs 并保留原接口，新增 TopKBlock、TopKWindow，连同 TopKMany、TopKUnified 目标构建通过，59 项仅标准公理，含 26 项新增。Lean MCP 三文件诊断为空、11 项抽查通过。无新枚举、未改预印本、未专项查重或独立复核。

[共同票型与有限模板](top-k-image.md) 依新版多变量方法直接研究联合可行性。给定任意 m 项严格测试，存在共同票型当且仅当无测试权重 p 能逐票阻止，且可压缩到至多 m 种不同选票。公共缩放取整保留零点，之后 Dickson 引理和差值弱序分拆给出只依赖 n 的有限模板，保留指定零点但可能增加零点。Atoms.two_omissions 在 n≥7、k=n−2 时把全局等价性化成对每张有限模板矩阵存在相应 p，尚未给出普遍构造或反例。纸笔补充至少 r 个零点的充分模板坐标界 2^(n−r−1)（1≤r<n），以及 Biased.W 在 1≤k≤n 时为次数≤n 的代数数。下一步可结合例外集研究如何依整张模板矩阵构造 p。TopKImage、TopKSimultaneous、TopKAtoms 目标构建通过，45 项无额外公理，Lean MCP 三文件诊断为空、16 项抽查通过。未执行枚举、改预印本、专项查重或独立复核。

[同文 §6 第 1 问的否定答案](top-k-polar.md) 已完成。TopKPolar 对任意票型用两步首选率、两名挑战者总份额及漏选计数证明 26n≤30k+15、n≥5、1≤k<n 时 polar 最坏值≤869/250。TopKNonpolar 用 223、157、75、45 张四组票和最大值距离平面证明 k≥3、n≥k+3 时原始 W 至少为 963/277。Biased.polar_eq 核对二值半径，transfer 证明所需归约方向，Biased.bounds、separation_dense、counterexample19 给出严格分离和 k=16、n=19 反例。初稿和七页稿 PDF 均收到 AI 数学复核。按用户提供的七页稿复核新思路，TopKTwelve 以共同漏选计数证明 n≥12、k+3=n 时同样分离，见 Biased.bounds_three_omissions、separation_three_omissions、counterexample12。七页英文修订稿未改，三页补充稿另存，均在仓库外，未投稿。Nonpolar.quantitative 和 Biased.quantitative 均给出 963/277 下界。全仓构建通过（已有 Erdős #677 警告），七模块隔离重编与仓内导入的 [76 项类型及公理报告](../scripts/top-k/CheckTwelve.lean)相同，仅标准公理，Lean MCP 诊断与主定理抽查通过。未枚举。未证明反例最小性。[两问深入查重](top-k-priority.md)未定位最坏值分离或一般 k 精确阈值必要性的同结论先例。三种半径与 Sun–Zhu 脚注 2 同型，阈值充分性可由 Frank–Peters 推出。四组票还排除 Anagnostides 等 JAIR 命题 4.7 所预期的 4n/k−1 上界（3≤k≤n−3 且 277n<310k，包括 k=n−3 时 n≥29），已在 Nonpolar.afp_bound_fails 证明。猜想 4.6 在只用报告保证的边时另有 9 票纸笔反例，须注意定义 5.4 的完整排序语境。新证明及源码待独立复核，原文对应待人工核对，不主张首创。

[强弱票随机化](random-voting.md) 回应 Abbaszadeh 等 §6 的研究方向。RandomVoting.sharp、optimal 已证两候选人强制报告单阈值最优期望失真及唯一最优 α≈0.424733，最坏情形在直线上已够。原确定性猜想已有报告 Lean 证明的先例。全仓构建通过（原 Erdős #677 警告保留），两模块 11+26 项仅标准三公理，Lean MCP 诊断和主定理验证通过。未枚举。查重未定位两项完整先例，待独立复核、人工核对与进一步文献查重。

[第三轮选题](cross-domain-candidates-3.md) 已选 A。[双 CHSH](chsh.md) 在 CHSH 模块证明非对称联合信号预算下四项贡献和两总分的精确区域、同时最小总变差、最小统一预算和无信号特例。研究对象为条件概率表，未处理量子态可达性。专题无警告，全仓构建通过（原 Erdős #677 有 sorry 警告），39 项仅标准三公理。未枚举，待独立复核、人工核对与文献优先权确认。B 固定权重共形预测仍为纸笔选题，C 有序实例还原已有直接相关 Lean 证明。

[任意接收者的 CHSH](chsh-many.md) 已完成 CHSHMany。任意指标集含不可数情形，统一阈值构造同时达到所有群体逐输入的最小总变差，统一预算总分区域只需两两约束，任意输入相关预算有有限路径充要判据。Lean MCP 诊断和主定理验证通过，全仓构建通过（原 Erdős #677 警告保留），31 个公开结果仅标准三公理。未枚举，未验证文献优先权或量子态可达性，待独立复核与人工核对。

[深入查重](chsh-literature.md) 已找到任意指标二元阈值耦合及一般有限走法判据的直接先例，后者有 Multitubes 的 Lean 证明。CHSH 逐群体 TV 同时最优及具体归约尚未定位完整先例，不能主张首创。[量子投影](chsh-quantum.md) 纸笔推导共用参数的充要条件，至多一对纠缠比特。CHSHQuantum 仅形式化标量部分，三人判据、两两不足例及总分投影通过。全仓构建通过（原 Erdős #677 警告保留），9 项仅标准三公理，未枚举。后续进展见下。

[量子算符与任意设置族](chsh-operators.md) 已在 CHSHOperator、CHSHQubit、CHSHRealization、CHSHFamilies、CHSHBias 证明任意维实内积空间自伴压缩的必要性、保留角参数的两比特实现、任意接收者两列设置族三人判据。Alice 均值另用共享符号，参数刻画、分支和符号权重已证。复空间转换、混合的概率空间组装及[任意平面方向无统一检查人数](chsh-directions.md)为纸笔。全仓构建通过（原 Erdős #677 警告仍在），新增 56 项仅标准三公理。MCP 已诊断并抽查公理，未枚举。待独立复核。查重进展见下。

[相关符号下的配对行](chsh-pairs.md)（[12 页稿](chsh-pairs.pdf)、[统一半径图](chsh-pairs.html)，Lean e43a6e6）。固定伙伴每设置两行时，Pairs.full_iff 和 robust_iff 从联合概率证明区间判据及任意逐行 TV 的正交与共线检验，无需独立翻号。PairGap 验证标量间隙和求根。五模块定向构建与内核重放通过，20 项仅标准公理。纸笔证明匹配并图的严格切换判据、平面八行三候选提升和中心设置族固定维数任意有限 L 的统一阈值。下一步优先复核第 6–11 页、查新和求八行平面精确值。未枚举或独立查新。

[非共线向量补全](chsh-slice.md)（[11 页稿](chsh-slice.pdf)、[候选图](chsh-slice.html)，Lean bf5f421）。Slice.one_iff、patterns_iff、balls_iff 给出固定单位行后的单行向量范围、独立翻号下的联合模式和给定区分射线的满球判据。Energy.covers_iff 和 one_test 从整表 Born 律证明逐行 TV 预算等价。充分性用独立翻号，必要性用局部正交测试，不能省略假设。两模块定向构建和内核重放通过，16 项仅标准公理，未做组合枚举。纸笔第 7–10 页给出森林拼合、平面反正弦式、中心与外侧行的名额阈值（三条边 4/5）、一般依赖的锥规划。下一步优先核查平面多边形证明及相关先例，补正式形式化。未查新或独立复核。

[逐行可见度的独立调节](chsh-freedom.md)（[11 页稿](chsh-freedom.pdf)、[四格交互图](chsh-freedom.html)，Lean 76bb4cd）。按多变量方法把统一 t 改为逐行区间。Freedom.incidence_iff 从完整联合律证明满端点、有限可调行和零行的二元秩判据，固定满行可无限。Ranges.robust_budget_iff 给出有限菜单共同名单、TV 和仿射区间的对偶条件。Polygon 证抽象区间和距离。四模块定向构建、内核重放通过，14 项仅标准公理，未做组合枚举。共线四格非负区间阈值单伙伴 2/3、一般量子 √3/2，带符号区间 1/2、1/√2。偶环物理对应、极值和非共线方差界仍是纸笔，下一步优先复核第 6–10 页、补查新及形式化。逐行参数不自动来自同一 GHZ 态。

[带噪声的赤道 GHZ 联合分布](chsh-noise.md)（[13 页稿](chsh-noise.pdf)、[三人交互图](chsh-noise.html)，Lean 9c2b817）。Noise.noisy_iff 和 budget_iff 从整表有限混合 Born 概率闭合有限菜单任意 t 的对偶判据，名单在所有检验前固定。Profile 验证两人标量首项最优化、零点和三人四格判据。全仓构建、两模块内核重放通过，9 项仅标准公理。未进行组合枚举。纸笔得到任意菜单 A≤1/4 时整条带噪曲线的一致加性展开和名额界，噪声参数 1/t−1，阈值首项 W=C+2S。另得二设置阈值右斜率、奇数名单的线性区间、任意固定名单的外部角度因子。注意不能从首项消失直接断言精确模拟。下一步优先独立复核与查新第 4–12 页，可继续形式化符号锥的提升和误差余项。既有文献核查不覆盖这些新结论。

[赤道 GHZ 完整联合分布与候选名单](chsh-cube.md)（[17 页稿](chsh-cube.pdf)、[逐项查重](chsh-cube-audit.md)、[计算器](chsh-cube.html)，Lean 24943a6）。Parity.physical_fits_iff 闭合有限种子整表混合的 Born 概率到 TV 的归约。Bridge.ghz_sphere_iff 闭合任意正有限人数两个设置全员切换判据。Budget 验证候选名单误差的首项最优化、圆盘支撑下界与最后的标量上界。三个审计文件共 30 项仅标准公理，全仓构建、六模块内核重放通过。未枚举，待独立复核。纯态小角度下两倍误差首项为 H(2P_D,C)，限制名额保留全员首项当且仅当名单外总半角宽 C_k=o(P)。完整定理 6、受限名单可见度、测度种子和 GHZ 制备仍为纸笔。图优化改列为已有保序回归及最接近细分的应用。下一步可形式化按名单外符号分组和受限二设置子立方体分解。不要把有限人数一致界延伸成无穷奇偶积。

[赤道 GHZ 随机切换与角宽](https://github.com/WSGMReallyAi/lean-small-problems/blob/973efd2/notes/chsh-cube.md)（[原十一页稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/973efd2/notes/chsh-cube.pdf)，Lean 98ff3cd）。已完成任意有限人数各两设置的全员切换阈值、两人不等夹角误差，以及任意菜单的角宽稳定性。全仓构建、三模块内核重放及 11 项公理审计通过，重印输出一致。纸笔部分包括联合律对接、限制候选名单、边锥规划、保序回归、三设置条件局域反例和全尺度定理的整体证明。小角度首项由最大分组乘积决定。注意图上的范数见 Obozinski 等引理 18 和 §9，Körner–Marton 熵分解有相同的加权邻域条件。

[共享种子稿文献核查](chsh-shared-prior.md)（[五页 PDF](chsh-shared-prior.pdf)，2026-12-19，针对 7ce25ab）。原文比对和归约表明固定误差来自 Busch–Heinosaari 命题 10，单旁观者角隙公式见 Yoshino 等与 Chen，多方固定乘积是原始与对偶证书的短推论。切换下界可由条件 CHSH 推出。未定位到单位可见度纯 GHZ 路径的共同切换分解与精确最坏 TV 公式。建议改稿聚焦该等号和正误差的一阶、二阶差别，按报告补引，复核第 10 页匹配上界。未确认首创。本轮未改十页原稿或 Lean。

[共享种子下的单活动量子端](chsh-shared.md)及[十页稿](chsh-shared.pdf)（Lean c2ba3d3）。指定 k 与按种子切换 k 统一成有限二阶锥系统，最佳固定 k 需分别取最小。九模块内核重放、全仓构建通过，38 项仅标准三公理。复核包复用上一版依赖与构建缓存，重建九模块并逐字节比对输出一致。有限量子块重构、平面两种向量最短距离及胜场检验已形式化。纸笔部分包括无限紧性、普适分类、平面 GHZ 任意角度固定阈值及重复 CHSH 完整 TV 误差。文献核查见上条，后续可补全奇偶向量和联合概率的操作对应。未确认优先权。

[完整联合概率分布](chsh-joint.md)及[七页稿](chsh-joint.pdf)（Lean 9f73475）。原标量响应定义强制边缘分解，单轴双接收者已可失败，复制公平比特最优 TV 为 √2−1。一般最优化用条件均值向量，保留 Alice 与活动方原边缘的两倍界常数最优。独立奇偶校验组给出任意固定人数边缘均独立而整体误差逼近 1 的精确族。全仓构建、五模块内核重放通过，21 项仅标准三公理。一般效果恢复、最优值取到、两倍最优性和部分操作层推论待形式化，未确认优先权。允许额外共享随机性会改变问题。

[压缩、三人判据及闭直角查重](chsh-priority.md) 暂未定位完整同量词先例，交叉不等式、总分圆盘、互补克隆半轴和空间三轴分离已有覆盖。[平面方向](chsh-plane.md) 及[新增形式化与高维推广](chsh-sector.md) 已在 CHSHPlane、CHSHPlaneThree、CHSHPlaneFour 证明两名接收者矩阵充要性、三比特实现、四标签最优性。在 CHSHSector、CHSHSectorModel、CHSHSectorRotate、CHSHSectorSharp 证明任意人数平面方向两两充分、单对压缩各自等价于闭直角条件，另证取等刚性。CHSHFrame 的各向同性圆盘及三轴标量界保留。CHSHSpinBoundary 已证任意维取等边界与 Gram 间隙，任意维 Clifford 方向两两判据的完整几何归约、分支混合及一般正定核判据为纸笔。[球冠与加权猜测](chsh-cap.md) 给任意维固定分支与换人混合的分界、三维完整量子压缩及四维反例（纸笔）。CHSHBalance、CHSHTight、CHSHFourSpace 已证定向、凸性、平方证书、紧框架双人及 d 人上界、5/6 解析上界和四维条件间隙。[四轴体积项](chsh-volume.md) 给出完整纸笔判据，普遍压缩等价于张成维数 ≤3 且可定向进 45° 闭球冠，至多四轴、两人即可检验。CHSHContact、CHSHVolume、CHSHVolumeBlock 已证接触权重、体积增益、抗噪余量和分块假设下的单位态分离。[两人各两设置支持公式](chsh-support.md) 用正方形与边界比较量子和单分支最优值，任意独立四轴均有严格优势（一般权重，非 OTG 乘积限制）。CHSHSupport 已证条件谱公式及正交平面标量间隙。[三维查重与形式化](chsh-three.md) 确认秩障碍可由 Chiribella 推论 2 直接推出，完整加权界未确认优先权。CHSHRankPlane 至 CHSHSpinThree 七个模块从算符假设证明三维加权平方界、闭球冠推论和任意标签集离散和。[英文证明稿](chsh-three-proof.md) 用投影代替谱条件化，并给出从平方测试恢复单分支的纸笔短证。全仓构建通过（保留 Erdos677 既有警告），12+80+27+20+6+58 项仅标准三公理。Lean MCP 新抽查 reduce、three、cap、weighted_tsum。未枚举。[几何充要性及物理分类](chsh-closure.md) 已在 CHSHCapMerge 至 CHSHSpinReview 等 24 模块接通。任意实内积方向空间下普遍压缩等价于秩至多三且可定向进 45° 闭球冠，也等价于两人各复制任一至多四轴子族都能压缩。Global.universal_iff、universal_iff_four、four_witness 为入口。证明包含显式四维态、独立四轴三阶障碍、超滤子延拓、锚轴定向与 Helly 归约，无预设谱分块。[复核入口](../LeanSmallProblems/CHSHSpinReview.lean) 给出任意宇宙的输入策略与候选压缩策略，有限标签先限制到有限维再重建，故换更大态空间也无法压缩反例。全仓构建通过，[165 项公理检查](../scripts/chsh/Review.lean)仅标准三公理，前期 Lean MCP 抽查通过，未枚举。Strategy 不要求态空间完备，未单独形式化完备化。已整理 [首版英文复核稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/11ce5111277d71d2bbe75037c69ff29abcf9a5ee/notes/chsh-review.pdf)、[TeX](chsh-review.tex) 和[查重与复核说明](chsh-review.md)，证明固定于 4d24ee5。第 3 页左右乘法及第 6 页混合构造内的最优参数为纸笔推导。查重未找到完整同量词先例，三维秩界与正交三轴游戏分离有先例。用户转交的独立 AI 审稿针对 11ce511 的正文，未见致命或重大数学缺口，未联网或运行 Lean。新增 CHSHSpinApprox 的 Strategy.scalar_approx，在原空间和表示中用全标量回复实现 p 倍表，各项误差至多 1−p。新增 scripts/chsh/Statements.lean 打印核心定义和完整类型，脚本输出为 statements.txt 和 axioms.txt。25 模块 168 项仅标准三公理。[18 页第二版](chsh-review.pdf) 与[逐项审稿回复](chsh-round2.md) 固定证明 d5d06cb，补投影与三阶项，采用无正交对时直接翻号的纸笔简化。已核对 [1] 与 [8] 原文并补充克隆、广播与 spin 系统文献。三正交轴反例由早期通用克隆直接推出。[第二版作者自查](chsh-audit.md)及[英文补充](chsh-audit.pdf)固定证明 f2d363b。Paper.classification 用基数维数、逐点算符关系、不同接收者成对标量条件重述四项等价，标签与所有者层级独立。Spin.scalar_threshold 证明有限维张成下全标量最坏误差恰由最佳球冠决定，下续单活动端定量推广。全仓构建、187 项公理输出比对及六模块内核重放通过。2014 年 Kaniewski 等的椭球条件覆盖有限方向全标量几何。未确认完整优先权，第二版及代码尚待独立复核和人工核对。 [单活动端误差](chsh-stability.md)、[第二版研究稿](chsh-stability.pdf)（Lean 3077bae）及[定量证明与查重](chsh-modulus.md)。Lean 已证任意空间和标签基数下截断判据、最优值取得、有限限制与每轴两项归约。新增 14 模块接通不等权接触、四维混合项、近球冠拼接、宽度与下确界，Error.stability 及 from_four 将 D≤64 D₄^(1/18) 加强到 26。全仓构建与 14 模块内核重放通过，原 28 项输出一致，新增 74 项仅标准三公理。第二版复核包解压后复用初稿及依赖缓存，重新构建新增模块、两组输出逐字节一致。定向检索未见完整同量词定理，未确认优先权。[后续五次方界](chsh-fifth.md)及[六页补充稿](chsh-fifth.pdf)（Lean 97eb477）通过双分支响应和夹角敏感的平方误差转移，证明 L⁶w₃⁴ 的分项界及 D≤1200 D₄^(1/5)、d≤22 D₄^(1/10)。退化四轴族下界提高至 ε¹⁰，上界仍为 ε²/2。本轮全仓构建、11 模块内核重放、51 项标准公理依赖与上版输出比对通过。下一步优先缩小退化族幂次差距并查重双分支构造，矩层级仍需独立复核和形式化。 复核包解压后复用依赖与第二版构建缓存，重建 11 个新模块，Fifth、Modulus、Stability 三组输出均逐字节一致。

[第二轮跨学科筛查](cross-domain-candidates-2.md) 已选 A。[两人公平分配](efk-threshold.md) 已完成 Lean 模块 FairDivision。任意允许删除集合族的充要判据、不对称预算精确界（含单侧或双侧零预算）、归一化整数次模反例均已验证。正对称预算时为 4k+3 / 4k+4。专题构建无警告，11 项仅标准三公理，未枚举、未全仓重建。按类别额度的推论仅纸笔，待独立复核和查重。

[多人版](fair-many.md) 已在 FairMany 证明 m≤n+k 时统一删除 EFk 与 PO 可兼得（k≥1），并证明不限 m 的充分条件 residual。专题构建无警告，五项仅标准三公理，未枚举、未全仓重建。[FairFive](../LeanSmallProblems/FairFive.lean) 进一步证明三人至多五件时统一删除 EF1 与 PO 可兼得，含单件同价。专题构建无警告，MCP 和导入后公理检查均仅标准三公理，未枚举。[FairTwoExtra](fair-extra.md) 已统一推广到任意有限正人数 n、正额度 k、m≤n+k+1，含 EF1 的 m≤n+2。关键为等价交换与 no_gap 空位移动。新模块和 FairFive 专题构建通过，两项新定理经 MCP 和导入后公理检查仅标准三公理。未枚举、未全仓重建。EF1 反例至少 n+3 件，尚未确定精确界，待独立复核与查重。

[多空位和新增参与者](fair-blocks.md) 已证明任意空位交换、带假设的 m≤n+k+h 界、n+2k 的不交物品对判据，以及一种将任意两人 4k+4 件实例延拓为有解三人实例的方法。FairBlocks 与 FairPadding 专题构建无警告，八项仅标准三公理。未枚举。一般 n+2k 下界、n+4k+1 上界仍未证明。[最少删除数与人数归约](fair-cost.md) 在 FairCost、FairLift 和 FairPadding 新增超可加权重判据、两档分组和人数归约。m=n+2k 时可用 k+1≤bh≤2k 的分组，允许不交强对不足。若除两人外可匹配到各自严格偏好的高档单件，two_core 在所列条件下保证至 n+4k+1。全仓构建通过（已有 Erdos677 警告），17 项新增结果仅标准三公理，另用 Lean MCP 抽查。未枚举，待独立复核与查重。[无条件分段保证](fair-growing.md) 已在 FairGrowing 模块的 FairMany.guaranteed_goods 中证明所有 n,k≥1 至 n+k−2+⌊√(4k+7)⌋，n²≤k+1 时至 2n+k−2+⌊(k+1)/n⌋。关键为同价交换、两次权重计数、失败包交集上界及排除取等。全仓构建通过，新增 18 项及公开的 charge 仅标准三公理，Lean MCP 抽查通过，未枚举、未独立复核或查重。[补齐交集与交换](fair-exchange.md) 已在 FairReach、FairBoundary 证明任意 n 人 m≤n+4 时统一删除 EF2 与 PO（four_extra），乘积条件放宽到 ar≤k+r（exchange_product），分段公式见 exchange_guarantee。全仓构建通过（已有 Erdos677 警告），24 项新增结果只用标准公理，Lean MCP 抽查通过。未枚举、未独立复核与查重。[空位可达人数与删除预算](fair-source.md) 已在 FairSource、FairShift 和 FairReach 证明任意 n 人 m≤n+6 时统一删除 EF3 与 PO（six_extra）。shifted_product 允许 d≤k、ar≤k+r+1，分段公式见 shifted_guarantee。pool_or_access 解决原单件进入失败包的可达性问题，omit_limit 可一次省去多个起点。全仓构建通过（已有 Erdos677 警告），核查 21 项仅标准三公理，Lean MCP 抽查通过。未枚举，待独立复核、人工核对和查重。n+2k 的首个缺口移至 k=4、m=n+8，关注 g=1、原单件进入失败包及两个例外块混用的情形。

[公平分配查重与弱 PO](fair-literature.md) 核对第三轮 C 的贪心 Lean 证明，属于加性 MMS 有序实例还原。统一删除 k=1 已称 sEF1，Teh 已有两人 k=1 精确界，两人一般正向 4k+3 可较短地从 Chandramouleeswaran–Nimbhorkar 的证明推出。未定位覆盖多人 n+6 与分段界的公开结果，仍不主张首创。受 Jung 的弱 PO 讨论启发，FairWeak 用字典序细化把任意删除族判据、两人不对称精确界和多人分段保证移植到单调估值加弱 PO。全仓构建通过，9 项仅标准公理，Lean MCP 抽查通过。未枚举，待独立复核与人工核对。普通 PO 主线仍是 k=4。

[四人共用一件与普通 EFk 反例](fair-shared.md) 已排除两人达到人均下确界。FairFourBound 的四人 8k+7 件构造给出 ρₖ≤2k+7/4。FairOrdinaryBound 的 Ordinary.counterexample 对普通 EFk 与 PO 也适用，保留归一化整数值、严格递增和边际收益递减。任意 n≥2 的反例上界比原 badSupply 少 ⌊n/4⌋，two_step_gap 排除正预算下连续两次加两人都增加 4k+4 件。观察者人数参数见 FairObservers。全仓构建和 83 项公理检查通过。四人界能否再降、极限是否达到、无条件 n+10 和专项查重均待处理。

[反例拼接、首次失败阈值与人均极限](fair-join.md) 新增 FairRestriction 到 FairPeriod 七个模块。对 n≥2，Bₖ(n) 为首次失败的物品数，已证关于人数次可加，新增一人至多增加 3k+1 件。任意正人口集合的物品、预算区间归约到有限多个人数的同一端点。Bₖ(n)/n 收敛到下确界，有限 a 达到下确界当且仅当充分大 n 满足 Bₖ(n+a)=Bₖ(n)+Bₖ(a)。全仓构建通过，64 项仅标准公理。下一步找更低的人均反例或证明下确界取到。正预算极限数值、无条件 n+10、独立查重与复核仍待处理。

[人数、物品数和预算的联合范围](fair-budget.md) 按多变量方法新增 7 个模块，推广 FairReflow。FairBudgetBox.rim_box 把整段乘积检验压到一个可能在内部的人数，FairPopulation.allBudget_bounds 给出任意人口、物品有上限的真实最小预算上下界。first_diagonal 在 k=5 时把任意人数至多 13 件归约为三人十三件。FairJointBudget、FairBudgetVector 对同一批失败分配全体计数，FairRateRegion 给出补偿参数区间。FairBudgetBalance.pair_budgets 对任意有限 n、m 给出逐目标预算的两两条件，budget_box 允许任意子集独立变化。无条件 n+10 未解，下一步可用最大 Quiet 集限制实际冲突。全仓构建通过，58 项仅标准公理，Lean MCP 诊断和重点核查，专题无 sorry，未枚举，未存档，待独立 AI 复核、人工核对及查重。

[单层替换与共同补偿](fair-layer.md) 新增 12 个模块并推广 FairReturn。FairOneLayer.twice_one_layer（命名空间 FairMany）给出任意 n 的 n+2k，只需恰好 k 件层的单件替换方向一致，等号无需 k+1 件层。mixed_layers 在 m≤n+k+d、2≤d≤k 时允许每人各选 d 至 k 中的一层。FairPackageOrder 允许整包排序。FairOutside.maximal_quiet 给出无排序的统一反例结构，Schedule.shared_stock 将双人单件冲突接到补偿。FairDemandCut、FairRates 另给任意规模的补偿条件与三倍预算界。无条件 n+10 未解，下一步针对 maximal_quiet 的每件外部物品，处理超出下界却未胜过实际包的需求。全仓构建通过，58 项仅标准公理，Lean MCP 重点核查，专题无 sorry，未枚举，未存档，待独立 AI 复核、人工核对和进一步查重。

[两份替代包与共同 Hall 缺口](fair-twins.md) 新增 14 个模块。FairTwinHall.twin_hall（命名空间 FairMany.Growing）在同一组下界上给出至少两位不同的失败主人。每位各有固定分配和两份互不相交的替代包，覆盖全部索要者及任意部分重分配。n+10 时两包合计至多七件。FairTwin、FairBand 给出个人比较门槛及逆序包判据，exempt_owner 允许豁免一人，其余六件严格胜三件即可。FairConsensus、FairPrivate 给出任意 n、m 的 sEF1 及一般 k 与 PO 充分条件。无条件 n+10 未解，下一步追踪替代包切开的持有人及其补包。全仓构建通过，71 项仅标准公理，Lean MCP 核查 twin_hall，专题无 sorry，未枚举，未存档，待独立 AI 复核、人工核对及查重。

[任意部分分配与共同效用下界](fair-owner.md) 在 FairThresholds、FairCritical、FairAllMenus、FairExchange、FairReversal、FairOwner、FairQuota、FairOwnerPacking 和 FairSupplements 中完成。Limited.all_menus 对原保护目标给出极小人群，放宽后恰为所有 Hall 缺口共同支持集的最小者。owner_floors 对任意 n、m 给出同一组效用下界，每人分别有自己的 PO 失败包，其最高真子集价值恰等于本人的下界。quota_bound、owner_packing 合并不同人的见证。任意人数 n+10 的充分条件包括两人各自通过三件对五件的比较、多人短包集中于少数物品、分层反向比较检验。无条件 n+10 未解。下一步用不同包主见证中至多一个大于三件的外部包，研究小包的跨分配重组。共同下界不保证两件上限参考分配的严格提升，不能直接使用 s≥3。全仓 lake build 通过，仅原 Erdos677 警告。Lean MCP 诊断并抽查，32 项仅标准三公理。未枚举，待独立复核、人工核对及查重。

[多人联合保护和首选包交叠](fair-collisions.md) 在 FairRefund 至 FairCollisions 的六个新模块完成。Limited.all_traced 在 h=d−1 时保证任选一人可沿严格路径腾出双件包，reserve_many 和 Limited.coalition 合并多人替代和剩余提升。necessary_collision 在 d≤k、3d≤k+10 下推出同一参考分配的首选包冲突与补品 Hall 缺口，ten_overlap 用于 n+10 的 h=4 层，flexible_tiers 对任意 k 放宽普通三件同价条件，允许 k−d+2 种较差补法。一般 n+10 未解。下一步尝试变换部分分配和补包来消除共同依赖同一物品的冲突，并对 h≤3 使用实际 s。全仓 lake build 通过，保留原 Erdos677 警告。Lean MCP 诊断及抽查，26 项仅标准三公理，未枚举。待独立复核、人工核对及查重。

[闲置物品权重与三件比较](fair-demand.md) 在 FairWeight、FairReserve、FairDemand、FairTiered 完成，并将 FairTrace 和 FairCrowd 的论证拆成可复用引理。m=n+k+d、d≤k，反例中的两件上限 Limited 经全体原双件持有人严格改善后，Limited.residue 迫使失败包余 s≥3 件，至少含 k−d+2s−3 件原闲置物品。necessary_demands 合并严格 Hall 与任意指定一人优先选择。h=d−1 时 Limited.two_triples 迫使两名不同观察者各有三件需求。ten_triples 去掉三件比较条件下的 n−4 层，tiered_surplus 给出分层估值应用。首选包交叠与联合保护的后续见上条。全仓 lake build 通过（保留原 Erdos677 警告），Lean MCP 诊断和抽查，28 项仅标准三公理。未枚举，待独立复核、人工核对及查重。

[多包换手和严格 Hall 条件](fair-crowd.md) 在 FairTrace 至 FairCrowd 的七个模块完成。mixed_source 和 Scene.free_gap 借严格改善路径排除任意个例外包的一类失败。m=n+k+d、0<d≤k 时反例迫使每个两件上限 Limited 可达且多件包数 h<d。necessary_crowd 得到严格 Hall 必要条件，peel_surplus 可逐轮排除单件，matching_bound 的跨组物品只计一次。favorites 允许并列最爱互异匹配，保证 2n+k−1，n≤k 时可到 2n+k。后续的 h=4 三件判据见上条。全仓构建通过（原 Erdos677 警告保留），Lean MCP 抽查，33 项仅标准三公理。未枚举，待独立复核、人工核对及查重。

[任意人数 n+8 与一般 k 的乘积界](fair-descent.md) 在 FairRim 至 FairSurplus 完成。eight_all 无条件证明任意有限正人数 m≤n+8 的统一 EF4 与全局 PO，允许不可比包同价。peak_surplus 对 0≤d≤k，取 t=min(n−1,⌊(d+1)/2⌋)，t(d+1−t)≤k+2 就能保证 m≤n+k+d。rim_guarantee 解除平方根界 4k+11 的人数限制，product_step 证明两族参数比 singleGuarantee 多一件。关键是 balance_all 迫使两例外各 d 件，Scene.shorten 沿环缩短至少一个，Trim.optimize 保留一例外重启并下降。k=d=4 且有闲置时另用 Shelter.release、Active.unwind。下一步处理多于两个例外和计数未饱和的情况，任意人数 k=5 的 n+10 待解。全仓构建通过（保留 Erdos677 警告），Lean MCP 核查，68 项只用标准公理。未枚举，待独立复核、人工核对及查重。

[多单件匹配和循环交换](fair-routes.md) 已在 FairRoutes 至 FairGroups 的十个模块完成。eight_groups 只需任一单件匹配下，共同可接受单件的图有至少三个连通分量，即得任意人数 m≤n+8 的统一 EF4 和全局 PO。eight_deficit 用三件上限 Good 的单件匹配缺口，eight_routes 包括任一可达 Best。关键是 two_paths、expand_roots、Relay.reroute 和 turn_count。若有反例，Limited.two_roots 迫使每个三件上限的受限最优从至多两个多件起点可达全体，Best.inaccessible、Best.two_blocks 却迫使每个无上限 Best 有不可达单件群和两个合计八件的多件包。后续已用保留一个例外包的方法证明一般 n+8，见上条。全仓构建通过（保留原 Erdos677 警告），Lean MCP 核查，59 项仅标准三公理。未枚举，待独立复核、人工核对和查重。

[替代包和空位的联合重组](fair-joint.md) 在 FairJoint、FairPatch、FairPivot、FairRelease、FairStill、FairClose、FairSingle 完成。four_twelve 无条件证明四人至多十二件统一 EF4 和全局 PO。single_product 允许乘积在 a=n 或 n−1 取等。n≥4、(n−2)²≤k+2 时有 m≤n+k+min(k,⌊√(4k+11)⌋−1)。single_guarantee 与旧界取较强者，另有一般单调弱 PO 和分离覆盖版。关键是 LocalBest、Route.joint 预留整包后同时安排替代包和单件、rotate 在无人接手时沿环释放物品，以及重新优化后最小化满包数。未解决一般 n+8、n+2k。多个特殊单件的后续见上条。全仓构建通过（原 Erdős #677 警告保留），Lean MCP 核查主结论，47 项只用标准公理。未枚举，待独立复核、人工核对和查重。

[单件换手与多人归约](fair-detach.md) 在 FairDetach、FairRestart 及 FairCap、FairFrontier 完成。Capped.gap_safe 允许留空一人且不要求完整。detach 从缩小问题的 Seed 同时分离多位单件持有人，最终 PO 允许特殊物品任意换手。detach_product、detach_surplus 从 Best 的失败包自动构造 Seed。detach_eight 对任意 n、m≤n+8，若有一个 Best 中所有单件持有人都严格偏好自己单件胜过任意至多三件普通物品（原多件包至少四份时只需两件），则统一 EF4 与 PO 成立。singleton_alternative 给出下一族反例的必要条件，四人十二件每个 Best 的唯一单件持有人必须接受某个普通双件或三件包。四人十二件已由上面的联合重组无条件解决。全仓构建及 Lean MCP 检查通过，28 项只用标准公理。未枚举，待独立复核、人工核对和查重。

[受限分配与多人新下界](fair-frontier.md) 在 FairCap、FairFrontier、FairThree 无条件证明三人十一件统一 EF4 和 PO，以及 n≥3、(n−1)²≤k+2 时 m≤n+k+min(k,n−2+⌊(k+2)/(n−1)⌋)。其余参数沿用 shiftedGuarantee。关键是用旧 Best 的失败包构造每份至多 r 件且严格胜过所有单件的起点，在可行分配中受限优化，优先给可能嫉妒原包的人加物品。另证一般单调估值弱 PO 与集合覆盖版本。one_singleton 对下一族给出原单件保留，四人十二件只剩 7、2、2、1，单件位置变动已在后续联合重组中解决。全仓与 Lean MCP 检查通过，28 个公开结果只用标准三公理。未枚举，待独立复核、人工核对和查重。以下三人最大包条目为历史进度。

[分别留空的重组证明](fair-rematch.md) 在 FairRematch 证明任意人数的 rematch_safe、rematch_cost，与覆盖的 rematch_corner、forced_corners。FairShift 提取 Best.edges。三人 m=3r+2、k=2r−2、r≥3 若无解，则每个 Best 都无单件且最大包恰为 r+1，任一完整 PO 弱改善须将该大包持有人的原包分成 r−1、1、1。三人十一件原包必须四件，最终 7、2、2 各拿其中 2、1、1。含同价，尚未排除这种残余情况。下一步可尝试受限包大小的极大化，须重新证明单件与交换条件。全仓与 Lean MCP 检查通过，导入后 34 项仅标准三公理。未枚举，待独立复核、人工核对与文献优先权确认。

[任意有限参数判据](fair-cover.md) 在 FairCover 证明按个人下等值集表达的任意规则与全局 PO 的普遍相容性，等价于分离覆盖存在合格的可重组分配。允许同价，反向可构造整数估值，也可保序转为归一化次模反例。[n+8 件的形状限制](fair-eight.md) 在 FairEight 等模块证明 product_reduction 和 eight_reduction。k=4、m≤n+8 时可选完整 PO 分配，若统一 EF4 失败，仅有一包需第五次，且多件包仅可能 6、2、2、2 或 7、2、2，其余份额任删一件后所有人严格偏好自己。三人十一件只剩 7、2、2，原单件进入失败包的问题已在可达分支解决。k=4 无条件 n+8 和一般 n+2k 均仍未解决。全仓构建通过，五模块 65 项仅用标准公理，Lean MCP 抽查通过。未枚举，待独立复核、人工核对和查重。

用户希望以后找形式化论文时扩大到数学以外的学科，包括算法和理论物理。筛选原则见 [AGENTS.md](../AGENTS.md#寻找可形式化的论文)。[第一轮跨学科筛查](cross-domain-candidates.md)：首推 Anderson 等加权 MED 尾界，快速试题为 Chouldechova 式 (2.4)。Pleiss 等 Theorem 1 的 distinct 含义需核对，已用有理数验算候选反例。此前优先选 C，B 暂缓。

[新选题：MED 合并](med-merge.md)：重查 A 的预印本 v2，构造定理 5 式 (8) 反例（4 > 7/2，固定算例已复算），推导合并树最优分母、整数权固定减计数次数的精确极值及引理 3 扫描间隔修正。已立项。[精确极值复核](med-extrema.md) 已核 IMC 正式版 Theorem 3.1、Lemma 2.1，纸笔推导固定树形、异构表按接收表次数的极值、取等判据、至多两表达到最坏值及单流误差与扫描同时取极值。四个固定算例通过，未枚举、未写 Lean。优先继续查重与独立复核，暂不写论文或开展大规模形式化。

[校准与等成本](calibration.md)：已完成 LeanSmallProblems/Calibration.lean。宽解释有反例，窄解释成立，对固定基准率下所有有限加权分布给出行列式充要判据。据用户转述，另一 AI 复核 6498a49 源码后建议处理同分合箱。已新增 [CalibrationBounds](../LeanSmallProblems/CalibrationBounds.lean)，覆盖按分数校准、定理 9 宽解释反例、近似界、精确校准下最优常数与多群体非零子式判据。两模块专题构建通过，抽查仅标准三公理，未全仓重建、未搜索枚举。英文六页工作稿留在会话工作区，含一般分布、部分比较图和固定数据的纸笔推导。据用户转述，另一 AI 复核了 a94d98d 的源码和数学推导，未独立编译或审稿。

[第二轮研究](calibration-lp.md)：CalibrationLP 已证明同分合箱下可实现性、统一 LP 上界等价、均值偏差等价与给定对偶证书。专题编译通过，纸笔补充全方形最小校准偏差及固定容差二阶锥表示。[总表](calibration-round2.md) 含图论与归一化设计。CalibrationDesign 的十项标量结论专题构建通过。十二项初筛和文献对照已记录，新增部分待复核。工作区保留六页初稿和十三页英文修订稿的 PDF、LaTeX 及复核包，未将稿件上传 GitHub。据用户转述，另一 AI 对 3211955 做了源码与推导复核，未编译、未读 PDF。

[核心复核](calibration-core.md)：定理 4 有限分布全方形公式及三行取等、几何界刚性与严格区域支持的两个 Lean 专题均已构建通过。完整最小支持和唯一性分类见纸笔笔记。CalibrationMinimax 已接通定理 6 两类政策存在性与分布全称量词，专题构建通过。另有固定政策值函数精确线性区间的纸笔推导。第三稿收到用户转述的 AI 复核。第四稿补算例与图示，修正统计段落。新增 score_criterion 和 score_narrow，在隔离目录从源码重编七模块并检查 47 项公理依赖。第五稿候选版已复核数学与 16 条书目，另有一页摘要，4 条文献未取得完整原文。七模块与 317bb0f 相同，沿用 47 项记录。稿件与复核包仅在会话工作区。详见核心复核，待人工核对，未确认原创性。当时暂缓其他选题，不宣称首创，不联系作者、不存档、不投稿。

致 Geoff Pleiss 的邮件已起草，未发送。

## 仓库现状
- Lean 4 + Mathlib（v4.37.0-rc1）项目，之前的七题已通过 `lake build`。唯一的 `sorry` 是开放问题 `erdos_677` 本身。
- 原有八个题目（新增校准专题见上），主要定理都只依赖 `propext`、`Classical.choice`、`Quot.sound`：
  - `LeanSmallProblems/RingPatterns.lean` 和 `LeanSmallProblems/RingPatterns/`（OpenAI Codex，Zenodo v1.4 之后）：用户将范围扩大到整篇。Villegas arXiv:2612.25891v1 的定理 1、引理 2、3、定理 4、推论 5 和计数已完成。`lake build LeanSmallProblems.RingPatterns.Appendix` 通过，45 个声明公理检查通过，证书重建一致。邮件可注明附录 B 的外部交叉核对已完成。对 ℤ/9ℤ 和 𝔽₃ × 𝔽₃ 的乘法表各穷举 25,621,596 个五格子集，展开观察顺序后分别得到 59,446 和 59,686 种有序图案，交集 59,206 种。两个集合均与分类结果逐项一致。此项由外部程序完成，今后枚举前按 AGENTS.md 先征得用户同意。证明差异见 README。据用户提供的报告，另一 AI 已独立复核 `f1487be` 的 RingPatterns.lean（定理 1 的 p = 2 分支），其余模块待复核。按用户要求，独立 AI 复核情况记入 README，邮件默认省略。
  - `LeanSmallProblems/CusickBaseTwo.lean`：arXiv:2612.12249，见下文第三轮选题记录。
  - `LeanSmallProblems/Erdos677.lean`：Erdős 677 的部分结果（k ≤ 2、k = 4、边界情形 m = n+k、≥/> 两种写法等价）。这条线已结束，笔记 `notes/erdos677.md`。
  - `LeanSmallProblems/Erdos216.lean`：Horton 定理（k ≥ 7 时 g(k) 不存在）。笔记 `notes/erdos216.md`。
  - `LeanSmallProblems/CyclotomicGap.lean`（约 2700 行）：arXiv:2611.22795（Qi-Yang Zheng，分圆多项式最大间隙）**全部带编号的结果**：Prop 2.1、Lemma 2.2、Thm 1.1、Cor 1.2、Thm 4.1、式 (5.1)、Prop 5.1、5.2、Example 3.1、4.2，以及 Ambrosino–Hong–Lee、Zhang 两个猜想。Example 4.2 第三句用显式计算的 Φ₁₉₅（`decide +kernel`，不用 `native_decide`）。未形式化的只有两处无编号评注。笔记 `notes/cyclotomic-gap.md`；Python 核对脚本 `scripts/cyclotomic_gap/check_gaps.py`（共 5998 组）。
  - `LeanSmallProblems/PowerSemigroup.lean`（约 1840 行，2026-12-08 初版，2026-12-15 按 v2 更新）：arXiv:2611.40845（Li–Tringali–Wang，消去半群的幂半群同构）v2 全部带编号的结果（含一般 m ≤ n 的 Prop 2.3、只需一边可消去的 Lemma 3.1 / Thm 3.2 / Cor 3.3），v1 的结果也保留。说明在 README 的对应小节。
  - `LeanSmallProblems/ClassSizeProduct.lean`（约 1200 行，2026-12-08）：arXiv:2612.10552（Harouni，共轭类大小之积的下界 / Hida–Kiyota 不等式）。类大小一侧全部无条件证明；特征标一侧是条件定理（次数平方和公式等作为假设 `IsDegreeFamily`）；Cor 3.3 未做。
  - `LeanSmallProblems/TephnadzeLemma.lean`（约 470 行，2026-12-08）：arXiv:2612.06367（Karlovych，Tephnadze 单位根和引理的最优常数 2/ln 2）全部结果，含最优性（`IsLeast`）。
- README：三行的"使用模型"和"人工核对"已按用户要求填写。CyclotomicGap 的独立复核据用户告知在另一个会话中进行，仓库里没有记录（README 已注明）。注意：那次复核早于 Example 3.1/4.2 的加入。
- Zenodo 存档（README 顶部有表）：v1.4 DOI 10.5281/zenodo.25243807（提交 `9f27cd8`，2026-12-15，arXiv:2611.40845 按 v2 更新）；v1.3 DOI 10.5281/zenodo.25010068（提交 `34406bd`，2026-12-09，新增 2612.12249）；v1.2 DOI 10.5281/zenodo.24989354（提交 `1d3c2ec`，2026-12-09，新增 A、B、C）；v1.1 DOI 10.5281/zenodo.24717597（提交 `2bec90f`，含 2611.22795 全部例子）；v1.0.0 DOI 10.5281/zenodo.24714306。元数据 `.zenodo.json`，作者 WSGMReallyAi，Apache-2.0，含 AI 使用说明。

## 进行中 / 待用户决定

- Villegas：邮件已起草。GitHub v1.5 已正式发布，标签指向 `f1487be`。待核实 Zenodo 版本 DOI 后更新 README。中英文模板已统一为固定提交的 `.lean` 文件链接，默认从文件开头打开，单独提供链接时也按此规则。

1. **给 Zheng 的邮件**：用户已本人发出（2026-12-03）。收件地址 zhengqy29@mail2.sysu.edu.cn。
   - **Zheng 已回复**（2026-12-08 用户告知），用户也已回信。回信内容不记录在本仓库（本仓库公开）。
   - `cyclotomic-extremal-gaps` 的 `formalization.yaml` 来源说明和 README 只写"作者已回复"（并注明这不代表作者审阅或认可了 Lean 代码）；`author_endorsement` 仍为 `other`。用户要求不写对回信的评价，因为这些文件公开（2026-12-08，提交 `73ba737`，在 `claude/palomer-handoff-7pepwi` 分支，已推送，通过 v0.4 schema 校验；之前的提交 `64fa75f` 的说明里还有旧措辞，没有改写历史）。
   - 署名：用户确认继续用 `WSGMReallyAi`（2026-12-08）。
   - 2026-12-09：用户误点"创建 PR"，在 `cyclotomic-extremal-gaps` 开出 PR #1（`claude/palomer-handoff-7pepwi` → `main`）。按用户要求已关闭（GitHub 不能删除 PR），没有合并，分支保留。是否合并 Palomar 分支仍待用户决定。
   - 用户的结论："找新论文 → 形式化 → 联系作者"这条路线效果好，继续找论文。
2. **formal-conjectures PR #6775（Erdős 216）**：用户在下面评论过（只有这一条评论，没有 fork、没有 commit）。PR 仍开放未合并，标签 `erdos-problems`、`formal-proof`、`awaiting-author`。`formal-proof` 不是自动化加的，大概是维护者看到形式证明后手动加的，在等 PR 作者 AItoBit 修改。
3. **Palomar 条目**（`notes/palomar.md`）：两个独立仓库已按 PalomarTemplate 布局准备好（2026-12-03），**尚未提交到 Palomar**：
   - [WSGMReallyAi/erdos-216-horton](https://github.com/WSGMReallyAi/erdos-216-horton)：Horton 定理，3 个对外定理（`horton`、`cardSet_eq_empty`、`erdos_216`），定义照抄 PR #6775；
   - [WSGMReallyAi/cyclotomic-extremal-gaps](https://github.com/WSGMReallyAi/cyclotomic-extremal-gaps)：arXiv:2611.22795 全部编号结果，26 个对外定理；
   - 两者都在 `claude/palomer-handoff-7pepwi` 分支（还没合到 main）。Challenge.lean 只 import Mathlib，所有 Lean 文件都是 module；本地 `lake build`、`validate-formalization.rb`、`verify-comparator.sh`（Lean 内核 + nanoda + con-ron）全部通过；另做了负面测试（改 Challenge 的定理或定义，comparator 都会报错）。
   - `formalization.yaml` 作者和维护者写的是 `WSGMReallyAi`（GitHub 名；用户 2026-12-08 确认就用这个），AI 写在 `automation.methods`，`review.status: agent-reviewed`。
   - 提交必须由用户在 submit.palomar-registry.org 填仓库和完整 commit SHA、用 GitHub 登录；审查结果出来后由用户决定是否注册。
4. **formal-conjectures 贡献调查**（`notes/fc-contrib.md`）：带误形式化标签的开放 issue 只有 17 个，几乎都已有 PR 或已认领，没有现成的小修复可接。要贡献得自己审计新问题。该项目遵循 Mathlib 的 AI 规定：PR 描述必须说明 AI 使用，贡献者要能不借助 AI 解释每个设计选择，不要用 LLM 写评论。
5. **open-math-agents**：查过，三类结果都没有对应的未解题（677 的 k=4 已被别人证掉，216 和 arXiv 论文不在题库）。暂不投稿。（2026-12-09 又按用户要求筛了一遍开放题：`notes/oma-open-screen-2026-12-09.md`。结论：没有可做的简单开放题，不建议作为主要方向。）
6. **第二轮选题**（2026-12-08）：`notes/arxiv-candidates-2026-12-08.md`。推荐 2611.40845（消去半群的幂半群同构，可完整形式化），其次 2612.10552（Hida–Kiyota 类大小不等式）、2612.06367（Tephnadze 引理最优常数）。乘子猜想反例已有 atlas-lean、trureturing 在做，已排除。
   - 用户选了 A，然后 B（2026-12-08，用户去睡觉，小决定由 Claude 自己做）。
   - **A 已完成**：`LeanSmallProblems/PowerSemigroup.lean`（约 800 行），Lemma 2.1、Lemma 2.2（n = 4）、Prop 2.3、Prop 3.1、Thm 3.2、Cor 3.3、Examples 1.3、1.4 全部证明，只用标准公理。动手前又查过一次 GitHub，没有先例。
   - **B 已完成**：`LeanSmallProblems/ClassSizeProduct.lean`。动手前又查过一次 GitHub，没有先例。
   - 用户随后要求再做 C（2612.06367，Tephnadze 引理的最优常数），做完 C 就停，等用户确认。
   - **C 已完成**：`LeanSmallProblems/TephnadzeLemma.lean`。动手前又查过一次 GitHub，没有先例。
   - **独立复核**：用户在另一个新会话里让一个独立的 Claude 实例复核了 A、B、C，该实例认为定义和陈述都没有问题（2026-12-08，用户告知；本仓库没有该次复核的记录）。README 三行的"人工核对"列已相应更新。用户没有逐行审阅 Lean 代码。
   - **给 A 作者的邮件**：用户要求起草（2026-12-08）。邮件是用户的私人信件，正文不放进本仓库（给 Zheng 的邮件也没放）；由用户本人发送。邮件里提到 Prop 2.3 按原文陈述缺一个条件（反例 S = (ℤ, +)、D = {{0}}），代码链接用 v1.2 的 DOI 和提交 `1d3c2ec`。已发出；作者已回复（2026-12-10 用户告知）。回信内容不记录在本仓库。
     - **v2**（2026-12-14 上 arXiv，作者来信告知）：v1 Prop 2.3 的问题已修正（删去该命题，Thm 3.2 加覆盖假设）。核对 v2 时发现 Prop 2.2 末句 "C 是单点集 ⟺ N_D(A, BC) = 2" 只有一个方向成立（反例 S = (ℤ, +)、D = P_fin(ℤ)、A = {0,1}、B = {0..4}、C = {0}），不影响主结果；另一个会话的检查也指出了同一处。回信已起草（2026-12-15，指出这一处），由用户本人发送。
     - Lean 已按 v2 更新（2026-12-15）：`prop_2_2`、`prop_2_2_eq_singleton`、`prop_2_2_converse_counterexample`、`prop_2_3_v2`（Fibonacci 计数自证）、`lemma_3_1`、`theorem_3_2_v2`、`cor_3_3_large_v2`、`cor_3_3_finitary_v2`、Examples 1.5、1.6 的补充；标准三公理，无 sorry。`.zenodo.json` 已更新。
     - Zenodo v1.4 已发布（2026-12-15，已用 GitHub API 确认不是草稿，tag 指向 `9f27cd8`），README 存档表已更新。给作者的回信改为一封：指出 Prop 2.2 的问题并附 v1.4 DOI 和固定提交链接，已起草（2026-12-15），由用户本人发送。
     - v2 新增陈述已由另一个 Claude 实例复核（2026-12-15，据用户告知，在另一个会话中进行，在提交 `9f27cd8` 上重新编译并检查公理，未发现问题）。该实例改了邮件措辞；邮件已由用户本人发出（2026-12-15）。
   - **给 C 作者的邮件**：用户要求按同一格式起草（2026-12-09），同样不放进本仓库，由用户本人发送；代码链接同样用 v1.2 的 DOI 和提交 `1d3c2ec`。形式化中没有发现论文陈述有问题。
   - **给 B 作者的邮件**：用户要求按同一格式起草（2026-12-09），同样不放进本仓库。论文里没有作者邮箱，网上也没查到可确认的地址，请用户在 arXiv 摘要页用 "view email" 查。
   - 写邮件的规则和格式见 [`AGENTS.md`](../AGENTS.md) 的"给论文作者写邮件"一节（2026-12-09，用户要求）。
   - A、B、C 是否做 Palomar 条目，等用户决定。
7. **Hilton 猜想论文评估**（arXiv:2611.37859，2026-12-09）：`notes/hilton-2611.37859-assessment.md`。只评估没写证明。要点：Hilton 猜想已由 2611.12199（Peng–Yan–Zhao）先证，并已在 rainwangphy/aftd-platform 形式化；本文 Theorem 1.2 的主要情形也已在那里形式化；没人做的是 Theorem 1.4。全文可无条件形式化（只依赖 Mathlib 已有的 Harris–Kleitman），估计 3500–5800 行、4–6 个会话，§5 风险高。做不做、做哪几期，等用户决定。用户已决定放弃（2026-12-09），改为找更新的论文。
8. **第三轮选题**（2026-12-09 的 arXiv 列表）：`notes/arxiv-candidates-2026-12-09.md`。候选：2612.12249（Tarłowski，Cusick 不等式只在二进制成立；b ≥ 3 部分可无条件完成，约 1 个会话）、2612.12832（Zhang–Ma，Tărnăuceanu 循环子群图猜想；依赖 Amiri 双射定理，只能条件形式化）、2612.13067（Newton–Yang，N(C_n) 公式；依赖 Gao 等的界）。A、B、C 的重复检查已复查（2026-12-09），没有发现别人的形式化。用户选了 2612.12249。**已完成**（2026-12-09）：`LeanSmallProblems/CusickBaseTwo.lean`，约 1650 行；b ≥ 3 部分无条件，b = 2 部分以 Cusick 猜想 (1.2)、(1.3) 第二部分为显式假设；无 sorry、无 native_decide，标准三公理；尚未人工核对；另一个 Claude 实例复核了定义和陈述，未发现问题（2026-12-09，据用户告知，在另一个会话中进行）。已进入 Zenodo 存档 v1.3（DOI 10.5281/zenodo.25010068，对应提交 `34406bd`，release 2026-12-09 发布）。给作者的邮件：已发出（2026-12-09，用户本人发送；只发到论文所列的学校邮箱）。2612.13067 用户决定暂不做。Gao 等人上下界的评估已写进候选笔记（2026-12-09）：A_m 公式、下界构造可以初等完成；B ≤ A + 1 不初等，但 Newton–Yang 的 Thm 1 可以绕开它；上界和 (1.3) 出自 Gao 等 II（JNT 241），原文无公开版本，没读到，难度无法判断。按用户要求停在这里，没有写 2612.13067 的 Lean。

9. **OpenAI 的 `openai/math` 仓库**（2026-12-15 查看，提交 `d8a83e9`）：12 月 11–14 日发布了"算术张量几何"（arithmetic tensor geometry）系列，声称给出 Schanuel 猜想、abc（含显式常数）、Dedekind zeta 的扩展黎曼猜想、Beal 猜想（从而 FLT）等的证明，并配有 Lean 库 `lean/OAI`（约 21 万个 .lean 文件，Lean v4.34.1，Mathlib `d13f23b`，Apache-2.0；`OAI/` 下没有 `axiom` 声明和 `native_decide`，有 5 个文件含 `sorry`）。社区独立核查还在进行，本项目没有核对其证明。对本项目的意义：不是通用的证明加速工具；可能的用处是将来把依赖 RH/GRH/abc 等的条件定理改成依赖其 Lean 库（需先解决版本差异，并在 README 如实标注依赖）。另：`OAI/RepresentationTheory/FiniteUnitary/Characters.lean` 的 `sum_dimension_sq` 在"给定两两不等价、个数不少于共轭类数的不可约表示族"前提下证明次数平方和公式，但不证明这样的族存在，所以还不能把 B（2612.10552）的特征标部分变成无条件。

## 规则（AGENTS.md 和用户要求）
- **arXiv 每日筛选同时记录论文里提出的开放问题**（用户要求，2026-12-09）：读论文时，把文末或文中的 Question / Problem / Conjecture 记进候选笔记。优先记"可能被小反例推翻"的问题，即可在有限对象里穷举、找到反例后能用内核 `decide` 验证的那类。记录时注明：原文出处、问题是否已被后续工作回答、Lean 陈述大概怎么写。冷门问题来源（不在 formal-conjectures / OMA 里，2026-12-09 核对过 OMA 题库）：AIM Problem Lists（aimpl.org）、Dniester Notebook、Sverdlovsk Notebook、The Open Problems Project（计算几何）。Open Problem Garden 已以链接形式收入 OMA（351 条），不算冷门。
- 中文交流；改动直接提交并推送到 `main`（会话分支也推一份，否则停止钩子会提醒）。
- **给 Google 项目（如 formal-conjectures）的 commit**：作者和提交者都用用户本人签了 CLA 的身份（邮箱开始前问用户，不写进公开仓库），**不加** `Co-Authored-By: Claude` 和 `Claude-Session` 尾注，AI 使用写在 PR 描述里。本仓库的 commit 照常加 Claude 尾注。
- 只用标准公理，不用 `native_decide`、不加 `axiom`；可信度如实标注。
- 不对外发布任何东西（PR、评论、邮件、注册条目），除非用户明确要求。
- 不把未核实的说法写成事实；和仓库记录冲突时先问用户（本会话两次这样做过：216 复核日期、677 边界情形先例）。
- 抓取外部网站要限速，遇到 429 就停。

## 环境提示
- SessionStart hook 自动装 elan、拉 Mathlib 缓存；冷启动时第一次 `lake env lean` 可能要 8–9 分钟，之后几秒。
- `gh api` 只能直接访问本仓库；其他公开仓库用 `gh api search/issues`（查询必须带 `is:issue` 或 `is:pull-request`），文件用 `git clone --filter=blob:none` 或 raw.githubusercontent.com。GitHub 网页 PR 页面经 web-fetch 常返回 500。
- `gh pr` 等 GraphQL 命令被代理拒绝；无法替用户 fork 或开 PR。
