# 有序 top-k 的有限选民统一定理与两遗漏上界 92/25

继续研究 [Sun–Zhu v2 §6 第一问](https://arxiv.org/pdf/2607.03564v2#page=7)。n 是候选人数，每张票有序列出 k 名不同候选人。上榜者在未上榜者之前，两名未上榜者之间没有已知比较。距离允许相等。本文所有有限小数均为精确有理数。

**两个适用范围。** 第 1 节对任意 n≥1、0≤k≤n 和 D≥1，完全消去统一失真保证中的选民人数，并证明任意非负实数权重不会增大最优最坏值。第 2 节起每票恰漏两人。对 n≥5 和任意有限选民集，证明

    W_k(n) = W_k^bias(n) ≤ 92/25 = 3.68。

对每份报告及其非负实权重，存在同一名赢家 w，对每个一致伪度量及每个候选人 o，

    Σ_i m_i dist(i,w) ≤ (92/25) Σ_i m_i dist(i,o)。

权重 m_i 可为零，也不必有理或归一化。没有最优成本为正的假设。相较[上一个统一上界](top-k-pack.md)，降低了 1/100。距 11/3 还差 1/75。四人、每票漏两人的精确值 1+2√2 更大。没有给出五人起的最小常数，也没有解决两遗漏时每个规模的 polar 等价性。

## 1. 一般 k 下三个命题等价

对合法报告 b，定义 I(b,x) 为所有已知比较 u 在 v 前时 x_u−x_v 与 0 的最大值。Z(b,x,w) 为 w 自身及报告明确排在 w 后的所有名字中的最小半径。令 λ=(D−1)/2。下面三项等价，见 [Stride.dual_iff、weighted_iff](../LeanSmallProblems/TopKVoting/WeightedVote.lean)。

1. 任意有限非空的等权选举都能保证 D。
2. 给每个潜在赢家 w 各自指定一行非负实半径 x_w，要求每行至少有一个零。对每个这样的矩阵，存在一组 p_w≥0、Σ_w p_w=1，使得对每一张合法的单票 b 都有

       Σ_w p_w [Z(b,x_w,w) − λ I(b,x_w)] ≤ 0。             (1)

3. 任意有限非负实权选举都能保证 D。权重在选人前给定。赢家先于距离和目标选出。

**1 推 2。** 若某个矩阵不存在这样的 p，把括号内的量看作一张票上的 n 个实数测试。[Ballots.alternative](../LeanSmallProblems/TopKVoting/Image.lean) 给出一份共同的有限等权报告，使每一列总和都严格为正。这同 [Joint.test](../LeanSmallProblems/TopKVoting/Joint.lean) 和 [Flow.single、winner](../LeanSmallProblems/TopKVoting/Flow.lean) 矛盾。

**2 推 3。** 给定报告及权重，若每个 w 都有一行令其加权测试总和严格为正，将这些行组成矩阵。先按 p_w 再按 m_i 求和，所得严格正数由 (1) 至多为零。因此存在一个 w，对所有合法半径都通过加权测试。任取一致距离和目标 o，令 x_a=dist(a,o)。三角不等式和距离比较给出

    I(b_i,x) ≤ 2 dist(i,o)，
    dist(i,w)−dist(i,o) ≤ Z(b_i,x,w)。

乘以 m_i 求和即得目标。3 推 1 只需取所有 m_i=1。

这里 (1) 的 p 只依赖半径矩阵，不能分别为每张票挑选。它是排除同时严格失败的对偶证书。定理给出的赢家仍是确定性的。矩阵允许每行的零点、其余半径都独立变化。这个等价刻画没有让半径矩阵的取值变成有限集。

## 2. 任意实数分配只选一次赢家

以下 k=n−2，取至少三人的集合 S。每张票在 S 中都有首选。给每张票的两名遗漏者任意非负分配，和为 1，其余人取零。记为 r_i(w)。不同张票完全独立。若按每票 D 份的整数副本表示，则每一副本记账给一名遗漏者，另一人补在最后。把每张票在 S 中的首选复制 D 枚票签，每个副本删一枚自己最不喜欢的剩余票签，最后删到 w。

[Stride.routing](../LeanSmallProblems/TopKVoting/Split.lean) 对任意正整数 D 和每票任意整数分配证明存在同一个 w，使得对所有符合该分配的记账参数 (p,B,d) 都有 [Pack.Ticket](../LeanSmallProblems/TopKVoting/Pack.lean)。记账参数的含义是存在非负 R_i、E_i 满足

    r_i(w) ≤ R_i+E_i，R_i ≤ p·1[w 未列出]，
    平均 R_i ≤ B−d，平均 E_i ≤ d。

这里的 p 是单票限制，和第 1 节的对偶权重无关。

**任意实数分配也成立。** 每票将第一名遗漏者的份额乘 D 向下取整，剩余份额给第二人。每人每票至多多记 1/D，故原分配允许 (p,B,d) 时，新分配允许 (p,B+1/D,d+1/D)。在所有正整数 D 下，有限集 S 中至少一人 w 可在任意大的 D 上重复选出。固定这个 w 后，再固定任何允许的参数和任意票签检验。新旧检验右侧仅差 X/D，其中 X 是该检验固定的非负尺度。若原检验失败，取足够大的 D 即矛盾。见 [Stride.real_routing](../LeanSmallProblems/TopKVoting/Continuous.lean)。

同一个 w 对全部检验成立。这里取极限的是不等式，未要求用有限副本精确表示无理比例。以下证明 3.68 只用固定的 200 份，选民权重的推广则独立地来自第 1 节。

## 3. 在任意长度的环上同时分配

本节回到等权选民。设 L=1.34，f(s)=1−L+Ls。t_a 是上榜率，h_ab 是明确将 a 排在 b 前的比例，q_ab 是共同遗漏率。记 m_a=1−t_a。真实失败边 a→b 要求 (1+L)t_a≥1 且存在以 b 为零点的半径使 a 严格超过 1+2L。取极小非空内部人人有出边的集合 S，事先给每人固定一个内部后继 g(a)。极小性保证选定边成一个简单环，至少三人。S 外把 g 延拓为恒等映射即可。

由[前面的路径论证](top-k-ring.md)，所有环上成员均有 t_a>0.507。具体地，若最低覆盖率不超过 0.507，就满足 Bridge.light 的三项不等式。对该参考人的弱比较可沿环反推，和 RingCut.crossing 矛盾。见 [floor_bound](../LeanSmallProblems/TopKVoting/Stride.lean)。

对不同的 b,w 定义请求 b→w，表示 b 为 w 承担额外份额。请求独立于真实失败边。它要求存在第三人 a 满足

    g(a)=b，h_ab≤0.156，q_bw>0.099，
    0.3<h_bw<0.38，h_wb>0.44。                              (2)

有至少一个这样请求的 b 称为中间人。满足 3h_{a,g(a)}<m_a 的人称为捐助者。对每对不同的 u,v，按表中第一项适用的规则确定 F(u,v)。

| 条件 | F(u,v) |
|---|---:|
| v 是捐助者 | 0 |
| u 是捐助者 | 25 |
| 存在请求 u→v | 11 |
| g(u)=v 且 h_uv≤0.156 | 6 |
| 其余 | 0 |

当某票漏 u,v，记给 u 的份数为 100+F(u,v)−F(v,u)，剩下记给 v。每票始终是 200 份。一个人可同时出现在多项关系中。这张表解决同一遗漏对上可能出现的冲突。见 [offer、balance、shared](../LeanSmallProblems/TopKVoting/Split.lean)。

对上述同一次分配选票签赢家 w。由于任何人最多承担 125/200，票签支持估计 h_{w,g(w)}≥m_w−B≥0.375m_w 排除了 w 是捐助者。余下分为三类。

### 3.1 中间人为什么有足够的上榜率

若 w=b 是中间人，固定一份 (2) 的证明 a,b,v，其中 v 为受益人。b 最多承担 111/200。漏 a,b 时，由 h_ba≥1−q_ab−h_ab>0.35，反向不能触发 6 份转移。h_ab≤0.156 排除反向请求。因此 F(b,a)=0，F(a,b)≥6，b 至多记 94/200。漏 b 而列 a 时 a 在 b 前，故可以用

    p=0.47，d=0.085·0.156=0.01326，B=0.47m_b+d。

**必有 t_b≥0.544。** 反设 t_b<0.544。由支持估计 h_{b,g(b)}≥m_b−B>0.22。任意真实失败边 b→c 满足 h_bc+L(1−h_cb)<1，所以 h_{g(b),b}≥f(t_b)。沿环必能找到 x→y，使 h_xb≥f(t_b)>h_yb。由 RingCut.expense，

    1.34−2.34t_b < q_yb ≤ h_xy，
    h_xy < f(f(t_b)) 或 t_x+h_xy < 0.66。

两支都给出 h_xy<0.23。y 不能是 a，因为 q_ab≥1−t_b−h_ab>0.3。y 也不能是 v，因为 h_vb>0.44>f(t_b)。于是漏 b,y 和漏 b,v 是两组互斥的票，都将 a 列在 b 前。故

    0.156 ≥ h_ab ≥ q_yb+q_vb > 1.34−2.34·0.544+0.099 = 0.16604。

矛盾。这一步把转移给其他人的成本计入同一组选票，见 active_floor。

### 3.2 比较率小的其他人

若 w 不是中间人且 h_{w,g(w)}≤0.156，则每票最多承担 106/200，取 p=0.53，d=0，B=0.53m_w。

### 3.3 剩余赢家从哪里获得保护

余下情形 F(w,v) 总为零。取 p=0.5，d=0，B 为实际平均记账量，故 B≤m_w/2。下证 B≤0.23502。若不成立，则 t=t_w<0.52996 且 h_{w,g(w)}≥m_w/2>0.22。和第 3.1 节一样，有跨越 w 门槛的 a→b，满足 h_aw≥f(t)>h_bw。记 Q=1.34−2.34t，有 Q<q_bw≤h_ab。

- 若 h_ab<f(h_bw)，则 H=h_ab<f(f(t))<0.156。由 1−t−h_bw≤q_bw≤H 可得 h_bw>0.3，且 h_wb≥1−q_bw−h_bw>0.44。于是 (2) 成立，F(b,w)≥11。又 Q<f(f(t)) 给出 t>0.51639，因此 B≤(1−t)/2−0.055q_bw<0.23502。
- 若 h_ab≥f(h_bw)，由 Paths.path_loss 和 Link.disjoint，

      L(h_aw−h_bw) < 0.66−t_a−h_ab。

  于是 h_ab<0.153，m_a>0.34+h_ab>3h_ab，a 是捐助者。由 h_aw≤f(t)+(0.66−0.507−Q)/L 得

      q_aw ≥ 1−t−h_aw ≥ 1−t−f(t)−(0.153−Q)/L。

  因 F(a,w)=25，代入 B≤(1−t)/2−0.125q_aw 得到仿射上界，在区间 [0.507,0.52996] 两端都小于 0.228。

两者均矛盾，见 sources 和 [passive](../LeanSmallProblems/TopKVoting/Uniform.lean)。

## 4. 三类参数如何排除真实失败

把赢家半径归一为 1，记 t=t_w，h=h_{w,g(w)}，Z 为平均后缀最小值，Y=1−Z，J 为平均最大下降，U 为漏 w 诸票的下降之和除以总票数，A 为 1 减去 w 上榜时的最大后缀最小值。若 w 对其指定后继真实失败，则[票签和截断不等式](top-k-pack.md)给出

    1.34 J < Z，1+U ≤ J+Z，Z−J ≤ B，
    Z−J ≤ (B−d)A+pU+d，Y ≥ tA+h(1−A)，h ≥ 1−t−B，
    Z ≤ (1−t)A+t(1−A)+(1+p)U+d(1−A)。

令 α=0.34/1.34 和 C=2.34p−0.34。消去 J,U 得

    Y > 1−B/α，
    CY < p−0.34+1.34d+1.34(B−d)A。                       (3)

三类都满足 (1+2.34p)B+1.34d≤0.34(1+p)。中间人使用 B≤0.22758，比较率小的其他人由 0.47m_w≤h≤0.156 得 B≤0.176，最后一类用 B≤0.23502。

当 A≥1/2，利用 2Y≥1−B 和 2Z≤1+2(1+p)U+d 立即矛盾。当 A≤1/2，代入 Y≥(1−2A)h+A(1−B)，在 A=1/2 同样矛盾。在 A=0 只须 Ch≥p−0.34+1.34d。于是仿射插值排除了 h≥0.195 的中间人和 h≥0.194 的最后一类。

其余情况可直接使用下表，其中每一项都按有利于失败的方向放宽。

| 情况 | Y 的严格下界 | Y 的严格上界 |
|---|---|---|
| 中间人，h<0.195 | 0.2005+0.3195A | 0.1945+0.3259A |
| 比较率小的其他人 | max(0.306, 0.1836+0.4163A) | 0.2111+0.262A |
| 最后一类，h<0.194 | 0.2023+0.3334A | 0.1928+0.3133A |

具体地，三行分别有 t−h 至少 0.411、0.51、0.418，且 B 至多 0.198、0.176、0.194。用 (1−p)α(1−Y)<(1−p)B≤ph+d 消去 Y≥h+(t−h)A 中的 h，即得斜线下界。上界和常数下界用 (3)。第二行可在 A=0.3 处分开检查。见 [Stride.large、small、middle、donor、protected_level](../LeanSmallProblems/TopKVoting/Stride.lean)，Lean 保留原始半径尺度做精确计算。

三类均矛盾，所以不存在内部人人有失败边的非空集合。由 RingCut.winner 的低覆盖者配对和无环归约，n≥5 时可选一个人对全部目标安全。[Stride.flows、winner、upper、biased](../LeanSmallProblems/TopKVoting/Uniform.lean) 分别给出每票负余额预算 67/50 的逐目标流、每个报告的赢家、两个全局上界。第 1 节再给出 weighted_uniform。

## 5. 程序及复核边界

[选人程序](../scripts/top-k/winner.py)处理等权输入。保留先前对 11/3 及自适应预算的检验，将最后的统一预算改成 67/50。若暂选后继形成简单环，按第 3 节为每票的两名遗漏者分配 200 份，成批删票。只删除最后赢家的指定边。程序不会对所有候选人应用该结论。

这里程序遇到的环只有通过直接得分与路径检验的暂定边。第 3 节的最低覆盖率、门槛跨越、两支代价估计只用这两个检验和简单环的封闭性。对最后赢家使用第 4 节时，单独反设他的暂定边为真即可。由此可沿用[此前的后继更新算法](top-k-ring.md)，不用枚举环或票型。Lean 中主定理直接针对真实失败关系。上述程序正确性说明、Python 实现及固定输入未形式化。实权版为存在性定理，程序未提供任意实数权重输入接口。

    lake build LeanSmallProblems.TopKVoting.WeightedVote LeanSmallProblems.TopKVoting.Continuous
    lake env lean scripts/top-k/CheckUniform.lean
    python -B -S scripts/top-k/check-uniform.py
    python -B -S scripts/top-k/check-bridge.py
    python -B -S scripts/top-k/check-quota.py
    python -B -S scripts/top-k/check-link.py
    python -B -S scripts/top-k/check-fold.py

[公理核查](../scripts/top-k/CheckUniform.lean)覆盖 52 项声明，均仅用 propext、Classical.choice、Quot.sound。Lean MCP 的 lean_diagnostic_messages 对五个文件均无诊断，lean_verify 抽查 35 项均为 standard。原始客户端在结果返回后清理事件循环时报错，已逐条匹配请求和响应。[固定样例](../scripts/top-k/check-uniform.py)核对了 17 票的两条真实失败边及第三条边的排除、100 票的双向收支。未更改预印本，未重新查重，尚无独立复核和人工陈述核对。
