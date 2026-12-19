# 两组 CHSH 分数与联合边缘的信号预算

[Lean 源码](../LeanSmallProblems/CHSH.lean) · [选题](cross-domain-candidates-3.md) · [Toner §4](https://arxiv.org/pdf/quant-ph/0601172v2)

## 范围

三方输入 x,y,z 是比特，输出 A,B,C 是 ±1，false 编码 +1。每组输入给出一张归一化非负条件概率表。AB 边缘不依赖 z，AC 边缘不依赖 y。固定 y,z 时，改变 x 引起的 BC 联合分布总变差（逐项概率差绝对值之和的一半）至多为 d(y,z)。每个预算取 [0,1]。单独观察 B 或 C 看不到 x。

S 和 T 分别为 AB 和 AC 按 +++− 求和的 CHSH 值。两组实验共用 Alice 的输入和输出。下列区域刻画的是条件概率表的可实现性。即使 d=0 也允许超量子关联，未证明量子态上的可达性或从量子测量到此模型的桥接。

## 总分结论

令 D=d(0,1)，E=d(1,0)。`scores_iff` 给出完整可行域

    |S| ≤ 4，|T| ≤ 4，|S| + |T| ≤ 4 + 2(D + E)。

同输入预算可以置零。`uniform_iff` 取 D=E=δ，末项为 4+4δ。`least_uniform` 对任意两个绝对值至多为 4 的分数证明统一预算的最小值为 max(0,(|S|+|T|−4)/4)。例如 S=T=3 所需的最小统一预算为 1/2。

`zero_iff` 证明零预算等价于三个二方边缘都与省略的一方输入无关。`noSignalling_iff` 给出 Toner 式 (4.3) 前后讨论的无信号菱形，包含带符号分数的逆向构造。

## 按输入分解

记 U(x,y)=𝔼[AB]，V(x,z)=𝔼[AC]，W(x,y,z)=𝔼[BC]。定义

    u(y) = (U(0,y) + (−1)^y U(1,y))/2，
    v(z) = (V(0,z) + (−1)^z V(1,z))/2。

于是 S=2Σu，T=2Σv。`settings_iff` 给出四个贡献同时可实现的充要条件。每项绝对值至多 1，且 y≠z 时 |u(y)|+|v(z)|≤1+d(y,z)。`leastBudget_iff` 和 `simultaneous_minima` 证明对任意四个绝对值至多 1 的贡献，同一张表可以同时把同输入总变差降至零、异输入总变差降至 max(0,|u(y)|+|v(z)|−1)。

### 必要性

同一三元分布满足 |U+V|≤1+W 和 |U−V|≤1−W。对异输入，x 从 0 到 1 时两个 CHSH 系数恰有一个变号。对 |u+v|、|u−v| 分别应用这两条不等式，上界都不超过 1+|W(0,y,z)−W(1,y,z)|/2。用总变差控制最后一项，再取两个绝对值中的较大者。对两个异输入对相加，得到总分界。

### 充分性

固定 y,z，省略 u,v 的参数。令 r=max(0,|u|+|v|−1)，k=max(|u+v|−1,−r)。由 |u|,|v|≤1 有 |k|≤r、|u+v|≤1+k、|u−v|≤1−k。记 f=(−1)^(xy)，g=(−1)^(xz)，构造

    P(A,B,C | x,y,z) = (1 + AB f u + AC g v + BC f g k)/8。

后两条不等式保证非负。单方均匀，二方相关为 fu、gv、fgk。y=z 时 fg 恒为 1，y≠z 时 fg 随 x 变号，故两次 BC 分布的总变差分别为 0、|k|。

最后从总分反推四项。令 B₀=|S|/2，C₀=|T|/2。把 |u(0)|、|u(1)|、|v(1)|、|v(0)| 依次记为 a,b,c,e。`split_totals` 显式取

    a=max(0,B₀−1,B₀+C₀−2−E)，b=B₀−a，
    c=max(0,C₀−1,b+C₀−1−E)，e=C₀−c。

四项均在 [0,1]，a+c≤1+D，b+e≤1+E。按 S 和 T 的符号给两行恢复符号即可。无需线性规划或搜索策略。

## 文献与核验

按 CHSH、monogamy、signalling strength、total variation 检索。除 Toner 外，[Pawłowski 与 Brukner](https://doi.org/10.1103/PhysRevLett.102.030403) 研究无信号条件下的 Bell 单配性，[Kłobus 等](https://arxiv.org/abs/1408.1223) 式 (4) 讨论一组 CHSH 与外部相关项。这里的非对称预算、逐项最小值和显式构造为本项目自行推导，未确定文献优先权。

专题模块构建无警告。导入编译产物后对全部 39 个 lemma 和 theorem 运行 #print axioms，均只有 propext、Classical.choice、Quot.sound。无 sorry、无 native_decide，未运行枚举。待独立复核和人工核对。
