# 球冠判据、物理压缩与四维显式反例的 Lean 证明

接续[三维加权界](chsh-three.md)、[英文证明](chsh-three-proof.md)、[四轴体积项](chsh-volume.md)。以下为自行推导、自写的形式化，尚待独立复核和人工核对。优先权仍待确定。

## 几何充要性

命名空间 CHSH.Quantum.Cap。用 OnePoint I 中的额外一点代表全标量，普通点代表唯一允许主动的接收者。只保留每个标签一个相关值。不同标签可以使用同一方向，指标类型无基数限制。

- [CapMerge](../LeanSmallProblems/CHSHCapMerge.lean) 的 separate 对有限坐标中包含负正交象限的闭凸集给出非负分离权重。merge 给任意两个向量 x,y 找到 r，使 ‖r‖²≤‖x‖²+‖y‖² 且每条轴的投影平方至少为前两者之和。对偶证明将两个投影组成的二维向量归一化，再用轴间内积非负及 Cauchy 不等式。两向量形式可以迭代，省去一般矩阵平方根。
- [CapSquare](../LeanSmallProblems/CHSHCapSquare.lean) 的 Fits 在平方坐标下定义分支，fits_iff 与已有 Balance.Branch 等价。charge 对不同主动人的两笔余量，把较小者的两倍分给球冠中心。fits_convex 两次调用 merge。fits_closed 用接收者集合的一点紧化处理任意多个候选人。
- [CapTest](../LeanSmallProblems/CHSHCapTest.lean) 的 finite_iff 通过凸分离获得全部有限测试的充要性。用方向与球冠中心张成的子空间处理无限维背景。
- [CapCompact](../LeanSmallProblems/CHSHCapCompact.lean) 的 glue 用 Banach–Alaoglu 和 Riesz 表示，在任意实 Hilbert 方向空间把所有有限见证合成同一接收者与同一向量。把 ‖r‖² 写成所有 2⟨r,y⟩−‖y‖² 的上确界，使主动约束成为弱闭条件。all_iff 为英文稿定理 2。compress 从三维 Clifford 算符推出全表分支见证。convex 与 duplicate_iff 证明非空轴族的平方分支表普遍凸当且仅当可定向进闭球冠。复制全族给两人已足以检验。

## 从算符回到算符

命名空间 CHSH.Quantum.Spin。Strategy 中 Alice 的 Clifford 族与所有接收者对易，接收者跨所有者对易，各标签为自伴收缩。Feasible 允许任意维态空间，Single 要求有限维实现，至多一人使用非标量算符。下列物理实现定理使用有限维方向空间，允许任意多个标签和接收者。

- [TensorSpin](../LeanSmallProblems/CHSHTensorSpin.lean) 把实量子比特张量 H 表示为 H 的两个正交副本。extend 递归构造 Clifford 表示。
- [SpinBell](../LeanSmallProblems/CHSHSpinBell.lean) 的 hasBell 从零维开始，每一步给两端各添一个实量子比特，得到两套相互对易的 Clifford 族 A,C 和单位态 w，满足 C(n)w=A(n)w 及零均值。构造保证有限维，未追求最小维数。
- [SpinResponse](../LeanSmallProblems/CHSHSpinResponse.lean) 取态 a w+b A(r)w，其中 2ab=1，a²+b²‖r‖²=1。标量端可达 |⟨n,r⟩|。主动端的相关向量为 (a²−b²‖r‖²)n+2b²⟨n,r⟩r，平方范数恰为 1−‖r‖²+⟨n,r⟩²。respond 包括零向量。
- [SpinModel](../LeanSmallProblems/CHSHSpinModel.lean) 的单分支充要性 single_iff 由 realize 和 Strategy.toFits 给出。后者也适用于原态空间无限维的标量旁观策略。
- [SpinMix](../LeanSmallProblems/CHSHSpinMix.lean) 与 [SpinClass](../LeanSmallProblems/CHSHSpinClass.lean) 的 force_cap 给出原始相关值混合的短证。取单位球内使所有绝对投影的共同下界 p 最大的一点 x。若 p²<1/2，取 a=2p²，b=√(1−a²+a²p²)。在 r=ax 处，一人全取 b，另一人全取 ap。交换两人平均后每项均为 (b+ap)/2>p，因为 b²−(2p−ap)²=(1−2p²)²>0。若可压缩，至少一份全为标量，违反 p 的最大性。此证覆盖 p=0 和任意多方向。compress_span 将低维族补到三维再拉回。doubled_iff、universal 证明张成维数至多三时，双人复制测试、闭球冠、任意重复与归属的压缩等价。

## 四维反例

[TensorState](../LeanSmallProblems/CHSHTensorState.lean)、[TensorGap](../LeanSmallProblems/CHSHTensorGap.lean) 与 SpinClass.four 给出真实的 8×2×2 维实表示。方向为 (2,1,±√3,0)/√8 及 (2,−1,0,±√3)/√8，球冠中心为第一轴。每人使用 (4Z±√3 X)/√19。按两接收者的 00、01、10、11 分量写 Alice 振幅，依次为

    4|000⟩， |111⟩−|011⟩， |110⟩+|010⟩， 4|101⟩，

整体除以 6。raw_bob、raw_charlie 符号计算一般方向与一般实 Pauli 测量的双线性相关式。代入后四个相关值均为 320/(36√8√19)，平方为 800/1539，严格超过 1/2。frame 和 exclude 从分支定义直接排除实现。此处换用了便于检验的测量角和显式态，省去了预设平方恒等式与共同本征向量。

## 任意独立四轴和总分类

命名空间 CHSH.Quantum.Tilt。优先核对 [SpinClassification](../LeanSmallProblems/CHSHSpinClassification.lean) 的 classification、any_assignment、witness 和 [SpinModel](../LeanSmallProblems/CHSHSpinModel.lean) 的 Strategy、Feasible、Single。对有限维环境 E 中任意单位方向族，包含重复和空族，以下等价。

1. 复制方向族给两人，每个可行表都能压缩。
2. 张成维数至多三，且存在范数至多一的 z 使所有绝对投影至少 1/√2。非空族可把 z 单位化。
3. 任取标签、方向重复方式和接收者归属，每个可行表都能压缩。

classification 证明 1 ↔ 2。any_assignment 给出 1 ⇒ 3，对输入态空间宇宙也可任取。3 特化即为 1。witness 给出违反 2 时的双人表。Single 只要求保持逐标签相关，输出有限维。即便允许无限维的标量旁观模型，Strategy.toFits 和 realize 也能把它换成有限维。Doubled 的反向测试只需 Type 0 态空间。任意标签族的普遍性与一张给定表逐个检查小子表是不同量词。这里没有形式化最多四轴局部球冠推出全局球冠的 Helly 归约。

### 不用预设谱分块的四轴证明

给定四条独立单位轴 u,v,p,q，分为两对。Free 用四个内积可以任意指定表达独立性，extract 以正交投影依次构造对偶向量。若不能普遍压缩，witness 给反例。为证明维数必要性，反设普遍可压缩。force_cap 先给球冠。restrict 把任意四标签策略补成双人全族策略，再限制压缩结果，得到 Pass。

1. [SpinAxes](../LeanSmallProblems/CHSHSpinAxes.lean) 用 [Contact.weights](../LeanSmallProblems/CHSHContact.lean) 取 β∈(0,1]，两对分别权重 1/2 和 β/2，总二次型受 I 控制，且在单位 e 处相切。设 xᵢ 是四轴在 e 的投影。a、b 分别为两对加权矩阵作用于 e 的结果，令 f=a−b，e=a+b。第一对把投影系数旋转成 (−x₂,x₁)/√α，α=(x₁²+x₂²)/2，第二对用 (−x₄,x₃)。相应加权方向记 c,d。Free.rotate 证明 e,f,c,d 独立。Volume.rotate 与 conditions 给出
   ⟨e,c⟩=0，R=1−‖f‖²>0，2(1+⟨e,f⟩)‖c‖²=R。
2. [SpinTrial](../LeanSmallProblems/CHSHSpinTrial.lean) 和 [SpinCollect](../LeanSmallProblems/CHSHSpinCollect.lean) 把两组旋转系数分别乘 t,s，用归一化的实 Pauli 测量。由分支平方界和 2ab≤a²+b²，Pass 蕴含任意态 W=(v,x,z,y) 上的二次型界
   2⟨W,NW⟩≤(2+t²+ms²)‖W‖²。这里 m=β(x₃²+x₄²)/2，N 的对角块为 P,F,−F,−P，P,F,C,D 分别为 e,f,c,d 对应的 Clifford 算符。tC 翻第一个接收者比特，sD 翻第二个。
3. [SpinTilt](../LeanSmallProblems/CHSHSpinTilt.lean) 取 Pv=v、Py=−y。设 x=(I+F)Cy/R，z=(I−F)Cv/R，试验态改为 (v,tx,tz,y)，并取 s=t²。零阶和二阶精确抵消。对任意实 t 的界迫使三阶系数为零。展开后得到 ⟨y,(CFD−DFC)v⟩=0。
4. [SpinTriple](../LeanSmallProblems/CHSHSpinTriple.lean) 的 skew 和 commute 推出 T=CFD−DFC 与 P 对易。取 e 的对偶方向，其算符与 P 的反对易子是 2I，与 F,C,D 各反对易。作用在 PT=TP 上得 T=0。再用 c、f 的对偶方向依次得到 FD=DF 和 D=0，与 d 的对偶关系矛盾。因而四轴情况下的 Pass 不成立。这条证明不需要预设 Block、手征扇区、N² 恒等式或体积行列式。

与[早期体积证明](chsh-volume.md)相比，这条证明完全从测量构造出发，给严格分离的存在性。早期条件证明给出的定量噪声余量未并入新定理。

### 核验记录

18 个新增模块，全仓 lake build 通过，原有 Erdos677 警告仍在。128 个公开引理和定理的 #print axioms 均只有 propext、Classical.choice、Quot.sound。Lean MCP 抽查 classification、any_assignment、four_gap、single_iff、all_iff 均为 standard。证明为符号推导，未做枚举或数值优化。三维几何等价、有限维方向环境的物理分类与四轴反例已接通。尚未据此断言在无限维环境上构造了全空间的 Clifford 延拓。
