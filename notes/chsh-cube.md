# 共享随机性下切换活动接收者

[十七页英文稿](chsh-cube.pdf) · [TeX](chsh-cube.tex) · [离线计算器](chsh-cube.html) · [Lean 版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/24943a6658d78087171e9f5d0f7a2fa1bb9fd038) · [类型与公理](../scripts/chsh/cube.txt) · [逐项查重](chsh-cube-audit.md) · [前一稿](chsh-shared.md)

## 问题和主要结论

Alice 测整个赤道。$m\ge1$ 位接收者各选一个角度，输出均为二值。比较对象的经典种子独立于输入，每个分支至多允许一位接收者与 Alice 共享量子策略。最佳固定方为整张表选一次人，切换方可以按种子选人。目标为可见度 $t$ 的赤道 GHZ 完整联合概率，误差为所有输入中最大的总变差距离（TV）。定理对每个有限 $m$ 成立，一个人的设置集可以无限。

**任意菜单的稳定性。** 令 $\alpha_i$ 为第 $i$ 人菜单在模 $\pi$ 圆周距离下的直径的一半，角度一律用弧度。令 $A=\sum_i\alpha_i$，$R=A-\max_i\alpha_i$。把接收者分成两组，定义

$$
P=\max_{J\subseteq[m]}\left(\sum_{i\in J}\alpha_i\right)
                       \left(\sum_{i\notin J}\alpha_i\right).
$$

对单位可见度，在全部角宽下有

$$
\frac{\min(1,R)}{24}\le E_{\mathrm{fix}}\le\min(1/2,R),\qquad
\frac{\min(1,AR)}{144}\le E_{\mathrm{sw}}\le\min(1/2,4AR).
$$

当 $A<\pi/6$，有更精确的结果

$$
(1-A)P\le E_{\mathrm{sw}}\le P,\qquad
\frac{\cos R+\sin R-1}{2\sqrt2}\le E_{\mathrm{fix}}\le
\frac{R}{2\sqrt2}+\frac{R^2}{4}.
$$

这个首项是关于总角宽的一致估计，允许人数随角宽改变。各人半角均为 $\alpha$ 时，$P=\lfloor m^2/4\rfloor\alpha^2$。若两种误差都正，则固定误差与切换误差的比值趋于无穷，当且仅当 $A\to0$。若 $A\to\infty$，两个误差均趋于 $1/2$。$R=0$ 时两者都是零，不用误差比。

上界的实现很简单。在短弧上居中后，把个人角度写成 $\theta_i=\alpha_i x_i$，其中 $|x_i|\le1$。用概率 $\alpha_i/A$ 选中第 $i$ 人，让其使用相位 $Ax_i$。抽中的相位均值是目标相位，复指数相对切线的二阶余项用方差的一半控制。方差逐坐标凸，最坏值在端点达到，正好给出 $P$。下界取最均衡的两组，每组同步选择两个端点，组内输出相乘，再用不等夹角的精确解。两次因子 $1/2$ 分别来自复指数的余项界和完整联合 TV 的归约。

## 名单能缩到多小

先在所有输入给出前固定非空候选名单 $D$，共享种子每次从中选一位。仍取 $t=1$。令 $C=\sum_{i\notin D}\alpha_i$，令 $P_D$ 是只对名单内参与者计算的最大两组乘积，$B=2P_D$。整个角宽范围内都有

$$
\frac{\min(1,C+AR)}{168}\le E_D\le \min(1/2,C+4AR).
$$

第 12–14 页给出一致的精确首项。当 $A<\pi/6$ 时，

$$
(1-A)H(B,C)\le 2E_D\le (1+A)H(B,C),\quad
H(B,C)=\begin{cases}
\sqrt{B^2+C^2}&C\le B,\\
(B+C)/\sqrt2&C>B.
\end{cases}
$$

将名单外人员同步在两端选取输入，按其输出符号乘积是否改变，把共享种子分成两类。若变号类占 $v$，留给不变类的质量就只有 $1-v$。用平行四边形恒等式和双组圆盘下界，两项首阶损失分别至少是 $B+v$ 和 $(C-v)_+$。反过来，概率 $1-v$ 使用名单内按角宽抽人的构造。概率 $v$ 使用常向量 $i$，并让一位名单外人员用随机符号贡献相位的一阶项。两项平方和开根号在 $v=(C-B)_+/2$ 最小。这里 $v$ 是这个首项问题的最优值，未声称它在每个非零角度下都精确最优。

**例子。** 三人的半角宽为 $\varepsilon,\varepsilon,2c\varepsilon^2$，只有前两位可入选。则 $E_D/\varepsilon^2\to H(1,c)$。$c=1/2$ 时极限是 $\sqrt5/2$，$c=2$ 时为 $3/\sqrt2$。后者需要给变号分支分配正质量才能达到首项。

**给定名额。** 记 $C_k$ 为去掉最大 $k$ 项后的半角宽之和，$E_k^*$ 是所有至多含 $k$ 人的非空名单中的最佳误差。限制一个最优分组到名单内会丢失至多 $AC$ 的乘积，故

$$
\frac{1-A}{1+2\sqrt2 A}H(2P,C_k)\le 2E_k^*
\le (1+A)H(2P,C_k).
$$

所以取角宽最大的 $k$ 位可以达到最优首项。沿 $A\to0$ 且 $P>0$ 的任意序列，**保留全员切换的首项当且仅当 $C_k=o(P)$**。更精确地，若 $C_k/(2P)\to c$，则 $E_k^*/E_{\rm sw}\to H(1,c)$，$c=+\infty$ 时比值发散。这里没有假设人数固定，也没有定义无限多个输出的奇偶积。


## 任意有限人数的两设置精确解

各人两条轴的较小夹角是 $2\alpha_i\in[0,\pi/2]$，记 $s_i=\sin(2\alpha_i)$。若允许从非空候选集 $D$ 内随机切换，则恰好在 $t\le t_D$ 时能够精确模拟，其中

$$
t_D^{-2}=\frac12\prod_i(1+s_i)\left(1+\prod_{i\in D}\frac{1-s_i}{1+s_i}\right).
$$

候选人数上限为 $k$ 时，取 $s_i$ 最大的 $k$ 位即可。全员切换相对最佳固定的可见度提升倍数至多 $\sqrt2$，且该上确界可逼近。提升严格为正当且仅当至少两位有非零夹角、没有任何一位的夹角为直角。

证明将全奇偶期望写为复向量表。用共享随机翻转消除低阶矩，可使完整 TV 恰好等于向量最大误差的一半。对二值设置作 Walsh 变换，旁观者符号函数是常数或输入符号。固定一位活动方的一个分支因此只在超立方体一条边的两个端点上有系数。对共轭对称表，每个系数除以 $i^{|S|}$ 后变成实数，每条边的代价为两端系数的欧氏范数。GHZ 表恰好能将偶层和奇层的系数质量按边配对，新增一人时可沿旧配对递推。限制候选名单只会把图分成若干互不相交的子立方体。

**两人不等夹角。** 写 $a=\alpha_1,b=\alpha_2$，$r=t\cos(a-b),q=t\sin(a+b)$。若 $r^2+q^2\le1$，切换误差为零，否则

$$
E_{\mathrm{sw}}=\frac{r+q-\sqrt{2-(r-q)^2}}4 .
$$

**一般的两设置表。** 研究稿第 5 页给出边上的二阶锥规划，可求任意可见度下的最优误差。共轭对称且置换不变时只需 $O(m)$ 个变量和锥约束，显式矩阵为二次规模。第 6 页用带权保序回归给出共轭对称表的精确可行性判据。每层的奇偶质量决定总成本，层内能否配对由加权 Hall 条件控制。这里的一般向量表只要求取值在单位圆盘，未断言任意此类目标表都有独立的量子实现。

**逐输入局域性的适用范围。** 两设置 GHZ 乘积表能统一切换，当且仅当每个 Alice 输入、输出下接收者的条件分布都是 Bell 局域的。每人三个等间距设置时失效。两位接收者各取 $0,\pi/3,2\pi/3$，$t=2\sqrt3/5$ 时每个条件分布都有显式局域分解，统一切换阈值却只有 $2/3$，见第 8 页。

## 归属与验证

- [Werner 和 Wolf，式 (12)](https://arxiv.org/abs/quant-ph/0102024) 给出两设置标量全关联的 Walsh 一范数局域判据。由此已经能得到条件局域上界。统一模拟还需要跨全部 Alice 输入的共同分解。
- [Obozinski、Jacob 和 Vert，§6.3 引理 18、§9](https://arxiv.org/abs/1110.0413) 给出 latent graph Lasso 范数和四边形闭式。四边形结果覆盖两接收者对称化以后的可行域。把它应用到量子联合律并求最坏输入 TV 仍需对应论证。
- [Körner 和 Marton](https://doi.org/10.1137/0401008) 的二分图熵分解使用同一个加权邻域条件，参见[定理 2.7 的转述](https://arxiv.org/abs/1311.6561)。本稿层代价是欧氏范数。固定误差与 [Busch 和 Heinosaari，命题 10](https://arxiv.org/abs/0706.1415) 的对应见[上轮查重报告](chsh-shared-prior.md)。本轮进一步核对了 Kaniewski 的 MABK 公式和两条可推出图优化的已知结果。第 6 页改列为已有方法的应用，详见[逐项查重](chsh-cube-audit.md)。
- [Cube](../LeanSmallProblems/CHSH/SharedCube.lean) 在向量层面闭合全员切换的任意长度两设置乘积判据，含零角、非负非单位系数和三角函数版本。[Asym](../LeanSmallProblems/CHSH/SharedAsym.lean) 证明不等夹角对应的矩形判据与最优向量距离。[Width](../LeanSmallProblems/CHSH/SharedWidth.lean) 验证相位余项、方差上界、端点化和同步两组的标量下界。全仓构建及三模块内核重放通过，11 项仅标准三公理。仓库既有 Erdos677 的 sorry 与本证明无关。
- [Parity](../LeanSmallProblems/CHSH/SharedParity.lean) 的 `Physical` 对整张联合概率表取有限凸组合。每个分支显式给出活动者、旁观者符号表、翻转、实内积空间、单位态、Clifford 表示与二元正效应。对任意有限接收者、共同非空设置类型（可无限）、有限维实方向空间和给定名单，`physical_fits_iff` 证明完整 TV 阈值等价于向量一致误差阈值的二分之一，允许逼近表有非均匀边缘。所有分支的策略空间取 `Type 0`。
- [Bridge](../LeanSmallProblems/CHSH/SharedBridge.lean) 将有限输入与原来无限流的前若干位接通。`ghz_sphere_iff` 直接对所有单位 Alice 方向和所有二元设置要求同一份模拟，得到全员切换阈值。源端 GHZ 态的张量积制备、任意种子测度的紧性推广仍在纸面。有限设置时凸包已经紧，任意种子不扩大集合。
- [Budget](../LeanSmallProblems/CHSH/SharedBudget.lean) 验证首项的最优参数、闭式、圆盘支撑估计、带坐标约束和正弦界的下界以及上界最后的标量化简。定理 6 的分支分组、构造和选人推论仍是纸笔。受限名单的精确可见度、保序回归、层压缩、三设置例子及稳定性整体拼接也尚未全部形式化。
- 新增 [13 条概率及阈值声明](../scripts/chsh/parity.txt) 和 [6 条名单估计](../scripts/chsh/budget.txt)。三个日志共 30 项，全仓构建、六个模块的内核重放和公理审计通过。未对正文做独立复核或人工审定。任意不规则多设置菜单的精确距离仍需一般锥判据。

在仓库根目录运行以下 Bash 命令。首次使用需要与 lean-toolchain 一致的 Lean 工具链和 lake-manifest.json 锁定的依赖，下载 Mathlib 缓存可用 `lake exe cache get`。

~~~sh
lake build
for n in Cube Parity Budget; do
  lake env lean scripts/chsh/$n.lean | diff -u scripts/chsh/${n,,}.txt -
done
lake env leanchecker -v LeanSmallProblems.CHSH.Shared{Cube,Asym,Width,Parity,Bridge,Budget}
~~~
