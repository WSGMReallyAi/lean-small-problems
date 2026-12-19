# 共享随机性下切换活动接收者

[十一页英文稿](chsh-cube.pdf) · [TeX](chsh-cube.tex) · [离线计算器](chsh-cube.html) · [Lean 版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/98ff3cd9e32ec6636851b3fc55cc569acd5f9a63) · [类型与公理](../scripts/chsh/cube.txt) · [前一稿](chsh-shared.md)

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
- [Körner 和 Marton](https://doi.org/10.1137/0401008) 的二分图熵分解使用同一个加权邻域条件，参见[定理 2.7 的转述](https://arxiv.org/abs/1311.6561)。本稿层代价是欧氏范数。固定误差与 [Busch 和 Heinosaari，命题 10](https://arxiv.org/abs/0706.1415) 的对应见[上轮查重报告](chsh-shared-prior.md)。本轮仅补核了相关先例，尚未对新结果完成系统查重或确认首创。
- [Cube](../LeanSmallProblems/CHSHSharedCube.lean) 在向量层面闭合全员切换的任意长度两设置乘积判据，含零角、非负非单位系数和三角函数版本。[Asym](../LeanSmallProblems/CHSHSharedAsym.lean) 证明不等夹角对应的矩形判据与最优向量距离。[Width](../LeanSmallProblems/CHSHSharedWidth.lean) 验证相位余项、方差上界、端点化和同步两组的标量下界。全仓构建及三模块内核重放通过，11 项仅标准三公理。仓库既有 Erdos677 的 sorry 与本证明无关。
- 量子联合律与向量模型对接、受限名单推论、保序回归、层压缩、三设置例子及稳定性结论的整体拼接仍为纸笔证明。任意不规则多设置菜单的精确距离仍需一般锥判据。无限人数下的全体奇偶积不在这里的定义域内。

~~~sh
lake build
lake env lean scripts/chsh/Cube.lean > /tmp/cube.txt
diff -u scripts/chsh/cube.txt /tmp/cube.txt
lake env leanchecker -v LeanSmallProblems.CHSHShared{Cube,Asym,Width}
~~~
