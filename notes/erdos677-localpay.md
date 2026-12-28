# 位置质量需要多大的读取半径

2026-12-28。接[整除链和区间质量](erdos677-chains.md)。这里关心是否能由局部整除数据独立构造一份总量足够小的非负质量。原题尚未解决。

## 1. 固定模型和定理

令 $I_a=(a,a+k]$，$M_a=\operatorname{lcm} I_a$，$k\ge1$。给定正整数 $G$，在整数位置 $x$ 放有非负有理质量 $w_G(x)$。沿用原需求，全部乘以 $G^2$。要求

$$
 M_a\mid G\ \Longrightarrow\ \sum_{x\in I_a}w_G(x)\ge M_a^2,\qquad
 \sum_{x\in T}w_G(x)<2G^2\quad(T\text{ 任意有限位置集}). \tag{1}
$$

有限子和严格小于上限已经足够，不用假设无限总和也严格小于上限。给定 $k$，记 $B_0=L_{2k-1}$。在位置 $x$ 可使用 $k,x$ 和以下关于 $G$ 的信息
$$
 \gcd(G,B_0),\qquad \gcd(G,z)\quad(z\ge1,\ |z-x|\le r).
$$
同一份读数必须给同样的未归一化质量。允许在给定读取位置后用任意确定函数处理这些值，不能另外直接读出 $G$。若先用 $G$ 作归一化，读数限制施加在乘回 $G^2$ 的结果上。

**[LocalCore.sharp](../LeanSmallProblems/Erdos677/LocalCore.lean)。** 存在这样的统一分配当且仅当 $r\ge\lfloor k/2\rfloor$ 且 677 在该长度成立。下界只使用覆盖和总量，达到下界的构造无条件保证读数限制和需求覆盖，总量证明以该长度的 677 为前提。

## 2. 窗口中的一个位置必须看全整段

若某位置只读集合 $S$ 的最大公因数，令 $G'=\gcd(G,\operatorname{lcm}S)$。两个输入在此处读数相同，故由 (1) 的单点上限得 $w_G(x)<2(G')^2$。

设 $y\mid G$ 但 $y\notin S$，且 $S$ 中每个数要么整除 $L_l$，要么与 $y$ 相距至多 $l$。则 $\gcd(y,\operatorname{lcm}S)\mid L_l$。因为任意共同素数幂在某个读取点 $z$ 出现，若无法直接由 $z\mid L_l$ 得到结论，则此幂整除非零差 $|z-y|\le l$。因此
$$
 yG'=\gcd(y,G')\operatorname{lcm}(y,G')\le L_l G.
$$
取 $G=M_a$。如果每个 $x\in I_a$ 都漏读段中至少一项，且上述距离条件对所有读取点和段中项成立，则
$$
 (a+1)^2\sum_{x\in I_a}w_G(x)\le 2kL_l^2G^2.
$$
一旦 $(a+1)^2>2kL_l^2$，这与 (1) 矛盾。这个结论允许各位置使用不同集合。对第一节的读取规则，若 $r<\lfloor k/2\rfloor$，取 $l=2k-1$，基准数在足够高处严格小于段中每一项，其余读数无法同时覆盖两端，矛盾。见 [LocalRead.compress、complete、radius](../LeanSmallProblems/Erdos677/LocalRead.lean)。

## 3. 读取范围足够时如何选位置

置
$$
 S_a=\{y\in I_a:y\nmid B_0\}.
$$
若 $I_a,I_b$ 相交且 $M_a=M_b$，则 $S_a=S_b$。的确，若 $y\in I_a\setminus I_b$，则 $y\mid M_b$，其每个素数幂在 $I_b$ 都有携带者，距离在 $1$ 到 $2k-2$ 之间，故 $y\mid B_0$。交换两段即得结论。

给每个窗口分配位置 $x_a$。若 $S_a$ 非空，取 $\lfloor(\min S_a+\max S_a)/2\rfloor$。若为空，取窗口中携带 $M_a$ 最高二幂的唯一位置。两种规则都取到段内位置，且任何两个相交的同值窗口得到同一个位置。第二种规则用到 [EscapePivot.gap](../LeanSmallProblems/Erdos677/EscapePivot.lean)，不同最高二幂位置之间必有不整除公共值的整数。

若存在 $a$ 使 $M_a=h,x_a=x$，就把 $h$ 记在 $x$ 处一次。定义
$$
 w_G(x)=\sum_{\substack{h\mid G\\h\text{ 记在 }x}}h^2 .
$$
每段的需求都满足。对固定 $x$，只有包含 $x$ 的至多 $k$ 个窗口可能贡献。每个这样的 $h$ 都整除基准数与半径 $\lfloor k/2\rfloor$ 邻域的最小公倍数。因为所有未整除基准的项都落在此邻域。由最大公因数的读数可以决定 $h\mid G$，故满足读取限制。见 [LocalFund.supply、visible](../LeanSmallProblems/Erdos677/LocalFund.lean) 及 LocalCore 的 common、service、local_pay。

## 4. 总量恰好卡在哪里

同一 $h$ 只能在一个位置记账时，任意有限子和至多为
$$
 \sum_{h\mid G}h^2\le G^2\sum_{d=1}^G d^{-2}\le \tfrac74G^2.
$$
反之，若某个 $h$ 在两个不同位置出现，取 $G=h$，两点质量之和已经达到 $2G^2$。由此得到 [LocalFund.criterion](../LeanSmallProblems/Erdos677/LocalFund.lean)。将它用于上述规则时，固定 $h$ 的所有窗口按 $x_a$ 分组。组内有共同位置，异组的任意两段不交。因此组数恰好等于能够挑出的两两不交的同值窗口最大个数。总量合格等价于该数始终至多一。

这定位了从 #1196 引入总质量思想后仍未解决的步骤。原有链概率的质量靠转移律独立守恒。这里重叠区间的局部一致性和半径问题已解决，仍没有独立限制不同位置重复记账的守恒律。若构造只把同值窗口按位置归组再求和，即使读取半径已经最优，也无法仅靠因数平方和估计完成证明。

[固定间距的数位判据](erdos677-fold.md)允许在一大类间距直接排除不同组，且证明有限匹配与损耗增长对其余间距存在共同假阳性。两条路线可用的信息不同。给定真实的 $G$ 后，整段每一项都必须整除 $G$，由此不能再任意平移起点。下一条值得先检验的命题是能否从这些逐项整除和连续性证明每个 $G$ 的不同组之间存在容量冲突，同时避免把组数上限当成假设。

三个 Local 模块的 26 个引理和定理均已在本库构建及检查公理。两页合计十一个模块、81 个引理和定理，OpenAI Codex 编写，Lake 构建 Erdos677.All 成功。分批运行 Lean MCP 的 lean_diagnostic_messages 均对所检查的新文件和 All 返回完整空诊断，进程退出清理时另报 Event loop is closed。原题占位仍在，新证明没有依赖它。
