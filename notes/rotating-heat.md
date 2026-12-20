# 理论物理选题：旋转黑洞的热响应

## A　固定无量纲温度，旋转黑洞的热响应能取哪些值？

[Lean 源码](../LeanSmallProblems/BlackHoles/RotatingHeat.lean)。从质量公式出发，已给出 Kerr–Newman 和 Kerr–Sen 两族完整的二维取值区域，以及成对等电荷 STU 黑洞的符号判据和带自旋的尖锐上界。

### 题目出处与已知先例

- [Lu、Lü、Yang，arXiv:2610.35264v1](https://arxiv.org/pdf/2610.35264v1) 式 (5)、(7) 和结论。固定所有守恒荷，记 $U=(\partial T/\partial S)_{J,Q}$。在四维渐近平坦静态球对称背景下，作者提出 $U+3T/(2S)\le 1/(4\sqrt{\pi S^3})$。结论提及旋转推广仍待研究。下面检验的是将此式原样外推到旋转解，不构成原文静态结论的反例。
- [Lu、Lü，arXiv:2507.17812v1](https://arxiv.org/pdf/2507.17812v1) 式 (3)–(5)、§3 已发现极端 Kerr 会突破旧的静态上界，讨论过放宽常数的旋转界，逐个分析 Kerr、Kerr–Newman、Kerr–Sen 等解。下文固定归一化温度求完整范围。
- [Khodabakhshi、Lü、Yang，arXiv:2207.08833v2](https://arxiv.org/pdf/2207.08833v2) §4.2 式 (53)–(61) 已给出 $M+2TS\ge\sqrt{S/\pi}$ 在 Kerr 和 Kerr–Newman 的失败及含 $\Omega J$ 的修正。该质量不等式也出现在 2610.35264 式 (4)。下面给出它与局部热响应的精确等式。
- [Cvetič 等，arXiv:1806.11134](https://arxiv.org/pdf/1806.11134) 式 (3.85) 给出两对电荷分别相同的 STU 质量公式。Kerr–Sen 另见 [Pradhan，式 (18)](https://arxiv.org/pdf/2112.01329) 和 2507.17812 式 (49)。

### 模型与核对方法

取自然单位，$x=S/\pi>0$。用同一质量公式

$$4M^2=x+2b+c/x,\qquad b,c\ge0,\quad c\le x^2.$$

| 模型 | $b$ | $c$ |
|---|---|---|
| Kerr–Newman | $Q^2$ | $Q^4+4J^2$ |
| Kerr–Sen | $Q^2$ | $4J^2$ |
| STU，$Q_1=Q_3=P,\ Q_2=Q_4=R$ | $8(P^2+R^2)$ | $256P^2R^2+4J^2$ |

Kerr–Newman 的公式由 $x=r_+^2+a^2=2Mr_+-Q^2$ 和 $J=Ma$ 得到。Kerr–Sen 的外视界熵给出 $x=2M^2-Q^2+\sqrt{(2M^2-Q^2)^2-4J^2}$。一般地，正质量下取二次方程较大根恰好对应 $c\le x^2$，见 `outer_branch`。当 c 等于 x 的平方时取到极端情形，导数按质量公式在正 x 的光滑延拓取值。

固定 J 和电荷求导，b、c 为常数。由第一定律 $4\pi T=2\,dM/dx$，Lean 中 `twiceMass` 为 $2M$，`temp` 为 $4\pi T$，`mass_deriv` 和 `temp_deriv` 验证两次求导。记

$$z=4\pi\sqrt{x}\,T,\qquad y=4\pi^2x^{3/2}\left(U+\frac{3T}{2S}\right).$$

分别对应代码 `t`、`w`。静态上界写作 $y\le1$。令 $q=b/x,\ d=c/x^2,\ r=2M/\sqrt{x}$，其中 r 是质量比。由 `reduce` 得

$$r^2=1+2q+d,\quad zr=1-d,\quad (2y+z)r=4-z^2.$$

### 两个等式和一个正温例子

由 `State.gap`、`State.bridge`，

$$r^2(r+1+q)(y-1)=(2+z)(d-q^2),\qquad 2r(y-1)=-(2+z)(r+z-2).$$

因此在这些模型中，静态热响应上界和 $M+2TS\ge\sqrt{x}$ 逐点等价。两条不等式同时成立的条件是 $c\le b^2$。Kerr–Newman 只要 $J\ne0$ 就有 $y>1$。Kerr–Sen 中 $y-1$ 与 $4J^2-Q^4$ 同号。成对等电荷 STU 中判据为 $4J^2-64(P^2-R^2)^2$ 的符号。对应 `newman_test`、`sen_test`、`stu_test`。

取 $x=1,Q=0,J=3/8$，则 $M=5/8,\ d=9/16<1,\ r=5/4,\ z=7/20$。由第三式得 $y=172/125>1$，见 `kerr_example`。这个例子不需要取极端极限。

### 取值区域与自旋修正

令 $k=(\sqrt{z^2+8}-z)/2$，$H(z)=((4-z^2)/k-z)/2$。两族均有 $0\le z\le1$。

| 模型 | 给定 z 时所有可取的 y | Lean |
|---|---|---|
| Kerr–Newman | $1\le y\le H(z)$ | `newman_region` |
| Kerr–Sen | $(3z-z^3)/2\le y\le H(z)$，另需 $y>0$ | `sen_region` |

Kerr–Sen 在 $z=0$ 的范围为 $(0,\sqrt2]$。两族均在且仅在 $Q=0$ 时达到上界。证明要点是 $r^2+zr=2+2q\ge2$，所以 $r\ge k$，而 $y$ 在固定 z 时随 r 严格下降。反向取 $r=(4-z^2)/(2y+z)$，$q=(r^2+zr-2)/2$，$d=1-zr$。在 $x=1$ 取 $Q=\sqrt q$，两族的 J 分别取 $\sqrt{d-q^2}/2$ 和 $\sqrt d/2$，见 `realize`、`State.unit`。这证明区间内没有空隙。

若还知道 $s=4J^2/x^2$，上述三种模型都有 $d-q^2\le s$。由符号等式和 $r\ge k$，

$$y\le 1+\frac{2+z}{k^2(k+1)}s,\qquad 2\le r+z+s/r.$$

前式在每个 $0\le z<1$ 都由非零自旋 Kerr 取等，所以在截距固定为 1 时系数逐点最优。$z=1$ 只剩零自旋，不能据此声称系数唯一。后式是 2207.08833 式 (54) 取 $\eta=1$ 的归一化形式，在质量公式下 $\Omega=J/(Mx)$。见 `State.correction`、`stu_mass`、`stu_test`、`kerr_sharp`。角速度与物理量换元在此作纸笔解释。

### 状态与下一题

- Lean MCP 持续会话检查目标、诊断和主定理公理。全仓 `lake build` 通过，原 Erdős #677 的警告保留。专题 24 条定理逐项 `#print axioms`，仅用标准三公理，无 sorry、native_decide 或新增公理，未搜索枚举。物理输入为质量公式、第一定律和单位约定。未从场方程推导度规，未做独立复核或人工核对。
- 查重用论文编号、Kerr–Newman、Kerr–Sen、STU、specific heat、thermodynamic bounds、Penrose、Lean 4 等词，查看公开论文、GitHub 检索结果及本地参考索引。[KerrFormalization](https://github.com/abdulrahimiqbal/KerrFormalization) 关注几何，[stu-horizons](https://github.com/headllesslulu/stu-horizons) 关注外视界熵超可加性。暂未找到以上精确区域和逐温度自旋系数的同题证明，检索有限，不能据此认定首创。
- 后续已用[独立电荷的参数化](many-charge-heat.md)覆盖三等电荷及四个独立非负 boost。以下为第一轮选题时的记录。最值得继续查的是 [1806.11134 式 (3.87)](https://arxiv.org/pdf/1806.11134) 中三等电荷、第四荷为零的旋转解。它的质量公式已超出上述形式。可问 $y\le H(z)$ 和带 s 的修正是否仍成立，先验算小电荷极限，再试解析证明。预计 2–4 个会话，未查清后续工作，尚未证明。四个独立电荷与一般旋转解也未覆盖。

## B　任意维 Myers–Perry 热响应下界

[2507.17812 §4.2.1](https://arxiv.org/pdf/2507.17812v1) 式 (70)、(71) 已提出具体结论。[1004.5550](https://arxiv.org/abs/1004.5550) 提供相关热力学函数。下面是纸笔证明路线，未查到同题 Lean 证明。预计标量极值 1 个会话，含求导和端点约 2–3 个，无需枚举。

令 $n=D-2$，$v_i=(2\pi J_i)^2/(S^2+(2\pi J_i)^2)$，$L=n-1-2\sum_i v_i$，$a$ 在奇维为 2，偶维为 1。式 (67)–(69) 给出 $M^n$ 正比于 $S^{n-1}\prod_i(1+(2\pi J_i/S)^2)$。固定角动量得 $nST/M=L\ge0$。下界 $U\ge-(1-a/n)T/S$ 等价于

$$L(L-a)+4n\sum_i v_i(1-v_i)\ge0.$$

难点只在 $0\le L<a$。固定总和，把两个分量向端点移动可减小凹函数和，故若 f 是总和的小数部分，则和至少为 $f(1-f)$。奇维给出 $L(2-L)/4$，偶维给出 $(1-L^2)/4$。有限自旋下每个 $v_i<1$，故 $D\ge6$ 时在 $L=0,a$ 也严格。令 $(n-1-a)/2$ 个分量趋于 1，其余为零，得到常数的尖锐性。可用 Finset 归纳证明小数部分引理。

## C　涨落定理的两种权重能否同时取等？

[Timpanaro，arXiv:2407.10390 §II–III、附录 C](https://arxiv.org/html/2407.10390) 已给出式 (12)–(16) 的极小化和两点分布取等。可研究有限正权情形的逆向命题。设 $u=e^{-\Sigma}$，$E[u]=1$，且 u 非常值。给定两个不同的权重 $\alpha,\beta\in[0,1]$，非恒定电流同时取等是否强迫 u 只有两个取值，且同一 u 下电流确定？

纸笔思路为用加权平方差证明唯一极小化子形如 $(A+Bu)/(1-\alpha+\alpha u)$。若 u 有至少三个值，两种表达交叉相乘得到的至多二次多项式恒零。分母线性无关，只能给出恒定电流。反向在两个 u 上插值。需另处理 $u=1$ 恒成立的退化情形。预计 1 个会话，不需枚举。[CrooksJarzynskiLean](https://github.com/kiyo-e/CrooksJarzynskiLean) 覆盖相邻的涨落定理。未定位到上述逆命题的完整先例，未核完全部后续文献。此逆问题为本轮选题，不归于作者。
