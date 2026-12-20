# 多个独立电荷下的黑洞热响应

[上一轮的记号与文献](rotating-heat.md)沿用至此。本轮的问题是，增加电荷数会怎样改变固定无量纲温度下的热响应范围？结论包含三个层次。

| 适用对象 | 电荷数 | 正温度下的结果 |
|---|---|---|
| Emparan 的四维静态解 | 任意有限 $n\ge2$ | $L_n(z)\le y\le1$，区间内每一点均可达 |
| 四维渐近平坦旋转 STU，非负 boost，含静态极限 | 四个独立电荷，允许为零或相等 | $L_4(z)\le y\le H(z)$，区间内每一点均可达 |
| 下面定义的等权旋转热力学模型 | 任意有限 $n\ge2$ | $L_n(z)\le y\le H(z)$，区间内每一点均可达 |

物理解释的依据见下文。末行只要求给定的热力学函数，不能由此断言任意 n 都有相应的旋转时空。增加 n 通常也改变理论的场内容。固定 n 时允许某些电荷为零。把零电荷项删去会改变权重和物理模型。

## 精确范围

取 $x=S/\pi$，所有电荷与角动量 J 在求导时固定。定义

$$U=(\partial T/\partial S)_{J,Q},\quad z=4\pi\sqrt x\,T,\quad y=4\pi^2 x^{3/2}\left(U+\frac{3T}{2S}\right).$$

在 $0<z\le1$，令

$$L_n(z)=z\left(1+\frac{1-z^n}{2(n-1)-(n-2)z^n}\right),\quad
k=\frac{\sqrt{z^2+8}-z}{2},\quad H(z)=\frac{4-z^2}{2k}-\frac z2.$$

- 固定 z 的两个区间共用同一个下端点。取零自旋，让至多一个电荷非零即可达到。静态上端点当且仅当所有电荷绝对值相同。$n=1$ 静态时恒有 $y=1$。旋转上端点由无电荷 Kerr 达到。
- 对每个 $0<z<1$，有 $z<L_{n+1}(z)<L_n(z)\le z+z/n$。因此 n 越大，可达区间越宽，且跨所有有限 n 的下确界为 z，无有限 n 能取到。$z=1$ 时各界同时等于 1。
- $L_2=(3z-z^3)/2$ 正好对应上次的 Kerr–Sen 下界。四电荷中，取 $z=1/2$，有 $L_4=109/188<11/16=L_2$。可取质量参数 $m=1$，$J=0$，第一项的无量纲电荷平方为 960，其余为零。此时 $X=(16,1,1,1)$，$A=2$，$g=47/62$。增加了可独立承载电荷的场，即使只激发一个场，也能突破两电荷下界。
- 上次的自旋修正也成立。令 $s=4J^2/x^2$，则 $k^2(k+1)(y-1)\le(2+z)s$。它与 $y\le H(z)$ 可同时使用。无电荷 Kerr 的逐温度取等见前一模块的 `RotatingHeat.kerr_sharp`。
- 零温端单独处理。取下文 $c=0,m>0$ 的代数表达式，$0<y\le\sqrt2$ 且每点可达。这里没有在奇异参数点相除求导，未证明 $m\to0$ 的其他极端分支也满足同一结论。

## 物理输入及归一化

1. [Emparan，Composite black holes in external fields](https://arxiv.org/pdf/hep-th/9610170)，式 (1.3)、(6.3)–(6.6)。取无外场、无加速的非极端静态解，$m=r_0/2$，$e_i=\hat q_i$。引力质量和面积给出 $M=\frac1n\sum\sqrt{m^2+e_i^2}$，$x=\prod(\sqrt{m^2+e_i^2}+m)^{2/n}$。这是任意 n 有物理来源的部分。
2. [Cvetič、Gibbons、Lü、Pope，Killing Horizons](https://arxiv.org/pdf/1806.11134)，式 (3.62)–(3.68)、(3.79)–(3.84)。取四个非负 boost，$e_i=4Q_i$，$e_i=m\sinh(2\delta_i)$，所以 $(\sqrt{m^2+e_i^2}\pm m)/2$ 分别等于 $m\cosh^2\delta_i$ 和 $m\sinh^2\delta_i$。下面的 $P^2,N^2$ 即 $m^2\Pi_c,m^2\Pi_s$。文献的三等电荷加第四荷为零、式 (3.87)，已经包含在这个参数化中，无需求出显式的 $M(S)$。未对 (3.87) 的印刷表达式另做逐项恒等验证。
3. [Lu、Lü、Yang，式 (7)](https://arxiv.org/pdf/2610.35264v1) 的静态区间为 $z\le y\le1$，这里给出了上述族的精确下界及旋转外推的替代形式。亦可对照 [Lu、Lü §3](https://arxiv.org/pdf/2507.17812v1) 的逐例旋转界。

取正权重 $p_i$，和为一。上述物理实例使用 $p_i=1/n$。记

$$E_i=\sqrt{m^2+e_i^2},\quad P=\prod((E_i+m)/2)^{p_i},\quad N=\prod((E_i-m)/2)^{p_i},\quad M=\sum p_i E_i.$$

令 $D=P^2-N^2>0$，$R=P^2+N^2$，取外视界

$$c=\sqrt{1-J^2/D^2},\qquad x=2(R+cD),\qquad 4\pi T=2mc/x.$$

这里 $J^2<D^2$，故 $0<c\le1$。静态取 $c=1$ 得 $x=4P^2$。代码中 `H` 对应 D，`L` 对应 R，`cap` 对应上界 H。按参考态的 m 选择固定单位，使参考态 $m=1$，附近参数记为 u，求导时不改变单位。用 $X_i=(E_i(1)+1)/2$ 编码 $e_i^2=4X_i(X_i-1)$。$A=P(1)$，$B=N(1)$，$g=\sum p_i/(2X_i-1)$。因 $PN$ 固定，代码直接令 $N(u)=AB/P(u)$，也包括零电荷。单位换元、面积熵关系、从文献到模型的识别为纸笔推导。Lean 输入从这些函数开始，不涉及场方程。电荷只通过平方进入，不能外推到 $\Pi_s<0$ 的 STU 分支。

## 证明提纲与源码

### 1. 固定守恒荷的求导

[ChargeThermodynamics](../LeanSmallProblems/BlackHoles/ChargeThermodynamics.lean) 的 `Data.reduction`、`Data.physical`。在参考态，$M'=g$，$P'=gA$，$N'=-gB$，$x'=2gx/c>0$。同时验证 $4M'/x'=4\pi T$。由 $\theta=4\pi T$，

$$y=x\sqrt{x}\,\theta'/x'+3z/2
=\frac{c+c^2/g+2(1-c^2)R/D}{\sqrt{x}},\qquad z=\frac{2c}{\sqrt{x}}.$$

最后一项来自固定 J 时 $c$ 的变化。直接把 c 当常数会漏掉这项。代码中 `Data.Z`、`Data.Y` 是沿 u 参数的值，`Data.zeta`、`Data.response` 是消去导数后的表达式。

### 2. 任意正权重的上界

[ManyChargeHeat](../LeanSmallProblems/BlackHoles/ManyChargeHeat.lean) 的 `Data.main`、`Data.static`。对 $1/X_i$ 和 $1-1/X_i$ 分别用加权 AM–GM，得 $A-B\ge1$。用 $2t/(1+t)$ 在 g 处的切线控制 $1/X_i$，再用 AM–GM，得 $1/g\le2A-1$。

设 $a=1/(A-B)$，$v=(A+B)/(A-B)$，$W^2=v^2+2cv+1$，则 $a\le1$、$v\ge1$。构造可用前一模块判据的等电荷比较态，$Z=2c/W$，$Y=(c+v+(1-c^2)/v)/W$。原态与比较态的 s 完全相同，且 $z=aZ$，$y\le aY+(1-a)(1-s)$。由 `compare_k`、`transfer` 同时得到上界和自旋修正。

### 3. 等权精确下界与旋转区间

[ChargeEnvelope](../LeanSmallProblems/BlackHoles/ChargeEnvelope.lean) 的 `Data.concentration`、`Data.lower_bound`、`region`。函数 $f(t)=1-1/(2t-1)$ 在 $t\ge1$ 上满足 $f(uv)\le f(u)+f(v)$。因此 $n(1-g)\ge f(A^n)$。再用 $z\ge c/A$、$1-c^n\le n(1-c)$ 和 $R/D\ge1$，得到 $y\ge L_n(z)$。

反向固定 z，令 c 在 $[z/k,1]$ 上变化。取 $A=\sqrt{2c^2/((1+c)z^2)}$，一个 $X_i=A^n$，其余为 1，故 $B=0$。令 $J=D\sqrt{1-c^2}$。沿这条路径温度 z 不变，两端分别是无电荷 Kerr 与单个非零电荷的静态解。用介值定理实现整个区间，未假设路径单调。

### 4. 静态区间及电荷数效应

[ChargeStatic](../LeanSmallProblems/BlackHoles/ChargeStatic.lean) 的 `static_region`、`static_equality`、`lower_step`、`lower_rate`、`zero_region`。取 $u=1/z$，令 $1\le t\le u$，一个 $X_i=t(u/t)^n$，其余取 t。几何平均恒为 u，沿路径从下界连续走到等电荷上界。下界严格递减由 $nz^n(1-z)\le1-z^n$ 得出。

## 验证与查重范围

- Lean MCP 检查诊断、目标及主结果。全仓 `lake build` 通过，保留既有 Erdős #677 警告。四个新增模块 16、22、15、13 条公开定理从导入后逐条 `#print axioms`，仅有标准三公理。无新增公理、sorry 或 native_decide，未搜索枚举。尚待独立复核和人工核对。
- 通过论文编号和 Emparan、composite black holes、STU、four-charge、specific heat、rotating、entropy bound、Lean 等词查找。已有 [stu-horizons](https://github.com/headllesslulu/stu-horizons) 的四电荷旋转熵超可加性 Lean 证明。[2611.20328](https://arxiv.org/abs/2611.20328) 的摘要讨论带规范耦合的成对等电荷静态解。暂未定位本页完整区域及随 n 严格变化的同题先例，不据此主张首创。
- [后续研究](slow-rotation.md)已证明任意正权重静态区间由最小权重决定，并在无轴子理论下构造任意 n 的一阶慢旋转解，发现这里的旋转热力学模型一般无法通过角速度检验。负电荷乘积时的旋转上界与一般有限旋转解仍待研究。对 AdS、高维和一般电磁双荷解均未作结论。
