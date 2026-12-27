# Erdős 677 所需的可变二元式估计如何由有界次数雅可比估计推出

## 1. 结论与核验范围

[两个平方读数](erdos677-moving-forms.md)用整点，[退化分支 §7](erdos677-moving-degenerate.md)用有理点。两者都由下述命题覆盖。取 $r\in\{4,5\}$、$d=r-1$。对每个固定 $\eta>0$，存在常数 $C_\eta$，使每个无重根的 $d$ 次整多项式 $f$ 和每个既约有理点 $[M:N]$，其中 $N>0$，只要 $f(M/N)\ne0$，都满足
$$
 (d-1-\eta)\log\max(|M|,N)
 \le \log\operatorname{rad}\left|N^{d+1}f(M/N)\right|
          +C_\eta(1+\log\|f\|_1).                                   \tag{M}
$$
这里 $\|f\|_1$ 是系数绝对值之和，$\operatorname{rad}(1)=1$。对应的齐次式 $F(T,W)=W^{d+1}f(T/W)$ 含无穷远处的一个单根。整点取 $N=1$。若要右侧只计本原式的素因子，可先将 $f$ 除以内容，所得系数范数不增。

**核验范围。** 本页纸笔证明外部命题 (J) 蕴含 (M)，包括 $\eta=1/4$。外部仓库固定为 [openai/math 的 0364b3e06d1c3b91010358658966a9ae79491f15](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15)。对照了[仓库列出的形式化范围](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md)和相关 Lean 源码，未找到与[预印本 Moving binary forms 原文](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L171-L197)直接对应的完整 Lean 声明。下文改用其 Vojta 项目内明确给出证明项的有界次数雅可比估计。该估计的最终装配未见额外数学假设。未在本项目编译外部依赖或对其完整依赖闭包做公理审计，亦未把下述推导形式化。因此本文在本项目中保留 (J) 作为外部输入。本文无需普通 $abc$ 推出可变系数的统一常数，也不声称复核了预印本的全部结论。

## 2. 外部命题 (J) 的精确接口

以下路径均固定到上述版本。命名空间前缀为 `OAI.NumberTheory.Vojta.Geometry`。

* [ArithmeticJacobian/HeightCriterion.lean 第 41–74 行](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticJacobian/HeightCriterion.lean#L41-L74) 定义 `IsEval`、`step`、`penalty` 和命题 `ArithmeticJacobian.BoundedDegreeJacobianBound`，后者即 (J)。
* [ArithmeticJacobian/BoundedDegree.lean 第 57–58 行](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticJacobian/BoundedDegree.lean#L57-L58) 的 `boundedDegreeJacobianBound` 有三个前提。`DlogIsometry`、`ArithmeticLimitTheorem`、`TensorBound` 在 [RationalReduction.lean 第 26–31 行](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/RationalReduction.lean#L26-L31) 同时填入，所得中间项就是该处的 `nf`。那里的参数 `h` 可取 [Jacobian/IntegerBound.lean 第 21–24 行](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerBound.lean#L21-L24) 的无参数定理 `Jacobian.integerJacobianBound`。
* 具体装配见 [dlogIsometry](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/LogDifferential/Isometry.lean#L255)、[Boundary.rational](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Boundary/TruncatedCosts.lean#L399)、[arithLimitTheorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticLimit/Jacobian.lean#L211)、[tensorBound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Slope/TangentTensorBound.lean#L15) 和 [InvariantTheory.tensorPrinciple](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/InvariantTheory/TensorCertificate.lean#L256)。只复核了这些接口怎样连接，未逐项核对下游全部证明。

将 (J) 写成本页的记号。取非主超滤 $\mathcal U$ 于 $\mathbb N$，数域 $E_i$ 的次数 $D_i=[E_i:\mathbb Q]$ 有统一上界，$H_i\to\infty$。设 $K/\mathbb Q$ 为有限生成域，有取值映射 $\mathrm{ev}_i:K\to E_i$，使每条固定的加法、乘法以及零、一等式在 $\mathcal U$ 意义下最终成立。设对每个固定 $y\in K$ 都有
$h(\mathrm{ev}_i(y))=O_y(H_i)$，同样只要求在 $\mathcal U$ 意义下最终成立。取 $\Omega_{K/\mathbb Q}$ 的一组基 $\mathcal B$，以及有限非空族 $g_j$，每个 $g_j$ 是与基等长的元组，所有分量均非零。设
$$
 J_j=\det_{\mathcal B}(d\log g_{j,1},\ldots,d\log g_{j,s})\ne0 .
$$
则对每个固定 $\epsilon>0$，在 $\mathcal U$ 意义下最终对每个选择函数 $v\mapsto j(v)$ 同时有
$$
 \sum_v w_v\bigl(\log |\mathrm{ev}_i(J_{j(v)})|_v
      -\operatorname{pen}_v(\mathrm{ev}_i(g_{j(v)}))\bigr)
 \le \frac{\log|\operatorname{Disc} E_i|}{D_i}+\epsilon H_i .         \tag{J}
$$

**绝对值、高度和罚项。** 这里 $v$ 走遍 $E_i$ 的各处。无穷处用通常模长，实、复处的权重分别为 $1/D_i,2/D_i$。在 $v\mid p$ 的有限处，记 $e_v,f_v$ 为分歧指数和剩余次数，$\operatorname{ord}_v$ 在一致化元上取一。归一化为
$$
 |y|_v=p^{-\operatorname{ord}_v(y)/e_v},\qquad
 w_v=e_v f_v/D_i,\qquad
 w_v\operatorname{step}_v=\frac{e_v f_v}{D_i}\frac{\log p}{e_v}
                  =\frac{f_v\log p}{D_i}.
$$
无穷处罚项恒为零。每个有限处仅当至少一个分量非单位才罚一步。每个底处上方的权重和为一。对非零 $y\in E_i$，
$$
 \sum_v w_v\log|y|_v=0,\qquad
 h(y)=\sum_v w_v\log\max(1,|y|_v).
$$
特别地 $h(M/N)=\log\max(|M|,N)$，这里不额外乘或除以 $D_i$。所有非零数仅在有限多个有限处非单位。

可对照固定版本的 [分歧指数、剩余次数与绝对值](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L77-L125)、[有理素数的绝对值](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Arith/Place/Value.lean#L122-L136)、[权重](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L170-L186)、[底处权重和](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Arith/Place/Product.lean#L257-L264)、[高度定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Defs.lean#L30-L47)及[在任意数域中计算归一化高度](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Basic.lean#L82-L100)。

## 3. 把根变成代数整数并保留有理点分母

固定 $d,\eta$，反设 (M) 没有统一常数。取反例序列，记 $z_i=M_i/N_i$ 既约，$N_i>0$，并令
$$
 \begin{gathered}
 H_i=\log\max(|M_i|,N_i),\qquad B_i=\|f_i\|_1,\qquad
 A_i=N_i^{d+1}f_i(z_i)\in\mathbb Z\setminus\{0\},\\
 (d-1-\eta)H_i>\log\operatorname{rad}|A_i|+i(1+\log B_i).
 \end{gathered}                                                      \tag{1}
$$
故 $H_i\to\infty$ 且 $1+\log B_i=o(H_i)$。取 $f_i$ 的首项系数 $a_i\ne0$，令
$$
 G_i(T)=a_i^{d-1} f_i(T/a_i),\qquad x_i=a_i z_i .
$$
则 $G_i$ 是首一整多项式，$G_i(x_i)=a_i^{d-1} A_i/N_i^{d+1}\ne0$。将互异根任意编号为 $\beta_{i,1},\ldots,\beta_{i,d}$，取分裂域 $E_i$。于是 $D_i=[E_i:\mathbb Q]\le d!\le24$，各根都是代数整数，任一复嵌入下均有 $|\beta_{i,j}|\le2B_i$，由 $f_i$ 的 Cauchy 根界乘 $|a_i|$ 即得。使用 $x_i=a_i z_i$ 及 $z_i=x_i/a_i$ 两个方向的乘法高度界，有
$$
 |h(x_i)-H_i|\le\log |a_i|\le\log B_i .
$$
即使 $a_i$ 与 $N_i$ 有公因子也成立。

还需要判别式代价小。指数各小于 $d$ 的根单项式张成 $E_i$ 的有理向量空间，因为各根满足首一 $d$ 次方程，有限维整环 $\mathbb Q[\beta_{i,1},\ldots,\beta_{i,d}]$ 是域。从中选 $D_i$ 个作基。这组代数整数生成的整格在 $\mathcal O_{E_i}$ 中有有限指数，故其判别式绝对值至少为 $|\operatorname{Disc}E_i|$。各嵌入矩阵元绝对值至多 $(2B_i)^{d(d-1)}$，矩阵行列式的平方给这一整格判别式，故
$$
 \frac{\log|\operatorname{Disc}E_i|}{D_i}\ll_d 1+\log B_i=o(H_i).
                                                                    \tag{2}
$$

## 4. 不要求各次分裂域同构

取非主超滤 $\mathcal U$，在特征零超积域 $E=\prod_{\mathcal U}E_i$ 内记
$$
 \beta_j=[(\beta_{i,j})],\quad x=[(x_i)],\quad
 L=\mathbb Q(\beta_1,\ldots,\beta_d),\qquad K=L(x).
$$
这里 $E_i$ 可以互不相同。对 $K$ 每个元素选一个固定有理式代表，逐点代入各根和 $x_i$，分母为零时任取值零。这给出 (J) 所需的 $\mathrm{ev}_i$。同一元素的两个代表在超积域内相等，故它们在 $\mathcal U$ 的某个成员上逐点相等。对任一固定运算关系，这一性质就给出 `IsEval`。只在所需关系为有限组时取交，绝不要求某个 $i$ 上的 $\mathrm{ev}_i$ 在整个域上成为同态。

每个固定的 $L$ 元素的取值高度是 $O(1+\log B_i)$，由根界与固定有理式的和、积、倒数高度界得到。若 $x$ 在 $L$ 上代数，就有非零关系 $\sum_{j=0}^m c_j x^j=0$，$c_m\ne0$。这一个关系及首项非零在 $\mathcal U$ 上最终同时成立。对该数域多项式用根高度界得
$$
 h(x_i)\le \log 2+\sum_{j<m} h(\mathrm{ev}_i(c_j/c_m))
        \ll 1+\log B_i.
$$
该界可逐处用首一多项式的 Cauchy 根界，有限处省去因子二。它与 $h(x_i)\ge H_i-\log B_i$ 矛盾。因此 $x$ 超越于 $L$。同时 $h(x_i)\le H_i+\log B_i$，故 $K$ 中任一固定有理式均满足 (J) 的 $O_y(H_i)$ 要求。

从 $\beta_1,\ldots,\beta_d$ 选取 $L/\mathbb Q$ 的超越基 $b_1,\ldots,b_m$，允许 $m=0$。每个 $b_l$ 都是某个固定编号的根，取值 $b_{i,l}$ 在 $\mathcal U$ 意义下最终非零。由于特征零且 $x$ 超越于 $L$，有微分基
$$
 \mathcal B=(d\log b_1,\ldots,d\log b_m,dx).
$$
确实 $K$ 是 $\mathbb Q(b_1,\ldots,b_m,x)$ 的有限可分扩张，前 $m$ 个基向量由 $db_l$ 乘非零系数 $1/b_l$ 得到。取 $d$ 个元组
$$
 g_j=(b_1,\ldots,b_m,x-\beta_j).
$$
各 $d\beta_j$ 属于前 $m$ 个微分的张成空间，按最后一个坐标展开得
$$
 J_j=1/(x-\beta_j)\ne0.                                           \tag{3}
$$
有限个元组及行列式的取值都可同时按此式代入，仍只用超滤的有限交。

## 5. 逐处选择与统一计数

下文暂省略指标 $i$，令 $t_j=x-\beta_j$ 表示本次取值，均为非零数域元素。每处选 $a=a(v)$ 使 $|t_a|_v$ 最小。由 (3)，这使对数雅可比 $-\log|t_a|_v$ 最大。对每个 $t_j$ 用乘积公式有精确等式
$$
 \sum_v w_v\log|\mathrm{ev}_i(J_{a(v)})|_v
   =\sum_v w_v\sum_{j\ne a(v)}\log|t_j|_v .
$$
右侧恰有 $d-1$ 个局部项。在有理点情形，分母可能承担几乎全部高度，故要在所有处保留下界。

记 $c_v$ 在有限处为一、无穷处为二。对 $j\ne a$ 有
$$
 |\beta_a-\beta_j|_v=|t_j-t_a|_v\le c_v|t_j|_v,\qquad
 |x|_v\le c_v\max(|t_j|_v,|\beta_j|_v).
$$
利用第一式控制 $1/|t_j|_v$，得到
$$
 \max(1,|x|_v)
 \le c_v^2 |t_j|_v\max(1,|\beta_j|_v)\max(1,|\beta_a-\beta_j|_v^{-1}).
$$
取对数后对 $j\ne a$ 求和。根的误差可加到所有根，根差的误差可加到所有无序根对，二者均非负。再对 $v$ 加权求和，后两类误差至多是
$$
 \sum_j h(\beta_j)+\sum_{j<l}h((\beta_j-\beta_l)^{-1})
 \le d\log(2B_i)+\binom d2\log(4B_i).
$$
这里用了 $h(y^{-1})=h(y)$、各根与根差都是代数整数以及所有复嵌入下的根界。$c_v$ 的总费用至多为 $2(d-1)\log 2$。于是
$$
 \sum_v w_v\log|\mathrm{ev}_i(J_{a(v)})|_v
 \ge(d-1)h(x_i)-O_d(1+\log B_i)
 \ge(d-1)H_i-O_d(1+\log B_i).                                       \tag{4}
$$

对罚项分开考察 $p\mid N_i$ 和 $p\nmid N_i$。

* 若 $p\mid N_i$，则 $p\mid A_i$，因为 $A_i=N_i\cdot(N_i^df_i(M_i/N_i))$。这正是无穷远标记的作用。即使 $t_{a(v)}$ 有极点，亦只罚一步。
* 若 $p\nmid N_i$，则所有 $t_j$ 在 $v\mid p$ 处都是局部整数。因此 $t_{a(v)}$ 非单位将迫使 $\prod_j t_j=G_i(x_i)=a_i^{d-1}A_i/N_i^{d+1}$ 非单位，即 $p\mid a_i A_i$。

一个有理素数上方的**全部**素处即使都收费，也只需 $\sum_{v\mid p} f_v\log p/D_i\le\log p$。另有某个 $b_{i,l}$ 非单位时，该处的 $\operatorname{step}_v$ 至多为 $-\log|b_{i,l}|_v$，因为它是非零代数整数。由乘积公式和根界，每个 $l$ 的这些加权费用之和至多为 $\log(2B_i)$。因此
$$
 \sum_v w_v\operatorname{pen}_v(\mathrm{ev}_i(g_{a(v)}))
 \le\log\operatorname{rad}|A_i|+O_d(1+\log B_i),                     \tag{5}
$$
其中 $a_i$ 的额外素因子只花费 $\log|a_i|\le\log B_i$。

最后以 $\epsilon=\eta/2$ 使用 (J)。由 (2)、(4)、(5)，在 $\mathcal U$ 意义下最终有
$$
 (d-1-\eta/2)H_i\le\log\operatorname{rad}|A_i|+O_d(1+\log B_i),
$$
与 (1) 矛盾。由此对各 $d$ 得到 (M)，两常数取大即可。这个证明没有求出 $C_\eta$ 的数值。

## 6. 第四个移动标记

在[退化分支 §7](erdos677-moving-degenerate.md)取 $t_0=c_0/d_0>2$、$d_0>0$ 和 $t=M/N>2$，$t\ne t_0$，$M,N$ 互素且 $N>0$。取 $f(T)=(T^2-4)(d_0T-c_0)$，三根互异，$\|f\|_1=5(c_0+d_0)$，且
$$
 N^4f(M/N)=N(M^2-4N^2)(d_0M-c_0N).
$$
因此 (J) 对每个固定 $\eta>0$ 给出所需的
$$
 (2-\eta)h(t)\le\log\operatorname{rad}|N(M^2-4N^2)(d_0M-c_0N)|
                  +O_\eta(1+\log(c_0+d_0)).
$$
常数与两个有理点的分子分母无关，可先固定 $\eta$ 取上极限再令 $\eta\downarrow0$。在 (J) 作为外部输入的前提下，这一步无需另加有理点版本的猜想。
