# Erdős 677 的两个平方读数与可变二元齐次式

## 1. 外部输入和结论的边界

取 OpenAI 数学仓库的固定版本 [0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15)。主引理只用 [The abc conjecture, Theorem B, Moving binary forms](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L171-L197) 的两个固定次数。该文[使用张量的 adelic comparison theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L3497-L3513)。下文把外部输入称为 (M)，**所有调用 (M) 的结论均有条件**。见[源码核对](erdos677-openai-audit.md)。

只取底域 $\mathbb Q$、次数 $r=4,5$、$\eta=1/4$、点 $(z:1)$，$z\in\mathbb Z$。取 $d=r-1$ 次整多项式 $f$ 无重根，齐次式为 $W^{d+1}f(T/W)$，即另外标记无穷远点。对 $f(z)\ne0$ 有
$$
 (d-1-1/4)\log\max(1,|z|)\le\log\operatorname{rad}(|f(z)|)
       +C(1+\log\|f\|_1).                                          \tag{M}
$$
$\|f\|_1$ 是系数绝对值之和。原定理在每个素数处把多项式系数和点坐标分开本原化。去掉整式的内容只会减少右边被计数的素数，$\mathbb Q$ 的对数判别式为零。常数可对这两个次数共用。固定三点 $0,1,\infty$ 的普通 abc 结论本身没有给出这里随系数变化的统一性。

**在 (M) 下**，若两条整数二次式在同一整数 $z$ 处取平方，判别式均非零，且不成比例，则
$$
 |z|\le (2+\text{六个系数绝对值之和})^{O(1)}.                         \tag{1}
$$
不要求首项同平方类、根有理、根集不交或系数固定。对 677，这在任意充分大的 $k$ 上排除全部 $P=k^{O(1)}$、$DK\ne0$、$p,q,pq$ 均为正非平方的实际碰撞。这里 $P\ge1,\ \lambda_3\ge1/P$，参数见[联立平方](erdos677-pell-joint.md) §1。以前的共同首项方法只处理 $pq$ 为平方的情形。

## 2. 只用三个或四个根

写
$$
 f_1(T)=AT^2+BT+C,\quad f_2(T)=DT^2+ET+F,\quad
 u=AE-DB,\quad v=AF-DC,\quad R=v^2-u(BF-CE).
$$
本节 $D$ 表示第二个首项。设 $AD\ne0$，两判别式不为零，$(u,v)\ne(0,0)$。$R$ 是两式结式。定义 $L=uT+v$，
$$
 L_1=AuT+Bu-Av,\qquad L_2=DuT+Eu-Dv .
$$
直接展开
$$
 L L_1=u^2 f_1-A R,\qquad L L_2=u^2 f_2-D R.                          \tag{2}
$$

* 若 $R\ne0$，取 $f=f_1 f_2$。其次数四、无重根，$f(z)$ 为平方。
* 若 $R=0$，必有 $u\ne0$，取 $f=L L_1 L_2$。由 (2) 和两判别式非零，$L$ 不与任一 $L_i$ 成比例。$L_1,L_2$ 的系数行列式为 $u^3$，故三根互异。对任一整除 $f(z)$ 的素数，它必整除 $L(z)L_1(z)$ 或 $L(z)L_2(z)$，二者都是平方。因此它的平方整除 $f(z)$。这里无需估计任何例外素数。

两种情况下
$$
 \operatorname{rad}(|f(z)|)^2\le |f(z)|\le H |z|^d\quad (|z|\ge1),
$$
其中 $H\ge2$ 可取为各因子的系数绝对值之和的乘积加二。$H$ 是原系数的多项式量级。(M) 乘四再指数化，给出某个统一自然数 $e$ 使
$$
 |z|^{4d-5}\le H^e\operatorname{rad}(|f(z)|)^4.
$$
非零时合并得 $|z|^{2d-5}\le H^{e+2}$。若格值为零，非零首项为整数，直接比较最高项和低次项得 $|z|\le H$。这就证明了 (1)。在这里，少标记无穷远点会损失一次高度，三根情形将无法推出 (1)。

**适用边界。** 只剩两个不同根时一般不能成立。取两条相同的二次式 $2T^2+1$，令 $x+z\sqrt2=(3+2\sqrt2)^j$，则 $2z^2+1=x^2$ 且 $z$ 无界。原来 [PellRunge](../LeanSmallProblems/Erdos677/PellRunge.lean) 的等首项定理能无条件给出显式门槛，该范围继续使用原证明。

## 3. 接到 677

回到 [PellJoint.read_square](../LeanSmallProblems/Erdos677/PellJoint.lean) 的记号，$p=b^2+4a^2D,\ q=c^2+4a^2D$。直接取
$$
 Z=SX=RY-K,\quad
 f_1(T)=pT^2-2bUT+U^2,\quad f_2(T)=q(T+K)^2-2cV(T+K)+V^2.
$$
$f_1(Z)=[a(S^2+DX^2)]^2$、$f_2(Z)=[a(R^2+DY^2)]^2$。两判别式为 $-16a^2DU^2,-16a^2DV^2$。假设 $aDX Y\ne0,\ p,q>0$ 且 $p,q,pq$ 均非平方。由 $(2aS+bX)^2-pX^2=4aU$ 等式得 $U\ne0$，同理 $V\ne0$。若两式成比例，$q f_1(Z)=p f_2(Z)$。当第一个值非零，立即得 $pq$ 为有理平方，故是整数平方。若为零，$Z$ 本身已是一个低次小系数整式的根。因此 (1) 的高度界总可用。

系数均为 $(kP)^{O(1)}$，由此 $|Z|\le(kP)^{O(1)}$。若 $S\ne0$ 则 $Y<X\le|Z|$，若 $S=0$ 则 $U=-aDX^2$ 也给出多项式上界。故在 (M) 下存在绝对常数 $C_*$，使
$$
 Y>(kP)^{C_*}\quad\Longrightarrow\quad
 \text{此分支无严格候选}.
$$
[六频下界](erdos677-sums.md)使充分大 $k$ 的真实碰撞在每个固定的 $P=k^c$ 范围内都满足门槛。还允许 $P=Y^\delta$，其中 $\delta>0$ 固定且 $\delta C_*<1$。这一结论消除了[八次方向](erdos677-third-square.md)中低次独立关系难以构造的分支，无需先假设第三条短行能提供额外方程。

若是一个一次式和一个二次式无重根、根集不交，直接取乘积为 $f$，用 $d=3$ 即得同样结论。其他分支的分类与仍然存在的限制见[退化读数](erdos677-moving-degenerate.md)。

**形式化接口。** [MovingRadical](../LeanSmallProblems/Erdos677/MovingRadical.lean) 证明三因子素数支撑。[MovingForms](../LeanSmallProblems/Erdos677/MovingForms.lean) 中的 pair_bound、distinct_classes、pell_bound 分别对应一般非比例、不同平方类和 677 的读数。取两种因子分解的系数预算的较大者 cost，所得界为 $|SX|\le\mathrm{cost}^{\,e+2}$，前提 Moving e 见[核对说明](erdos677-openai-audit.md)。这一前提可由[外部雅可比估计](erdos677-jacobian-bridge.md)纸笔推出，尚未在本项目中核验整条推导。
