# Erdős 677 的单侧平方判别式与重根

本页使用[联立 Pell 方程](erdos677-small-dual.md)、[第三逐次极小值及曲线计数](erdos677-curve-step.md)与[倒数迹](erdos677-dual-bend.md)。以下是纸笔证明，未枚举，尚未形式化。

## 1. 范围与结论

取 $k\ge5,\ T\ge k^{24},\ T\le Y\le2T,\ 1<X/Y<\xi=(B/A)^{1/k}<4$，$A,B$ 正整数互素且 $AB\mid L_{k-1}$。要求 $(X,Y)$ 满足[严格五系数条件](erdos677-bent-rows.md)。令 $\lambda_3$ 是同一格的第三逐次极小值，固定 $P\ge1$，并假设 $\lambda_3\ge 1/P,\ Y\ge k^{24}P^4$。对前两条极小行的叉积，沿用[共同平方类](erdos677-pell-joint.md)的 $D,K,J,L,U,V,R,S,a,b,c,p,q$，其中
$$
 C=k^2-1,\quad n=8(k^2-4),\quad a=Cn,\qquad
 p=b^2+4a^2D,\quad q=c^2+4a^2D .
$$
设 $DK\ne0$。记 $e=[\mathbb Q(\xi^2):\mathbb Q]\le k/\gcd(k,2)$。对充分大的 $k$，在上述范围内有下表的高度界，均适用于严格候选。数量一列只对原题两段最小公倍数相等的**实际碰撞**计数。固定 $k,P$ 后跨所有 $A:B$ 和所有允许的高度带合计，某点只要存在一个带及相应叉积满足本行条件就计入一次。

| 额外条件 | $\log Y$ 上界 | 不同实际碰撞总数上界 |
|---|---|---|
| $p,q$ 至少一个是正平方 | $3e\log k+(e/2)\log P+O(k)$ | $\ll k^{7+o(1)}P^3$ |
| $p,q$ 至少一个为零 | $2e\log k+e\log P+O(k)$ | $\ll k^8P^3$ |
| 上行的重根侧还满足 $h=0$，见 §2 | $e\log k+(e/2)\log P+O(k)$ | $\ll k^5P^2$ |

隐常数绝对，$o(1)$ 随 $k\to\infty$ 一致于 $P$。各行可以重叠。首行特别包括 $pq$ 非平方且恰一侧是正平方的情形，若两侧均为正平方，真实碰撞另有[更强的配对约分](erdos677-pell-joint.md)可用。对于 $P=1$，首行的 $k\log k$ 系数至多是奇长的 $3$ 和偶长的 $3/2$。取任意固定 $P=k^\alpha,\ \alpha\ge0$ 时，[六频下界](erdos677-sums.md)保证充分大 $k$ 的真实碰撞自动满足所需的多项式高度下限。

## 2. 从一侧根读出二次因子

为兼顾两种顺序，若选第一侧则取
$$
 (x,s,y,r,\kappa,b_1,b_2,U_1,U_2,\eta)=(X,S,Y,R,K,b,c,U,V,\xi^2).
$$
若选第二侧则取 $(Y,R,X,S,-K,c,b,V,U,\xi^{-2})$。由严格读数有 $(x/y)^2=\eta+O(k^2/Y^2)$。两个方向都满足
$$
 \begin{aligned}
 b_1&=5CJ+3n\kappa,\qquad b_2=5CJ-3n\kappa,\\
 2U_1&=CL-n\kappa J-b_1\kappa,\qquad U_2=U_1+(n+5C)\kappa J,\\
 a(s^2-Dx^2)+b_1sx&=U_1,\quad a(r^2-Dy^2)+b_2ry=U_2,\quad ry=sx+\kappa .
 \end{aligned}                                                     \tag{1}
$$
由[极小值缩放式 (3)](erdos677-curve-step.md)知
$$
 |D|\ll k^4P^2,\quad |J|+|\kappa|\ll k^4P,\quad
 |b_1|+|b_2|\ll k^6P,\quad |U_1|+|U_2|\ll k^{10}P^2.
$$
置 $p_1=b_1^2+4a^2D$，则 $(2as+b_1x)^2-p_1x^2=4aU_1$，所以 $p_1<0$ 不可能。

**若 $p_1$ 为正平方。** 左边分成两个整数因子，其差的绝对值至少 $2x$，积的绝对值 $\ll k^{14}P^2<x$，故 $U_1=0$。此时 $s/x$ 为一个有理根，且 $w=as/x$ 是首一整式 $w^2+b_1w-a^2D$ 的根，故为整数。取 $h=0$。

**若 $p_1=0$。** 这时 $D=-d^2,\ d=-b_1/(2a)$，因 $D$ 为整数，$d$ 也为整数。取 $w=ad,\ h=s-dx$，则 $U_1=ah^2$，$|h|\ll k^3P$。此时 $p,q$ 不能同时为零，否则 $b^2=c^2$ 与 $K\ne0$ 迫使 $J=0,\ c=-b$。以第一侧为先，两侧分别有 $S=dX+O(k^3P),\ R=-dY+O(k^3P)$，与 $|K|=|RY-SX|\ll k^4P$ 及 $|d|\ge1$ 矛盾。

两种情形统一为
$$
 s=\frac wa x+h,\qquad w(w+b_1)=a^2D,\qquad
 w\in\mathbb Z\setminus\{0\},\quad |w|\ll k^6P.                     \tag{2}
$$
令
$$
 f_w(t)=w t^2+b_2t-(w+b_1),\qquad w'=-b_1-w.
$$
[倒数迹多项式](erdos677-dual-bend.md) $\mathcal P(z)=9n^2(z+2)(K^2-C^2(z-2)D/9)-25C^2J^2(z-2)$ 满足恒等式
$$
 \boxed{t^2\mathcal P(t+t^{-1})= f_w(t)f_{w'}(t).}                 \tag{3}
$$
直接相乘，再用 $b_1b_2=25C^2J^2-9n^2K^2$ 即得。其用处在于整点指定了其中一个因子，且重根时两个因子相同。由[倒数迹非零证明 §3](erdos677-dual-bend.md)知 $\mathcal P(\xi^2+\xi^{-2})\ne0$，因为 $D\ne0$ 保证多项式非零，余下论证只用严格条件。故 $f_w(\eta)\ne0$。

写 $z=x^2/y^2$，$\beta=(hx+\kappa)/y^2$。由 (1)–(2) 知 $r/y=wz/a+\beta$，从而
$$
 \boxed{w f_w(z)=aU_2/y^2-a(2wz+b_2)\beta-a^2\beta^2.}             \tag{4}
$$
设 $\mu=2$ 当 $h=0$，否则 $\mu=1$。由大小界有 $|\beta|\ll k^4P/Y^\mu$。用 $|w|\ge1$ 和 $|f_w(\eta)-f_w(z)|\ll k^8P/Y^2$ 得
$$
 0<|f_w(\eta)|\ll k^{14}P^2/Y^\mu.                                \tag{5}
$$
这比只对 (3) 左侧作上界保留了整点选根的信息。正平方时单个因子已具有二阶精度，重根时两因子的乘积具有二阶精度而单个因子通常只能先保证一阶精度。

## 3. 本原化与高度

设 $g=\gcd(w,b_1,b_2)>0$。因 $w'=-w-b_1$，两个因子 $f_w,f_{w'}$ 的内容都等于 $g$。为使放大参数的指数精确，暂把 §2 大小估计中的 $P$ 换成实际的 $P_0=1/\lambda_3$。这对 $0<P_0\le Y^{1/4}/k^6$ 都成立，包括 $P_0<1$，因为[极小值缩放](erdos677-curve-step.md)式 (3) 保留了 $P_0$ 因子。

写 $M=\max(|w|,|b_1|,|b_2|)\ll k^6P_0$，$m_*,M_*$ 是 $|f_w(\eta)|,|f_{w'}(\eta)|$ 中较小和较大者。注意到
$$
 |w-w'|\cdot|\eta^2-1|\le 2 M_*,\qquad
 |\eta^2-1|\ge\exp(-O(k)).
$$
后者只用 $1<B/A,\ A,B\le4^{k-1}$ 及均值定理。由 $b_1=-w-w'$ 及 $b_2\eta=f_w(\eta)-w\eta^2+w+b_1$，有 $M\ll |w|+\exp(O(k))M_*$。因而
$$
 M m_*\ll |w f_w(\eta)|+\exp(O(k))|f_w(\eta)f_{w'}(\eta)|
 \ll \exp(O(k))\, k^{14}P_0^2/Y^\mu .
$$
最后一步中第一项用 (4) 和 $|w(f_w(\eta)-f_w(z))|\ll k^{14}P_0^2/Y^2$，第二项用 (3) 和[极小值缩放 §1](erdos677-curve-step.md)的 $|\mathcal P(\xi^2+\xi^{-2})|\ll k^{14}P_0^2/Y^2$。这一不等式同时处理根很近和某一根很小的情形。

$\eta$ 的本原极小多项式次数为 $e\ge2$，首项系数至多 $\max(A,B)^2$，共轭根模均为 $\eta$。这是因为该多项式整除 $A^2 t^k-B^2$ 或 $B^2t^k-A^2$，且[倒数迹非零证明](erdos677-dual-bend.md)也给出 $\xi^2$ 无理。与取得 $m_*$ 的那个本原因子取非零整结式，有
$$
 \begin{aligned}
 1&\le \exp(O(k)) (M/g)^{e-1} m_*/g\\
  &\le \exp(O(k)) k^{14} P_0^2 M^{e-2}/(g^e Y^\mu)
  \le \exp(O(k)) (k^6P_0/g)^e/Y^\mu .
 \end{aligned}
$$
所以
$$
 \boxed{\mu\log Y\le e\log(k^6P_0/g)+O(k).}                       \tag{6}
$$
正平方时 $P_0\le P,\ g\ge1$ 已给出表中界。若 $p_1=0$，则 $a\mid b_1$，故 $C\mid3n\kappa$。由于 $\gcd(C,n)\mid24$，有 $72\kappa/C\in\mathbb Z$。这给出 $12 b_2/a=12 b_1/a-72\kappa/C\in\mathbb Z$。又 $a\mid w$，故 $a\mid12g$，(6) 中的 $k^6$ 可降为常数倍的 $k^2$。这证明其余两行的高度估计。

**对第三极小值的直接推论。** 令 $e_0=k/\gcd(k,2)$。因 $g\le M\ll k^6P_0$，(6) 中可把 $e$ 换成 $e_0$，仍只多出 $O(k)$。故
$$
 \lambda_3\ll
 \begin{cases}
 k^6 Y^{-2/e_0}& (p_1\text{ 为正平方}),\\
 k^2 Y^{-\mu/e_0}& (p_1=0).
 \end{cases}
$$
这里可以去掉对 $P$ 及 $\lambda_3$ 的预设限制。若 $P_0>Y^{1/4}/k^6$，则 $\lambda_3<k^6/Y^{1/4}$，由 $Y\ge k^{24}$，对充分大的 $k$ 已蕴含上面两式。重根分支中 $h=s+b_1 x/(2a)$ 不依赖预设大小界。

## 4. 不先固定周期的计数

对每个选好的方向，由 $s=(w/a)x+h$ 和 (1) 消去 $r$。在变量 $x,y$ 上得到
$$
 F=(w x^2+ahx+a\kappa)^2+b_2(w x^2+ahx+a\kappa)y^2
          -a^2D y^4-aU_2 y^2=0.                                  \tag{7}
$$
此式 $x^4$ 系数为 $w^2\ne0$。下文固定读取参数后，在所有周期上合计 (7) 的解。取偏移 $\tau_i=k+1-2i$。如 $h=0$，则 $F$ 在两坐标独立反号下不变，偏移格上 $|F(\tau_i,\tau_j)|\ll k^{16}P^2$。

若 $h\ne0$，则 $p_1=0$。此时 $12b_2/a,\ 72\kappa/C$ 为整数，且 $n\mid5CJ$ 给出 $120J/n\in\mathbb Z$。由
$$
 U_2/a=h^2+(n+5C)(\kappa/C)(J/n)
$$
可知 $F_0=8640 F/a^2$ 是整式，偏移格上 $|F_0|\ll k^8P^2$。取 $F_0(x,y)F_0(-x,y)$，在两坐标独立反号下不变，格值 $\ll k^{16}P^4$。由[曲线合计式 (4)](erdos677-curve-step.md)，取 $H_0=24\log k+4\log P$ 和 $\Lambda=1$，每条所用曲线至多有 $O(k)$ 个不同的真实碰撞。第二侧作主侧时只需把曲线式的两坐标换序，再应用同一合计式。

**重根。** 选定 $d,\kappa$ 即确定 $w,J,D$，且 $|d|\ll k^2P,\ 72\kappa/C\in\mathbb Z$。故 $(d,\kappa)$ 仅有 $O(k^4P^2)$ 种。再选 $h$ 即确定 $U_1,U_2$，$h$ 有 $O(k^3P)$ 种。分别得 $O(k^8P^3)$ 和固定 $h=0$ 时的 $O(k^5P^2)$。

**正平方。** 只需固定 $\kappa,J,w$。把 $\kappa$ 按 $g_1=\gcd(C,\kappa)$ 分组。因 $U_1=0$，有
$$
 C\mid n\kappa(J+3\kappa),\qquad H_1:=\frac{C/g_1}{\gcd(C/g_1,n)}\mid J+3\kappa .
$$
先对所有可能的整数对 $w,w+b_1$ 计数。由 (2)，两项都非零、绝对值 $\ll k^6P$，乘积被 $a^2$ 整除。故有某个 $m\mid a^2$ 满足 $m\mid w,\ a^2/m\mid w+b_1$，取 $m=\gcd(a^2,w)$ 即可。对固定的 $m$，两项有序对总数至多
$$
 O\left(\frac{k^6P}{m}\frac{k^6P}{a^2/m}\right)=O(k^4P^2).
$$
用标准约数界 $\tau(a^2)=k^{o(1)}$，合计 $\ll k^{4+o(1)}P^2$ 对，且每对固定了 $b_1$。

再给定 $g_1$。设 $G=\gcd(5C,3n)\le360$。整数方程 $5CJ+3n\kappa=b_1$ 如有解，所有解以整数参数步长 $(\Delta J,\Delta\kappa)=(3n/G,-5C/G)$ 变化。由 $|\kappa|\ll k^4P$，参数长度 $O(k^2P)$。由于 $H_1\mid C$，有
$$
 \gcd(H_1,3(n-5C)/G)\le\gcd(C,3n)\le72.
$$
因此 $H_1\mid J+3\kappa$ 要求参数落在模数至少 $H_1/72$ 的一个剩余类里。由 $H_1\ge C/(24g_1)$，至多 $O(1+k^2P/H_1)=O(g_1P)$ 种选择。乘上每条曲线的 $O(k)$，即得固定 $g_1$ 时碰撞数 $\ll k^{5+o(1)}P^3g_1$。对 $g_1\mid C$ 求和给出表中首行。

还有一个与高度互补的限制。因 $g_1\mid a,b_1,b_2$，由 $w(w+b_1)=a^2D$ 得 $g_1\mid w$，否则某个素数在 $w,w+b_1$ 的赋值相同且都低于它在 $g_1$ 中的赋值。故 $g_1\mid g$。总结得对于满足 $g_1\le G_*$ 的点，$1\le G_*\le C$，合计至多 $k^{5+o(1)}P^3G_*$ 对。余下的点由 (6) 满足
$$
 \log Y\le \tfrac e2\log(k^6P/G_*)+O(k).
$$
这样可把高处的计数上限再降低。比如在 $P=1$ 下，取任意固定 $0<\theta<2$ 及 $G_*=k^\theta$，就将 $\log Y>(3-\theta/2)k\log k+C_0 k$ 的计数降为 $\ll k^{5+\theta+o(1)}$，其中 $C_0$ 为充分大的绝对常数。

## 5. 适用边界

式 (3) 说明这条路线为何与[共同平方类](erdos677-pell-joint.md)有交集。这里一侧判别式为平方就足以使 $w$ 有理，另一侧无需具有同一平方类。共同平方类方法允许两侧都无有理根，利用的是两个平方值的首项可以共同对齐。两者均未处理 $p,q,pq$ 都是正非平方的情形。此时 $w$ 只能在二次扩域中读取，直接对 $f_w$ 再取范数会还原 (3) 的原有四次式。高度和数量上界本身也没有排除界内单点，原问题仍未证明。
