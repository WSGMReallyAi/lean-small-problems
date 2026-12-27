# Erdős 677 的秩二分支、联立 Pell 方程和偏移整除

**纸笔结论。** 取[二阶选行](erdos677-bent-rows.md)的格和候选，$k\ge5,\ T\ge k^{24},\ T\le Y\le2T$。假定第三逐次极小值 $\lambda_3>1$。带内有严格候选时必有两条独立短行。下面从它们的叉积再得一个有界整数，把同一个点分拆成两条整系数二次方程和一个行列式条件。对真实碰撞，偏移格上相应的整除给出以下统一高度限制，允许系数、方向、尺度和带随 $k$ 改变。

| 分支（记号见 §1） | $\log Y$ 的上界 |
|---|---|
| $K=0,\ V_0=0$ | $O(k)$ |
| $K=0,\ V_0\ne0$ | $2k\log k+O(k)$ |
| $K\ne0,\ D=0$ | $(1/2+o(1))k\log k$ |
| $K D\ne0$ | $(6+o(1))k\log k$ |

因此对任意固定 $\epsilon>0$，充分大 $k$ 的真实碰撞在 $T\ge k^{(6+\epsilon)k}$ 时必须有三条独立短行。作为比较，[三行门槛](erdos677-dual-bend.md)式 (7) 保留原常数，已能对严格五系数候选给出 $\log Y\le 6k\log k+O(k)$。这里最后一行给出独立的格内整除证明，前三行另有改进。进一步用[有限域点数与加法和](erdos677-weil.md) §5，可将表末行和真实碰撞的统一门槛中的 $6$ 换成 $17/3$。结论没有排除所有秩二点。

## 1. 新的有界整数

设 $X=pg>Y=qg,\ (p,q)=1$，$1<X/Y<\xi=(B/A)^{1/k}$，$A<B$ 互素，$AB\mid L_{k-1}$，$L_j=\operatorname{lcm}(1,\ldots,j)$。假设[严格五系数条件](erdos677-bent-rows.md) $\mathcal C_*$。以下 $n=8(k^2-4),\ C=k^2-1$ 是辅助系数。以 $(u,v,Q)$ 表示该文 §4 选定符号的行叉积，写
$$
 \begin{gathered}
 D=uQ-v^2,\quad K=uY^2-2vXY+QX^2,\quad J=C(u-Q)-3(uY^2-QX^2),\\
 S=vY-QX,\qquad R=uY-vX,\qquad RY-SX=K.
 \end{gathered}
$$
其中 $K,J$ 即该文的 $B_1,J_1$。若 $K=0$，令 $l=v-QX/Y$，$V_0=5JXY+nl(X^2+Y^2)$，这是该文末尾的第二个整数。由直接展开，
$$
 S^2+DY^2=QK,\qquad R^2+DX^2=uK,\qquad RS+DXY=vK.              \tag{1}
$$

对所有分支都定义
$$
 \boxed{L=5J(RY+SX)+n[R^2+S^2-D(X^2+Y^2)].}                   \tag{2}
$$
则
$$
 |D|\le4000k^4,\quad |K|\le160k^4,\quad |J|\le800k^4,\quad
 \boxed{|L|<8\cdot10^7 k^8.}                                  \tag{3}
$$
前三项见[对偶估计 §2](erdos677-dual-bend.md)。最后一项中两个加数原本都可随高度增长，证明需同时用方向和二阶误差。

置 $w=\xi-\xi^{-1},\ M=Cw/6,\ \delta=\xi-X/Y,\ \tau=Q/Y^2,\ s=\tau M,\ \beta=(\xi^2+1)/(\xi^2-1)$。对偶估计给
$$
 u=Q\xi^2+P_1\theta+\eta,\quad v=Q\xi+P_2\theta,\quad
 \tau\le32,\quad h=\theta Y^2,\quad |h|\le k^2/10,\quad
 |\eta|\le8000 k^6/Y^4,
$$
其中 $P_1=2n\xi(\xi^2+1),\ P_2=(n+5C)\xi^2+n-5C<107k^2$。令
$$
 H=(P_1-2\xi P_2)h,\quad D_*=\tau H,\quad
 J_*=\frac{3n}{5C}\beta(H-\tau M^2).
$$
由所引文式 (4) 及[二阶选行 §4](erdos677-bent-rows.md)的较紧余项，
$$
 |D-D_*|\le257000 k^6/Y^2,\qquad |J-J_*|\le30000 k^6/Y^2.
$$
具体地前一差为 $Q\eta-P_2^2\theta^2$，后一差的估计只用 $X^2$ 的余项至多 $4k^6/Y^4$，不依赖 $K=0$。又由 $0<\delta<k^2/Y^2,\ |Y^2\delta-M|\le0.4k^4/Y^2$ 得
$$
 |S-sY|\le24k^4/Y,\qquad |R-sX|\le256k^4/Y .
$$
第一式用 $S/Y=P_2\theta+\tau Y^2\delta$，第二式用 $RY-SX=K$。

写 $P=RY+SX,\ W=R^2+S^2-D(X^2+Y^2)$。用 $s\le32k^2,\ 1<\xi<4$ 可得
$$
 |P-2s\xi Y^2|\le416k^4,\qquad
 |W-(s^2-D_*)(1+\xi^2)Y^2|\le4.6\cdot10^6 k^6 .
$$
第二式可依次替换 $S,R,D,X^2$，四项合计的系数至多
$2\cdot32\cdot24+2\cdot32\cdot4\cdot256+1+17\cdot257000+8(1024+4000)$。
因 $\beta w\xi=1+\xi^2$，有
$$
 5J_*\cdot2s\xi+n(s^2-D_*)(1+\xi^2)=0.
$$
故 $|L|/k^8$ 至多为
$5\cdot800\cdot416+5\cdot30000\cdot256+8\cdot4.6\cdot10^6<8\cdot10^7$。这就证明了 (3)。

## 2. 两条 Pell 型方程和八次整式

由 (1) 和 $J$ 的定义，
$$
 C[R^2-S^2+D(X^2-Y^2)]-3K(RY+SX)=KJ .
$$
与 (2) 相加减，令
$$
 a=Cn,\quad b=5CJ+3nK,\quad c=5CJ-3nK,\qquad
 U=(CL-nKJ-bK)/2,\quad V=(CL+nKJ+cK)/2.
$$
则
$$
 \boxed{
 \begin{aligned}
 a(S^2-DX^2)+bSX&=U,\\
 a(R^2-DY^2)+cRY&=V,\\
 RY-SX&=K .
 \end{aligned}}                                                   \tag{4}
$$
所以 $U,V$ 都是整数，且
$$
 6k^4<a<8k^4,\quad |b|,|c|\le8000k^6,\quad |U|,|V|\le5\cdot10^7 k^{10}.
$$
记 $\Delta_b=b^2+4a^2D,\ \Delta_c=c^2+4a^2D$。第一式等价于
$$
 (2aS+bX)^2-\Delta_b X^2=4aU ,
$$
另一个式子同理。特别地，若 $Y>1.6\cdot10^9 k^{14}$，则任一负判别式立即矛盾，任一正平方判别式都迫使对应的右端为零。后一结论是因为两个整数因子的差至少为 $2Y$，而它们的积绝对值至多 $1.6\cdot10^9 k^{14}$。

**与偏移配合。** 以下使用实变量 $x,y$，写 $P=x^2,\ Q'=y^2$，定义
$$
 \begin{aligned}
 H_1&=2aK+c Q'-bP,\\
 I_1&=aK^2+cKQ'+aD(P^2-Q'^2)+UP-VQ',\\
 Z_1&=b[K^2+D(P^2-Q'^2)]+2UK-K(3L+5J^2)Q',\\
 \mathcal R(x,y)&=I_1^2-PH_1Z_1-DP^2H_1^2 .
 \end{aligned}                                                     \tag{5}
$$
有 $bI_1+UH_1=a Z_1$，这是利用 $bcK-bV+cU=-aK(3L+5J^2)$ 先消掉公共因子 $a$ 的关键。对实际中心令 $Z=SX$。式 (4) 分别乘 $X^2,Y^2$ 得
$$
 aZ^2+bX^2Z-aDX^4-UX^2=0,\qquad
 a(Z+K)^2+cY^2(Z+K)-aDY^4-VY^2=0 .
$$
相减为 $H_1 Z+I_1=0$。将第一式乘 $H_1^2$ 后代入即可得 $\mathcal R(X,Y)=0$，不必假设 $H_1\ne0$。

当 $D\ne0$ 时，$\mathcal R$ 的 $x^8,y^8$ 系数均为 $a^2D^2\ne0$，故每行、每列各至多八个零点。对所有 $|x|,|y|\le k$，(3)–(5) 给出
$$
 |H_1|\le2\cdot10^4 k^8,\quad |I_1|\le1.1\cdot10^8 k^{12},\quad
 |Z_1|\le 6\cdot10^{10} k^{14},\qquad
 |\mathcal R(x,y)|\le 2\cdot10^{16} k^{24}.                      \tag{6}
$$

## 3. 真实碰撞的偏移约束

设 $X=2m+k+1,\ Y=2n'+k+1$ 来自两段区间，$m\ge n'+k,\ n'\ge0$，且其最小公倍数相等。置 $\tau_i=k+1-2i$。对任意整多项式 $F$ 满足 $F(X,Y)=0$，每格都满足
$$
 2\gcd(m+i,n'+j)\mid F(\tau_i,\tau_j).
$$
可以把 (5) 和其他任意多条整式同时使用，在同一格取其值的最大公因数。若任取 $m+i$ 的一个最高素数幂 $\ell^e$，必有同一个 $j$ 使 $2\ell^e$ 整除这组值。特别地，若 $D\ne0$，则除了每行每列各至多八格外，格内完整公因数都被 (6) 所限。结合 (4)，在未消元前还可要求同一对 $R,S$ 满足全部格子的两条二次同余。

为说明如何把格内上界转成高度限制，记 $I$ 为不含零格的所有行，$s=\# I$。对每个 $i\in I$ 的整项使用上面的素数幂论证，再用损耗整除 $(k-1)!$，即得
$$
 (m+1)^s\le(k-1)!\operatorname{lcm}_{i\in I,\,j\in[k]} |F(\tau_i,\tau_j)|.   \tag{7}
$$
这个步骤也见[最高幂检验](erdos677-peak-row.md)。设 $\max|F(\tau_i,\tau_j)|\le c_* k^d$，$c_*,d$ 为绝对常数。若零格有 $O(k^{2/3})$ 个，则 $s=k-O(k^{2/3})$。若两坐标分别变号不改绝对值，至多有 $\lceil k/2\rceil^2$ 个不同的值。于是
$$
 \log Y\le (d/4+o(1))k\log k.
$$
若仅保留一个坐标的变号或两个坐标同时变号，则系数改为 $d/2$。这些结论用 $Y\le 2m$ 和 $k\to\infty$。

这里的格点数上界适用于任何总次数至多八、无实直线分量的非零多项式，且常数不依赖系数。为完整起见，先去重因子。对每个不可约分量 $f$，切去奇点、水平或垂直切点、曲率为零的点及与方框边界的交点。切点和奇点由 $f$ 与偏导的交点给出，曲率为零由
$$
 f_{xx}f_y^2-2f_{xy}f_x f_y+f_{yy}f_x^2=0
$$
给出。若这个多项式在分量上恒为零，则任何实光滑弧都是直线段，迫使有直线因子，因此此时只需计奇点。不依赖某个坐标的分量若有实根也会给出直线。其余交点个数由 Bézout 定理为 $O(1)$。按这些点的横坐标切成竖带，每带内至多八条光滑图像，每条单调且严格凸或凹。沿弧依横坐标排列整数点，相邻差向量因斜率严格单调而互不相同。两坐标的绝对增量之和总计至多 $4k$，故至少一坐标大于 $k^{1/3}$ 的差向量有 $O(k^{2/3})$ 个，剩下的相异整数向量也只有 $O(k^{2/3})$ 个。这证明了所需的一致上界。

## 4. 直线上的整除与 $DK\ne0$ 分支

可以允许零格中有整条直线。对每条包含至少两个格点的直线，取整数方程 $l(x,y)=ux+vy+w=0$。取两点的坐标差除以 $2$ 作方向向量，得 $|u|,|v|\le k-1,\ |w|\le2k^2$。若 $l(X,Y)\ne0$，则线上各格的 $\gcd(m+i,n'+j)$ 的最小公倍数整除 $|l(X,Y)|=O(km)$。这是因为在该格模两数的公因数时 $X,Y$ 化成 $\tau_i,\tau_j$。

若 $l(X,Y)=0$，任取线上的一格，则 $u(m+i)+v(n'+j)=0$，两系数均非零，因为实际点不在格子的水平或垂直坐标范围内。故 $(m+i)/(n'+j)>1$ 的既约分子至多 $k-1$。由[比例与割 §1](erdos677-cuts.md)，
$$
 (m+1)^{\lfloor k/2\rfloor}\le (k-1)!\,4^{2k(k-1)} ,
$$
已给出 $\log Y=O(k)$。

因此对任意固定次数上界、在实际中心处为零的非零整式，可以先除去全部实直线分量的零点，再按 §3 只删掉含有其余零点的行及各直线上孤立的格点所在行。所余行数 $s=k-O(k^{2/3})$。在没有含至少两个格点的直线分量穿过实际点的情形，对 (7) 右侧只取非零格值的最小公倍数，再乘各条至少含两个格点的直线对应的 $|l(X,Y)|$。这是因为任一所需的最高素数幂，要么出现在非零格的值上，要么整除某个这样的线性式。直线的总数 $j$ 至多为多项式次数，故新因子至多为 $(O(km))^j$。把 $m^j$ 移到左边后 $s-j=k-O(k^{2/3})$，前节的首项系数不变。

对 $D K\ne0$，取 (5) 的 $\mathcal R$ 即可。因其两坐标分别变号不变，取 $d=24$ 得到系数 $6$。此外，若 $\Delta_b U,\Delta_c V$ 至少一个非零，则 (5) 本身就没有实直线分量。事实上由最高次项知直线不能竖直或水平。在 $y=\lambda x+\mu,\ \lambda\ne0$ 上，$H_1$ 不会恒零，否则其一次项及常数项给出 $2aK=0$。若 $\mathcal R$ 恒零，把 $Z=-I_1/H_1$ 代回 §2 的两个二次式，将在有理函数域中得到
$$
 (2aZ/x+bx)^2=\Delta_b x^2+4aU,\qquad
 (2a(Z+K)/y+cy)^2=\Delta_c y^2+4aV .
$$
右边至少一式有两个相异的复单根，不可能为有理函数的平方。

## 5. $D=0$ 时的配对约分

设 $K\ne0,\ D=0$。由 (1)，$S^2=QK$，故 $K>0$，且由 §1 的 $S$ 估计知 $S\ge1$。于是
$$
 S/2<Q M/Y=S^2 M/(K Y),\qquad R>S>Y/(2k^2).
$$
这里 $R>S$ 用 $RY=K+SX$。由 $Y\ge k^{24}$ 可知 $R,S$ 均大于 $5\cdot10^7 k^{10}$。此时 (4) 退化为 $S(aS+bX)=U$ 与 $R(aR+cY)=V$，必有 $U=V=0$。所以
$$
 S/X=-b/a,\qquad R/Y=-c/a,\qquad R/Y-S/X=6K/C .
$$
用 $RY-SX=K$ 消去 $R,S$，得到
$$
 \frac{6X^2-C}{6Y^2-C}=\frac cb=\frac{R_0}{S_0},\qquad
 (R_0,S_0)=1,\quad 1\le S_0<R_0\le8000k^6.                       \tag{8}
$$
这仍允许 Pell 方程有解。下面使用完整配对乘积来控制公共因子。

记 $G=\gcd(6X^2-C,6Y^2-C)$，$\epsilon=k\bmod 2$。取全部正偏移 $\tau_i$，其中满足 $6\tau_i^2=C$ 的个数记为 $e\in\{0,1\}$。置
$$
 A'=A R_0^e,\qquad B'=B S_0^e,\qquad
 \mathfrak L=\operatorname{lcm}_{\tau_i>0,\ 6\tau_i^2\ne C}|C-6\tau_i^2|,
 \qquad G'=\frac G{\gcd(G,\mathfrak L)} .
$$
若有真实碰撞，其乘积等式在配对后给出
$$
 A' X^\epsilon\prod_{\tau_i>0,\ 6\tau_i^2\ne C}(6X^2-6\tau_i^2)
 =
 B' Y^\epsilon\prod_{\tau_i>0,\ 6\tau_i^2\ne C}(6Y^2-6\tau_i^2).
$$
这里先将例外因子 $G R_0,G S_0$ 中的 $G$ 约掉。对每个剩余因子，令 $d_i=\gcd(G,|C-6\tau_i^2|)$，两边各除去 $d_i$。得到的对应因子模 $G/d_i$ 同余且均为单位，故模 $G'$ 仍然如此。因此
$$
 G'\mid A'X^\epsilon-B'Y^\epsilon.
$$
若 $\epsilon=1$，平方后乘 $6$，再用 $6X^2\equiv6Y^2\equiv C\pmod{G'}$。综上有
$$
 \boxed{\epsilon=0\ \Longrightarrow\ G'\mid B'-A',\qquad
        \epsilon=1\ \Longrightarrow\ G'\mid C(B'^2-A'^2).}        \tag{9}
$$
两处右端均为正。事实上记 $r=X/Y>1$，由 (8) 有 $R_0/S_0=1+(r^2-1)/(1-C/(6Y^2))<r^4<\xi^k=B/A$。

现在 $5Y^2<6Y^2-C=S_0G$，所以
$$
 5Y^2<S_0\,\mathfrak L\, C B'^2
 \le (8000 k^6)^3(5k^2)^{\lfloor k/2\rfloor} k^2\,16^k .
$$
这给出表中的系数 $1/2$。式 (9) 的整除比这个统一高度估计保留了更多信息。

## 6. $K=0$ 的两支

[二阶选行 §4](erdos677-bent-rows.md)给出 $1\le l\le33k^2,\ |V_0|\le8\cdot10^7 k^8$ 和 $w>1/(11k^2)$。对整多项式
$$
 F(Z)=n l(Z^2+1)+5JZ
$$
有 $Y^2 F(X/Y)=V_0$。由 $|\xi-X/Y|\le k^2/Y^2$ 知 $|F(\xi)|=O(k^8/Y^2)$。所有共轭根 $\alpha$ 均满足 $|\alpha|=\xi<4$，故 $|F(\alpha)|=O(k^4)$。由 $\deg_{\mathbb Q}\xi\ge3$ 知 $F(\xi)\ne0$，取其与 $\xi$ 的本原整系数极小多项式的结式，得
$$
 1\le A^2 O(k^4)^{k-1} O(k^8/Y^2),\qquad
 \log Y\le 2k\log k+O(k).
$$
这对全部 $K=0$ 的严格候选都成立。若 $V_0=0$，同一节还给出 $q<17 k^2$。由[中心尺度整除](erdos677-farey.md) §3，对真实碰撞有
$$
 g^2\le L_*^2(B-A)q^\epsilon,\qquad L_*=\operatorname{lcm}_{\tau_i>0}\tau_i,\quad\epsilon=k\bmod 2.
$$
因 $L_*,B\le4^k$，遂有 $Y^2=q^2g^2\le 4^{3k}(17k^2)^3$。

本页使用格的两个独立短行、第三极小值大于一及其对偶估计。§1–2 的整数限制本身不依赖真实周期系数。§3–5 的格内整除与高度界另用了真实区间的最高素数幂或乘积等式。尚未把秩二分支在所有 $T\ge k^{24}$ 上排尽，也没有解决秩三的单点排除。[DualPell](../LeanSmallProblems/Erdos677/DualPell.lean) 已核验 §2 的分拆、整性、Pell 等价、公共因子与八次消元。解析大小界、退化分支和高度推论仍为纸笔证明。
