# Erdős 677　共用晚起点的整数间隔与省略整行

2026-12-29，接[共同起点](erdos677-band.md)、[损耗取值](erdos677-band-level.md)与[命中表](erdos677-band-model.md)。用户提出核对整行因子用尽后的限制，先检验方法能否闭合。用户提供的研究交流稿给出单行分组、两行商与多行插值思路，另有对高次清分母的独立推导。这里由 Codex 重写所用论证，结合库内中心比较给出省略整行及两侧缺口定理。按行加幂和逐格改变重数见[普通重数的能力边界](erdos677-row-powers.md)与[沿实际曲线的判别](erdos677-row-curve.md)。

**主要结果。** 当 $4x\ge k(k-1)^2$，用实际损耗和区间中心作一次整数比较，再任意略去早段一项，要求其余项都整除晚段最小公倍数，恰好判定两段同值。在 $x\ge k^2$ 的范围内，进一步利用中心展开的纸笔版本可略去任意至多 $\lfloor k/4\rfloor$ 项。两者都没有证明通过者为空。

## 1　用尽一行与共用两行

设 $P(z)=\prod_{i=1}^k(z+i)$，$M_z=\operatorname{lcm}(z+1,\ldots,z+k)$，$f_z=P(z)/M_z$。对 $y\ge x+k$ 的真碰撞，$\rho=P(y)/P(x)=f_y/f_x>1$。约分后 $\rho=u/v$ 满足 $uv\mid L_k$。本节取 $k\ge5$，$\lambda=\rho^{1/k}$，$K=k-1$，$A_i=x+i$。由几何平均有
$$
 |y+j-\lambda A_i|\le5K.
$$
每个非零的 $v_p(\rho)$ 绝对值至多 $\lfloor\log_2 k\rfloor<k/2$，故 $\lambda$ 和 $\lambda^2$ 都无理。若 $\lambda$ 次数至多二，所有共轭的绝对值均为 $\lambda$，取范数绝对值会使 $\lambda$ 或 $\lambda^2$ 有理，矛盾。

固定行号 $i$，余因子 $b\ge1$ 和两列 $j,j+h$，$1\le j<j+h\le k$。用相邻分数夹住 $b\lambda/h$，取 $a/U<b\lambda/h<c/V$，$cU-aV=1$。从相邻整数开始用中项细分，分母乘积趋于无穷。任一端若最终固定，区间长度 $1/(UV)$ 将迫使夹住的无理数等于该端，故两个分母都趋于无穷。令
$$
 x=bUV-i,\qquad y=haV-j .
$$
则 $\gcd(U,V)=1$，$V\mid y+j$，$U\mid y+j+h$，两项夹住 $\lambda A_i$。任意高处可实现这种粗位置条件，包括 $b=1$。它未预设真实损耗比符合 $\rho$。

若两行 $i\ne i'$ 各有两列，记
$$
 Q_i=(y+j)(y+\ell)/(x+i),\qquad s_i=j+\ell.
$$
两列可以重复。取共同的 $B>0$ 使 $B Q_i,B Q_{i'}$ 都是整数，例如两行余因子的最小公倍数。写 $e_{ij}=y+j-\lambda(x+i)$。展开
$$
 Q_i=\lambda^2x+2\lambda(y-\lambda x)+\lambda s_i-i\lambda^2+
 e_{ij}e_{i\ell}/(x+i).
$$
共用 $y$ 使前两项同时消去，于是
$$
 \left\|B[(i'-i)\lambda^2+(s_i-s_{i'})\lambda]\right\|
 \le 25BK^2\left((x+i)^{-1}+(x+i')^{-1}\right).
$$
左侧是到最近整数的距离。由次数至少三知它严格为正。固定行列、$B,k,\rho$ 后可用代数数有理夹逼得到有效上限。若 $B$ 随 $x$ 无界变化，这个推论不自动成立。[RowPairGap.two](../LeanSmallProblems/Erdos677/RowPairGap.lean) 核验给定误差和整除时存在整数满足上界。分数构造、代数次数和由其取有效界为纸笔。

## 2　各行怎样合并才不重复计算

取非空行集 $I$，将所有其他变量先代入，把辅助式看成 $F(X)$，满足 $\deg F<|I|$。令 $A_i=x+i=b_iD_i$，$D_i\mid F(-i)$，$P_I(X)=\prod_{i\in I}(X+i)$。若
$$
 N=\operatorname{lcm}_{i\in I}\{b_i|P_I'(-i)|\},
$$
则拉格朗日公式给出
$$
 N F(x)/P_I(x)=
 \sum_{i\in I}\frac{N}{b_iP_I'(-i)}\,\frac{F(-i)}{D_i}\in\mathbb Z .
$$
每项两个因子各自为整数，符号由导数承担。[RowFormula.formula](../LeanSmallProblems/Erdos677/RowFormula.lean) 对任意互异整数节点核验此结论，包括有理系数且节点值满足条件的情形。

**精确乘数。** 对整系数 $F$，设 $Q=\operatorname{lcm}_i D_i$。由 $D_i\mid x+i$，有 $D_i\mid F(x)-F(-i)$，故 $Q\mid F(x)$。只要用
$$
 C(x)=P_I(x)/Q
$$
就足以清分母，没有次数要求。令 $F=Q$ 为常数即知，若只给上述逐行整除，这个乘数最小，而且整除任一通用乘数。再把同一个常数代入插值即得 $C(x)\mid N$。见 [RowLeast.sharp、compare](../LeanSmallProblems/Erdos677/RowLeast.lean)。若还强制 $F$ 来自一张指定的格点零表，常数可能不再可用，未声称这个更小类也达到下限。

允许各行提高幂次 $a_i$ 后，逐行只给 $D_i^{a_i}\mid F(x)$ 时最小乘数同理变为
$$
 C_{\boldsymbol a}(x)=
 \frac{\prod A_i^{a_i}}{\operatorname{lcm}_iD_i^{a_i}}
 \ \bigg|\ \operatorname{lcm}_{i\in I}
 \left(b_i^{a_i}\prod_{j\ne i}|i-j|^{a_j}\right).
$$
逐素数选 $v_p(A_i)$ 最大的行，其余 $v_p(A_j)\le v_p(j-i)$，分母至少能消去 $D_i^{a_i}$。并列最大不影响证明。此段为纸笔。

## 3　一次整数比较允许省掉任意一行

以下 $k\ge1,\ 0\le x\le y$。令
$$
 C_z=2z+k+1,\qquad a=C_y^k f_x,\qquad b=C_x^k f_y .
$$
实际损耗可依[周期定理](../LeanSmallProblems/Erdos677/Period.lean)从低层求得。不可任取一个候选比替代它。取正整数 $T$，要求
$$
 (T+1)k(k-1)^2<C_x^2.                                               \tag{1}
$$
定义检验 $W_T$ 为两个整数比较
$$
 a\le b,\qquad Tb<(T+1)a.                                           \tag{2}
$$

**定理（Lean）。** 在 (1) 下，
$$
 M_x=M_y\quad\Longleftrightarrow\quad W_T\ \text{且}\ M_x\mid T M_y . \tag{3}
$$
其中 $M_x\mid T M_y$ 可用任何一组能保证它的覆盖条件代替，只要这些条件在真同值时也成立。

**证明。** 用 [RatioGap.center_power](../LeanSmallProblems/Erdos677/RatioGap.lean) 及 [CenterProbe.square_products](../LeanSmallProblems/Erdos677/CenterProbe.lean) 得
$$
 a M_x\le b M_y,\qquad
 [C_z^2-(k-1)^2]^k\le 4^kP(z)^2\le C_z^{2k}.
$$
由 $(u+d)^k-u^k\le kd(u+d)^{k-1}$，取 $u=4(x+1)(x+k)$，$d=(k-1)^2$，由 (1) 得 $TC_x^{2k}<(T+1)u^k$。利用两端平方界并取正根即得 $T b M_y<(T+1)a M_x$。所以同值必过 (2)。反过来，通过 (2) 时
$$
 \frac T{T+1}<\frac{M_y}{M_x}<\frac{T+1}{T}.
$$
若 $T M_y/M_x$ 为整数，则只能为 $T$。参见 [RowAccuracy](../LeanSmallProblems/Erdos677/RowAccuracy.lean)、[RowRound](../LeanSmallProblems/Erdos677/RowRound.lean)、[RowRestore.clock](../LeanSmallProblems/Erdos677/RowRestore.lean)。

**省略规则。** 若略去任意早段项集 $J$，每个略去的数都整除 $T$，只查其他项是否都整除 $M_y$ 即可。更一般地，若每项 $x+i=b_iD_i$，$b_i\mid T$，可只查 $D_i\mid M_y$。$b_i$ 之间有重叠时可用最小公倍数。特别地
$$
 4x\ge k(k-1)^2\quad\Longrightarrow\quad
 (x+k+1)k(k-1)^2\le4x(x+k+1)<C_x^2.
$$
所以可以**事前略去任意一项** $x+i$，取 $T=x+i$，见 [RowRestore.any_one](../LeanSmallProblems/Erdos677/RowRestore.lean)。本处省掉的是该项的晚段覆盖检验，计算低层损耗时仍保留原段长。

**双侧推论。** 若通过 $W_T$ 但不同值，记 $G=\gcd(M_x,M_y)$。两数差的绝对值至少为 $G$。上式给出
$$
 T G<\min(M_x,M_y).
$$
因此任一正整数 $u\le T$ 都不能使 $M_x\mid uM_y$ 或 $M_y\mid uM_x$，见 [RowDefect.both、escape](../LeanSmallProblems/Erdos677/RowDefect.lean)。在上述高度取统一 $T=x+k$，若仍不同值，漏掉的全部早段素数幂不可能都由同一个早段项提供。对晚段得出相同的整项结论则要 $T\ge y+k$ 或另行控制漏掉的因子。

## 4　用展开精度换取任意多行（纸笔）

写 $c_z=C_z/2$，将偏离中心的对称项配对，有
$$
 P(z)=c_z^k F(c_z^{-2}),\qquad F(t)=\prod_{j=1}^{\lfloor k/2\rfloor}(1-d_jt),
 \qquad d_j=((k+1)/2-j)^2,\qquad A=\sum_j d_j=k(k^2-1)/24.
$$
取 $1\le r\le\lfloor k/2\rfloor$，保留 $F_{<r}=\sum_{h<r}(-1)^h e_h(d)t^h$。把展开中至少取了 $r$ 个负项的子集按头 $r$ 个下标组成的集合 $J$ 分组，余下选择都在 $\max J$ 之后，故
$$
 \frac{F_{<r}(t)}{F(t)}=1+(-1)^{r-1}
 \sum_{|J|=r}\frac{t^r\prod_{j\in J}d_j}{\prod_{i\le\max J}(1-d_it)}.
$$
和式记为 $W(t)$。每项非负且随 $t$ 增大。若 $w=A/c_x^2<1$，则对 $z\ge x$，
$$
 0\le W(c_z^{-2})\le \epsilon_r:=\frac{w^r}{r!(1-w)}.
$$
这是因为 $\prod(1-d_it)\ge1-\sum d_it$，且 $r!e_r(d)\le A^r$。

令 $S_z=c_z^k F_{<r}(c_z^{-2})/f_z$。若 $(T+1)\epsilon_r<1$，则 $S_z/M_z$ 为正，随 $z$ 单调，两端较大值与较小值之比严格小于 $(T+1)/T$。故同值时须通过
$$
 \begin{cases}
 S_y\le S_x<(1+1/T)S_y,&r\ \text{奇},\\
 S_x\le S_y<(1+1/T)S_x,&r\ \text{偶}.
 \end{cases}
$$
反过来检验通过时，$M_y/M_x$ 仍严格落在 (3) 证明的同一开区间，因为两个同向比值相除，二者各在 $[1,1+1/T)$ 内。于是有 $M_x\mid TM_y$ 就得到等号。

例如 $x\ge k^2$，任意 $1\le m\le\lfloor k/4\rfloor$，略去任意 $m$ 行，取 $T$ 为这些数的最小公倍数，$T\le(x+k)^m$。用 $r=2m$，有 $w\le1/(24k)$ 且 $(x+k)w^2\le 1/288$，因而 $(T+1)\epsilon_{2m}\le 2(1/288)^m/((2m)!(1-w))<1$。只有 $2m$ 个中心展开系数参与检验。这里给出逻辑上的等价性，不作运行时间优势的断言。

## 5　满格和中心比较能否强迫覆盖

**仍不能。** 固定 $k\ge5$，取[上轮的所有实际可取比例](erdos677-band-level.md)中任意非空有限组，早段固定同一套可行小素数相位。沿用[联合均匀分布](erdos677-band-model.md)的构造。对每一行和每一个联合列号元组分配一枚不同大素数，规定早段该行及各比例自己的指定晚段列均恰好出现一层。再为每行预留一枚独有的大素数，要求它不出现在任何晚段。上述要求与各真实损耗的低层相位可用中国剩余定理同时给定。对所有比例同时取
$$
 y_\rho+c_0=\lambda_\rho(x+c_0)-\tau_\rho,\qquad
 \lambda_\rho/(4k)<\tau_\rho<\lambda_\rho/(2k).
$$
早起点有正密度的一族。对大 $x$，$a/b=(1-\tau_\rho/(\lambda_\rho c_x))^k$，所以 $0<1-a/b<1/(x+k+1)$，通过 $T=x+k$ 的 (2)。而 $M_{y_\rho}/M_x=a/b+O_k(x^{-2})<1$，且每行独有素数都缺席。

在这些真实非碰撞中，各行的联合列号元组已取满笛卡尔积。任何行子集的插值式，只要各晚段坐标次数都小于 $k$、早段坐标次数小于所取行数，在全部这些点消失就必恒零。逐变量插值即可。故满格、全部这类满秩检验、真实损耗和 (2) 可以同时通过。**缺的恰是整行因子的完整覆盖。** 此例不满足逐行用尽的假设，也没有保证通过第 4 节任意更精细的近似。

**闭合判断。** 省略整行的定理是精确归约。要据此解题，仍须证明每个满足中心检验的合法晚段必有未覆盖行，或在余下的低处另给统一排除。单靠位置表的秩无法给出这一步。
