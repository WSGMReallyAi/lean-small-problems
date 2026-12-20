# Erdős 677 从删格行积到整表求解

[统一入口](../LeanSmallProblems/Erdos677/All.lean) 导入原题及全部专题。以下 $k>0,\ m\ge n+k$，
$M_a=\operatorname{lcm}(a+1,\ldots,a+k)$，$P_a=\prod_{i=1}^k(a+i)$，
$L=L_k=\operatorname{lcm}(1,\ldots,k)$，$F=(k-1)!$。格子为
$U_{ij}=g_{ij}/\gcd(g_{ij},L)$，其中 $g_{ij}=\gcd(m+i,n+j)$。
记 $W=\prod_{ij}U_{ij}=\gcd(M_m,M_n)/L$。本文不假设主猜想。

## 一、反例总量下界（Lean）

[Height](../LeanSmallProblems/Erdos677/Height.lean) 与
[SmallMass](../LeanSmallProblems/Erdos677/SmallMass.lean) 给出
$$
 M_m=M_n \Longrightarrow k\ge3,\quad n\ge3,\quad m>n+k,\quad W\ge18k.
$$

长度 1、2 及相邻边界已有证明。令 $C_s=\binom{2k+s}k$。由 $P_m\mid F M_m$ 得
$M_m\ge k\binom{m+k}k$。另一方面 $M_n\mid L_{k+v}$ 对任何 $v\ge n$ 成立。
将原平方和归纳加强为 $3L_a\le\binom{2a}a$（$a\ge2$），并用相邻中心二项式比值小于 4，可得
$$
 3k C_s\le\binom{2(k+v)}{k+v}\le4^v C_0\qquad (k+s\le m,\ n\le v).
$$

若 $n\le1$，取 $s=0,v=1$ 即矛盾。若 $n=2$，则 $m\ge k+3$，取 $s=v=2$。
各步比值 $(2k+s+1)/(k+s+1)$ 在 $k\ge3$ 上递增。前两步至少为 $7/4,8/5$，
故 $3k C_2>16C_0$。于是 $m\ge k+4$，再走两步的比值至少为 $3/2,10/7$，
得到 $C_4\ge6C_0\ge18L$。最后用 $LW=M_m\ge kC_4$。没有按长度逐个搜索。

## 二、统一求解与有限性的区别

**给定整表（Lean）。** 对合法的两两互素正整数表 $U$，行列积记为 $R_i,S_j$，
$\ell_i(a)=\gcd(a+i,L)$。要找起点满足
$$
 m+i=\ell_i(m)R_i,\qquad n+j=\ell_j(n)S_j
$$
和任意附加条件 $P(m,n)$，只需检查 $18k\le W$、CRT 代表元 $n_0+k\le m_0$、
该代表元的全部等式和 $P$。[AllHeights](../LeanSmallProblems/Erdos677/AllHeights.lean)
的 Plan.check_all 与 [Reconstruct](../LeanSmallProblems/Erdos677/Reconstruct.lean)
的 recover_iff 证明双向等价。通过时这对起点唯一，因反例满足全表大小条件，
由 [Decode](../LeanSmallProblems/Erdos677/Decode.lean) 的 Plan.unique 可知它必为标准代表元。
任意有限高度内，周期编号只要有一个非零就已排除。没有大小或等式要求的纯局部实现仍可无限复现。

**只给一行删一格的乘积上界（Lean）。** 不必指定是哪一行、哪一格，也不必给列数据。定义
$$
 B_*=\min_{i,j}\prod_{b\ne j} U_{ib}.
$$
若 $B_*\le B$，任何反例都满足 $m<2L^5B^2$。确实，取达到上界要求的一对 $i,j$，
令 $u=\ell_i(m)\prod_{b\ne j}U_{ib}$，则 $m+i=uU_{ij}\mid u(n+j)$。
由 [Gcd](../LeanSmallProblems/Erdos677/Gcd.lean) 的 no_small_multiplier 得
$m+i<2L^3 u^2\le2L^5B^2$。这打破了单格候选集还要读取其所在列的循环依赖。

[Anchor](../LeanSmallProblems/Erdos677/Anchor.lean) 给出可计算的 solve。高度上界为开区间端点 $H$，
对 $m<H$ 只从 $M_m$ 的正因子 $d$ 取 $n=d-1$，检查间隔、两个 lcmI 值和任意可判定谓词。
solve_iff 证明恰好保留全部解。anchored_iff 取 $H=2L^5B^2$ 并自动检查 $B_*\le B$。
将每对解映射到整个格表，得到精确联合像。此界可能很大，未作运行时间承诺。

反向也有 $B_*\le R_i\le m+k$。因此对一族反例，给出 $B_*$ 的有效统一上界与给出起点的有效上界相互可归约。
无条件求解仍缺这个界。给任意不可判定谓词时，逻辑等价本身不产生算法。

**只给固定长度（经典定理及纸笔推论）。** [原题讨论页](https://www.erdosproblems.com/forum/thread/677)
已指出 Thue–Siegel 理论给出固定 $k$ 的有限性。故整张矩阵及其所有确定性观测的联合像也有限。
以下给出对适用条件的核查，避免用每个格子在固定其余格后有限来推断联合有限。

由周期约化 $A P_m=B P_n$，$1\le A<B$，$\gcd(A,B)=1$ 且 $AB\mid L$，只有有限组系数。
令 $P(X)=\prod_{i=1}^k(X+i)$。$AP(X)-BP(Y)$ 的最高齐次部分有 $k$ 条不同的线性因子。
可直接用[网格不可约性论证](erdos677-factors.md)及 Siegel 定理。另有一条只需排除低次分量的核查。
取次数 $d<k$ 的几何不可约分量 $G$，纯幂 $X^d,Y^d$ 的系数 $a,b$ 都非零。
每条 $X=-i$ 或 $Y=-j$ 上限制多项式的根都是互异的负整数。取一格 $G(-i,-j)\ne0$，
从行列分解比较得 $a/b\in\mathbb Q$。无穷远处的斜率给出 $|a/b|^k=(A/B)^d$。
任取 $p\mid B$，必有 $k\mid d\,v_p(B)$。当 $k=3$ 或 $k\ge5$，
$0<v_p(B)\le\lfloor\log_2 k\rfloor<k/2$（$2^k>k^2$ 对 $k\ge5$ 由归纳得），
所以 $d\ge3$。长度 4 已有直接证明。每个分量均定义在某个数域，且在无穷远有至少三个不同点，
最高次项无重因子保证这些点光滑。由 [Siegel 整点定理](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.1016/S1631-073X(02)02240-9/)
每个分量的整点有限。这一步没有给出可计算的统一截止值，也没有证明联合像为空。

## 三、所有高度的判据（Lean）

令 $A=\operatorname{coef}(n,m,k), B=\operatorname{coef}(m,n,k), C=\max(A,B)$，
$D=FW^2$。全格通过给 $AP_m\equiv BP_n\pmod D$。取
$$
 q_0=1+\left\lfloor\frac{CL(m+k)^k}{W(m+1)^k}\right\rfloor.
$$
对任意 $q\ge q_0$，相等 $M_m=M_n$ 等价于同时成立

1. 全格通过。
2. 弱幂界 $(m+1)^k\le FLW$。
3. $\lfloor AP_m/D\rfloor\equiv\lfloor BP_n/D\rfloor\pmod q$。

低位相同且商同余给出模 $Dq$ 同余。第二条与 $q$ 的选择保证两个数均小于 $Dq$。
反向由相等立即得到。min_radix 仅断言 $q_0$ 为这条充分大小不等式的最小模数。
若第三条自动成立，例如 $q_0=1$，可省去补查。先前的 high 对 $m+1\ge65k$ 已可直接省去。
对低处没有证明前两条单独足够。

另由 [Dusart 的显式素数区间](https://www.ams.org/journals/mcom/1999-68-225/S0025-5718-99-01037-6/S0025-5718-99-01037-6.pdf)，
当 $m\ge3275$ 且 $m+1<65k$，在 $m$ 与 $m+k$ 之间有素数，因为
$1/(2\log^2 m)<1/65$（必要时对略大于 $m$ 的实数应用）。此素数不能整除左段最小公倍数。
此段为纸笔推论，未运行 $m<3275$ 的有限枚举。

## 四、尺度、正反窗口与删格（Lean）

[Quotients](../LeanSmallProblems/Erdos677/Quotients.lean) 的 compressed 对任意一侧成立。
设 $a+i=\ell_i u_i$，其中 $\ell_i=\gcd(a+i,L)$，$Q=\lfloor(a+k)/Z\rfloor$，
$T=(a+k)\bmod Z$，$Z>0$。同时满足
$Zr_i\le u_i,\ L(u_i-Zr_i)+k\le Z$ 当且仅当
$$
 L\mid Q,\quad r_i=Q/\ell_i,\quad k-i\le T,\quad
 L(T-(k-i))+\ell_i k\le\ell_i Z\quad(1\le i\le k).
$$
关键是 $\operatorname{lcm}_i\ell_i=L$。同侧首项只能全零或全正。
反例的左侧全正且满足这些余量限制时，
$$
 L+k\le Z,\qquad ZL\le n+1.
$$
因为 $Z<L+k$ 将强迫所有余量为零，所有 $n+j$ 就会相同。
因此 $n+1<L(L+k)$ 时这条正首项路线无尺度可选，不能据此排除反例。
在较大起点也尚未证明一定能使两边首项总积相等。

[WindowRules](../LeanSmallProblems/Erdos677/WindowRules.lean) 令
$a=\ell_i(m)(R_i\bmod Z), b=\ell_j(n)(S_j\bmod Z)$。正向命中给同余且相等或相差至少 $Z$。
反向命中且 $Z\nmid U_{ij}$ 时 $a+b\ge Z$。
把每格各自所需的所有窗口、尺度与其他局部条件合为 $P_z$。
对允许删法向下封闭、保留条件向上封闭的规则，存在删法通过全部保留格且保留图达标，
当且仅当删去恰好所有失败格可行且所得图达标。严格 Hall 扩张与连通性在固定顶点集上都向上封闭。
对非单调规则须另查允许的超集。通过这些必要条件不保证存在原始区间。

### 任意带符号首项与进位（纸笔）

允许整数 $r_i,\alpha_i$，只要求 $R_i=Zr_i+\alpha_i$。令
$c_i=\lfloor(\ell_i(m)\alpha_i+k-i)/Z\rfloor$。用向下取整即有
$Q_m-c_i=\ell_i(m)r_i$。列侧同理记为 $s_j,\beta_j,f_j,Q_n$。
对每个素数 $p$ 定义
$$
 d_i(p)=\begin{cases}
 v_p(|Q_m-c_i|)-v_p(|r_i|),&r_i\ne0,\\
 v_p(\ell_i(m)),&r_i=0.
 \end{cases}
$$
列侧类同记为 $d'_j(p)$。则 $v_p(A)+\sum_i d_i(p)=v_p(B)+\sum_j d'_j(p)$，
由 low_ratio 立即推出。零项保留低层因子，避免对零取赋值。若每侧进位恒定且首项均非零，
模 $k$ 化简恢复绝对值首项总积的同余。任意进位时仍有逐素数等式，但一般不能删掉修正项。
此式重写了必要条件，未产生无条件矛盾。

## 五、多项式参数的第二种计数与高次节省

[Powers](../LeanSmallProblems/Erdos677/Powers.lean) 与
[Path](../LeanSmallProblems/Erdos677/Path.lean) 的组合如下。固定低层因子 $a,b$ 与周期系数 $A,B$，
以行、列积多项式 $p,q$ 写 $x=ap-i,y=bq-j$，设
$H(T)=A P(x(T))-B P(y(T))$。若这行和列都有正次数，首项比较与 no_power 保证 $H\ne0$。
这包括任意整数多项式表中有一个非恒定格、其余各格在候选参数处均为正的情况。
其他格的多项式都非零，故行和列的乘积次数不会下降。若全部恒定则直接回到给定整表的判定。

* 不使用最低非零系数的计数。整数根数至多 $k\max(\deg p,\deg q)$。单格参数情形
  $p=rT,q=sT$ 有额外的零根，故正根至多 $k-1$。对 $a,b,A,B\mid L$ 取并，
  单格候选中能满足此多项式的正参数至多 $\tau(L)^4(k-1)$。它依然依赖同一组固定的邻格数据。
* 若 $d$ 是最低非零次数且 $d+1,\ldots,d+g-1$ 的系数为零，正根必须满足
  $t^g\mid |[T^d]H|$。这是 gap_dvd，$g=1$ 恢复旧式。没有缺项时不可直接提取更高次幂。
  对任意 $g\ge1$，除掉 $t^d$ 后截断得到
  $t^g\mid\sum_{r=0}^{g-1}[T^{d+r}]H\,t^r$（纸笔）。保留中间项可作逐阶筛选。
* 另一条纸笔复核直接在任意整数 $c$ 用 $t-c\mid H(t)-H(c)=-H(c)$。
  当 $H(c)\ne0$ 时，$t$ 只可能是 $c$ 加有符号因子。
  任取 $\deg H+1$ 个不同整数，至少有一个可用。这与最低非零系数路线相互独立。
  此处仅做另一种推导，未由第三方复核。

## 六、任意逐格阶数的辅助多项式

[Kernel](../LeanSmallProblems/Erdos677/Kernel.lean) 的 simultaneous 已用 Lean 证明。
给任意有限指标集 $I$，每个指标给出两条整数多项式 $x_z(T),y_z(T)$ 与阶数 $e_z\ge0$。
只要
$$
 E=\sum_z e_z<N(D,k)=\sum_{b=0}^{k-1}\max(D+1-b,0),
$$
就存在非零 $G\in\mathbb Z[X,Y]$，总次数至多 $D$，$\deg_Y G<k$，且同时满足
$T^{e_z}\mid G(x_z(T),y_z(T))$。空族、零阶和重复曲线也包括在内。
具体取列为单项式 $X^aY^b$，行为 $(z,\ell)$，矩阵元为
$[T^\ell]x_z^a y_z^b$，其中 $0\le\ell<e_z$。整数核非零，
buildPoly 和 read_coeff 保证组装不丢失系数。可用有理消元再清分母。
固定次数的精确可行判据是矩阵秩小于列数，严格计数不等式只保证充分性。
这也给出用非零子式构造解的高度界。若秩为 $r$、矩阵元绝对值至多 $M\ge1$，
选 $r$ 个独立列和一额外列，用独立行的带符号余子式，得到系数绝对值至多 $r!M^r$
的非零解。其余行由独立行线性表示，故仍成立。秩为零时取单项式。这一高度估计为纸笔。

**从参数曲线到原格点的 jet（纸笔）。** 写 $F_0(X,Y)=A P(X)-B P(Y)$。
在 $z=(i,j)$ 平移后令 $f(u,v)=F_0(u-i,v-j)$，有 $f(0,0)=0$ 且
$f_v(0,0)=-B P'(-j)\ne0$。对 $e_z>0$，递推求有理多项式
$\psi(u)=\sum_{r=1}^{e_z-1}b_ru^r$，每步用 $- [u^r] f(u,\psi_{<r})/f_v(0,0)$
作为 $b_r$，于是 $f(u,\psi(u))\equiv0\bmod u^{e_z}$。取正整数 $c$ 清分母，
把 $x_z=cT-i,\ y_z=\psi(cT)-j$ 送入 simultaneous。因为 $c\ne0$，
得 $G(u-i,\psi(u)-j)\equiv0\bmod u^{e_z}$。

在 $\mathbb Q[u,v]/(u,v)^{e_z}$ 中，$f$ 与 $v-\psi(u)$ 生成同一理想。
事实上除以 $v-\psi$ 的余式消失，商的常数项 $f_v(0,0)$ 非零，因而可逆。
同样对 $G$ 作除法得到 $G\in(F_0)+(X+i,Y+j)^{e_z}$，这里系数在有理数域。
把有限多格的表示式统一清分母，所得非零整数倍的 $G$ 满足
[Jets](../LeanSmallProblems/Erdos677/Jets.lean) 的整数 jet，次数不变。零阶直接成立。
清分母可能增大系数，不能把前一段的子式界原样带入。对具体输入可以按此算法计算新范数及结式。
递推、局部理想和统一清分母尚未形式化，系数界和结式界的统一优化也仍缺。

## 七、可变内层滤子

[Envelopes](../LeanSmallProblems/Erdos677/Envelopes.lean) 的 variable_inner 与 ordinary 允许内层非平凡滤子
$p_m$ 随 $m$ 变化。在 uniform 假设下，上下极限都趋零。
普通内极限最终存在且外极限为零，当且仅当沿外层滤子最终有
$\liminf_{p_m}f_m=\limsup_{p_m}f_m$。当内层为自然数时，最终为柯西列即足够。
一致趋零本身不保证普通内极限，例为 $(-1)^h/(m+1)$。

## 核验与缺口

专题构建用 lake build LeanSmallProblems.Erdos677.All。37 项公理检查只含标准公理。
Lean MCP 的 lean_diagnostic_messages 返回 10 个文件空诊断，进程清理时报告事件循环已关闭。
未运行有限搜索。未做第三方独立复核。主猜想仍有原有的占位证明。
现阶段的关键缺口是对所有潜在反例无条件控制删格行积，或在无可用共同尺度时找到别的排除机制。
