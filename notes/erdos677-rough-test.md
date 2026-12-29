# Erdős 677 · 全部小素数都可以从第一阶模数中删掉

2026-12-29。接[全表停止判据](erdos677-jet-obstruction.md) §5 和[两次约分](erdos677-joint-height.md) §1。研究目标是看清辅助多项式能否给出独立矛盾。这次得到一个全高度的大小定理、两条低次数辅助式，以及这种方法的停止边界。[首项的联合取值](erdos677-lead-price.md)记录不限制次数和任意删格时的精确结论。

## 1　剩下的模数有多大

令 $k\ge2,\ 0\le x,\ x+k\le y$ 均为整数。记
$$
 P(X)=\prod_{i=1}^k(X+i),\quad M_x=\operatorname{lcm}_{i=1}^k(x+i),\quad
 f_x=P(x)/M_x,\quad L_b=\operatorname{lcm}(1,\ldots,b),\quad L=L_k,
$$
$$
 G=\gcd(M_x,M_y),\quad V=M_x/G,\quad U=M_y/G,\quad
 \Delta=|U-V|,\quad \Omega=G/L,\quad N=\lfloor(y+k)/2\rfloor .
$$
定义
$$
 H=\prod_{p\le k}p^{\nu_p G},\qquad Q=\prod_{p>k}p^{\nu_p G},\qquad G=HQ .
$$
两个乘积的下标均为素数。本文 $H$ 只指小素数部分。全表大小条件记作
$$
 \mathcal S:\quad k\binom{y+k}{k}\le G,\quad\text{等价于}\quad
 P(y)\le(k-1)!\,G.
$$
碰撞必满足 $\mathcal S$，因为 $f_y\mid(k-1)!$。

**定理 1。** 对任意上述输入，
$$
 \boxed{\mathcal S\ \Longrightarrow\quad kQ>L.} \tag{1}
$$
这里去掉了每个 $p\le k$ 的**全部**共同幂，包括超过 $k$ 的高层。仅从 $G$ 除掉 $L$ 通常会保留这些高层。判定时仍需用实际的损耗 $f_x,f_y$，大小条件中的 $G$ 也没有换成 $Q$。

由 $k!M_s\le L P(s)$ 及 $P(x)<P(y)$，$\mathcal S$ 下有 $1\le U,V\le L/k$。所以对任意正整数 $J$，只要它的素因子都不超过 $k$，就有
$$
 \boxed{M_x=M_y\iff\mathcal S\ \land\ Q\mid J\Delta.} \tag{2}
$$
特别地，[原来的周期行列式](erdos677-joint-height.md) $R=J\Delta$ 中 $J$ 整除约分后两个周期系数的积，后者整除 $L$。因此在 $\mathcal S$ 下，$Q\mid R$、$\Omega\mid R$、$Q\mid\Delta$、$\Omega\mid\Delta$ 和真实相等完全等价。这个结论解决了旧的额外因子会不会使全高度判定失真的问题。它没有给出 $R\ne0$，也没有断言 $R<\Omega$。

## 2　大小定理的证明

若 $g=\gcd(x+i,y+j)$，则 $g$ 同时整除正数 $x+i$ 和 $y+j-(x+i)$，故 $g\le N$。对所有格取最小公倍数，得 $G\mid L_N$。有三条独立于相等的上界
$$
 \begin{aligned}
 H&\le N^{\pi(k)},\\
 H&\mid L_k L_{\lfloor\sqrt N\rfloor}L_{\lfloor N/k\rfloor},\\
 H&\mid L_k L_{\lfloor\sqrt N\rfloor}\qquad(k\ge4,\ N\le3k).
 \end{aligned} \tag{3}
$$
第一式逐素数取界。对后两式，固定 $p\le k$，令 $a=\lfloor\log_p k\rfloor$，$b=\lfloor\log_p N\rfloor$。平方根处可取 $\lfloor b/2\rfloor$ 层。若 $b\le 2a$，已经足够。若 $b>2a$，由 $k<p^{a+1}\le p^{2a}$ 得 $p^{b-2a}\le N/k$，补回的层数足够。若同时 $k\ge4,N\le3k$，则 $p^a\ge3$，故 $N\le3k< p^{2a+1}$，排除了 $b>2a$。

下面证明 $kG>LH$。实数估计只引用与[上篇 §5](erdos677-jet-obstruction.md)相同的已发表定理，Rosser–Schoenfeld 定理 12 给出 $\log L_b<1.03883b$，从而
$$
 L_b\le 8^{b/2},\qquad \log L_b\le 1.04b.
$$
参见 [Broadbent 等，v2，(3.20)、(3.23)](https://arxiv.org/abs/2002.11068v2)。本文不需要素数定理的渐近余项。下文 $\log$ 为自然对数。

$k=2,3$ 时，若 $N\le4$ 则 $G\le L_4=12$，$k=3$ 与 $G\ge3\binom63$ 矛盾。对 $k=2$，$G\ge2\binom42=12$，而 $N\le4$ 给 $H\le4$，故 $kG>LH$。若 $N\ge5$，两种长度均有 $H\le N^2$，$kG\ge k^2\binom{2N}k>6N^2\ge LH$，最后一个严格界对 $k=2$ 由 $4N(2N-1)>6N^2$，对 $k=3$ 由 $\binom{2N}3\ge\binom{2N}2$。

以下 $k\ge4$。从 $\mathcal S$ 和[上篇 §5](erdos677-jet-obstruction.md)的配对估计得到
$$
 N>2k,\qquad G>(4N/k)^k. \tag{4}
$$
简述推理。逐因子比较得 $\binom{y+k}k\ge (N/k)^k\binom{2k}k$，而 $k\binom{2k}k>4^k$。若 $k\le N\le2k$，由算术几何平均 $(N/k)^k\ge 2^{N-k}$，故 $G>2^{N+k}\ge 8^{N/2}$，与 $G\mid L_N$ 冲突。

**高处。** 若 $N\ge k^2/2$，由 $2\pi(k)\le k+1$、(3)、(4) 得
$$
 \frac{kG}{LH}>\frac{k(4N/k)^k}{8^{k/2} N^{(k+1)/2}}
 =\sqrt2\left(\frac{2N}{k^2}\right)^{(k-1)/2}>1 .
$$
若 $N\ge k^2$，仅用 $L\le4^k$ 即够，(4) 的第二式也不需要解析估计。

**余下范围的共同下界。** 置 $t=N/k$。有
$$
 \binom{4k}k\ \ge\ \frac{27}{64\sqrt k}\left(\frac{256}{27}\right)^k .
$$
事实上 $\sqrt k\binom{4k}k(27/256)^k$ 在 $k=1$ 取 $27/64$，相邻项比值平方减一的正分母为 $k[64(3k+1)(3k+2)(3k+3)]^2$，分子为
$$
 36(k+1)(14976k^4+29952k^3+21572k^2+6596k+729)>0 .
$$
逐因子比较 $\binom{2N}k$ 与 $\binom{4k}k$、$\binom{4k+2}k$，再用 $(4k+j)/(3k+j)\ge5/4$ 对 $j=1,2$ 成立，得
$$
 \frac{kG}{L^2}\ge
 \frac{27}{64} k^{3/2}\left(\frac{32}{27}\frac t2\right)^k,\qquad
 \frac{kG}{L^2}\ge
 \frac58 k^{3/2}\left(\frac{32}{27}\frac{N}{2k+1}\right)^k. \tag{5}
$$

**中低处，$2<t\le3$。** 由 (3) 只需超过 $L_{\lfloor\sqrt N\rfloor}$。在 $4\le k\le5$、$6\le k\le8$、$9\le k\le11$ 三个范围，$N\le3k$ 分别给上界 $L_3=6,L_4=12,L_5=60$。(5) 第二式中去掉 $N/(2k+1)\ge1$，余下的下界随 $k$ 严格增大，在三个左端均已严格超过相应上界。

若 $k\ge12$，对固定 $k$，$k\log N-1.04\sqrt N$ 在本段严格增大。故由 (5) 第二式，只要
$$
 \log(5/8)+\tfrac32\log k+k\log(32/27)-1.04\sqrt{2k+1}>0 .
$$
在 $k=12$，前三项大于 $3.2+12/6=5.2$。导数大于 $1.5/k+1/6-1.04/\sqrt{2k}>0$，最后一步用算术几何平均。

**中高处，$3<t<k/2$。** 若 $7\le k\le 11$，用 (3) 第一式和 (5) 的二项式下界，直接得到
$$
 \frac{kG}{LH}\ge
 \frac{27k}{64\sqrt t}
 \left(\frac{32}{27}\sqrt{\frac{2t}{k}}\right)^k
 N^{(k+1)/2-\pi(k)} .
$$
对 $7\le k\le8$ 前因子与括号幂的乘积在 $t=3$ 已大于一，且随 $t$ 增大。对 $9\le k\le11$，因 9 不是素数，末因子至少为 $N$。代入 $t=3$ 后用 $k\ge9$、括号底数 $> 0.87$ 得整体至少 $(27/64)81\sqrt3\,(0.87)^{11}>1$。

若 $k\ge12$，由 (3) 第二式和 (5) 第一式，只需
$$
 \log(27/64)+\tfrac32\log k+k\log(16t/27)-1.04(\sqrt{tk}+t)>0 .
$$
对 $t$ 的导数为 $s-1.04(\sqrt{s}/2+1)$，其中 $s=k/t\ge2$，故为正。代入 $t=3$，左边对 $k\ge12$ 的导数大于 $\log(16/9)-1.04/4>0$。在 $k=12,t=3$，左边大于 $2.77+12(0.57)-1.04(6+3)>0$。以上小数比较均可用 $\log z=2\sum_{j\ge0}w^{2j+1}/(2j+1)$，$w=(z-1)/(z+1)$ 验证，取正项下界即可。至此各范围覆盖，(1) 得证。

## 3　两条达到次数下限的辅助式

对 $z=(i,j)$ 记
$$
 n=x+i,\quad m=y+j,\quad g=\gcd(n,m),\quad n'=n/g,\quad m'=m/g,
 \quad W_z=g/\gcd(g,L),\quad q_z=\prod_{p>k}p^{\nu_p g}.
$$
一个 $p>k$ 在每侧至多出现于一项。因此 $Q=\prod_z q_z$，各 $q_z$ 两两互素。设 $T_i=\prod_{\ell\ne i}(\ell-i)$，将 $f_yT_i/(f_xT_j)$ 约成分母为正的 $a_z/b_z$。记 $E_z=b_z m'-a_z n'$。则
$$
 \gcd(q_z,E_z)=\gcd(q_z,\Delta). \tag{6}
$$
这里及下文对有符号整数取非负 gcd。事实上对 $p^e\parallel q_z$，$f_x,f_y,T_i,T_j$ 均为单位，$p^e\parallel G$。将 $P(x),P(y)$ 在 $-i,-j$ 展开至一次，除去 $g$ 后模 $p^e$ 得
$$
 f_x T_j m'- f_y T_i n'
 \equiv (G/g)\,f_x f_y (U-V) \pmod {p^e}.
$$
约成 $a_z,b_z$ 时去掉的因子也是单位。这与[首阶本原方向](erdos677-jet-obstruction.md) §5 一致。以下把所有这样的局部比较压进两条全局多项式。

取行列划分 $I\sqcup I^c=J\sqcup J^c=[k]$，每边大小均为 $\lfloor k/2\rfloor$ 或 $\lceil k/2\rceil$。令 $X_I=\prod_{i\in I}(X+i)$，$Y_J$ 类似。对两组多项式对分别作同一个构造
$$
 (A_0,B_0)=(X_IY_{J^c},\,X_{I^c}Y_J),\qquad
 (A_1,B_1)=(X_IY_J,\,X_{I^c}Y_{J^c}),
$$
$$
 R_\ell(X,Y)=\frac{B_\ell(x,y) A_\ell(X,Y)-A_\ell(x,y) B_\ell(X,Y)}
 {\gcd(A_\ell(x,y),B_\ell(x,y))}\quad(\ell=0,1).
$$

**定理 2。** $R_0,R_1$ 都是非零整系数过点式，每个变量次数至多 $\lceil k/2\rceil$。在每个格点 $(-i,-j)$ 恰好一个式子为零，记它为 $R$。令
$$
 D_z=b_z\,\partial_X R(-i,-j)+a_z\,\partial_Y R(-i,-j).
$$
这是首阶读数，允许为零。用 $L$ 缩放两坐标后会再乘一个与 $q_z$ 互素的 $L$。对每个划分均有
$$
 \boxed{\gcd(q_z,D_z)=\gcd(q_z,\Delta),\qquad
 \prod_z\gcd(q_z,D_z)=\gcd(Q,\Delta).} \tag{7}
$$
因而在 $\mathcal S$ 下，给定输入不等当且仅当有一格 $q_z\nmid D_z$。两个辅助式的构造只用实际点、因子分组及整数约分，不预先使用 $\Delta$。

**证明。** $R_0$ 在同组的两个矩形 $I\times J,I^c\times J^c$ 为零，$R_1$ 在另外两块为零。在不属于自己的格子，一个乘积含两个零，另一个无零，所以值非零。换序至多改变 $R$ 的符号，可在指定格设 $A=(X+i)A'$、$B=(Y+j)B'$。写
$$
 r=A'(x,y),\ s=B'(x,y),\ \rho=A'(-i,-j),\ \sigma=B'(-i,-j),
 \quad d=\gcd(n'r,m's),\quad c=n'r/d,\ f=m's/d .
$$
其余各因子在格点都为绝对值小于 $k$ 的非零整数，故 $r\equiv\rho,\ s\equiv\sigma$ 模 $q_z$ 且均为单位。由 $\gcd(n',m')=1$ 知 $d\mid rs$，故 $d$ 也是单位。直接展开
$$
 dD_z=d(b_z\rho f-a_z\sigma c)
 \equiv \rho\sigma (b_z m'-a_z n')\pmod{q_z}.
$$
结合 (6) 即证。这也说明任取不同分组反复检查，模 $q_z$ 的整除精度不会改变。$D_z=0$ 时不能把它称作首个非零系数。

**次数下界。** 更一般地，任意整环上，两个非零式共同在 $k\times k$ 方格逐点覆盖零值，两个变量的次数上限同为 $d$，则 $2d\ge k$。否则固定任意一行，乘积作为第二变量多项式有 $k$ 个根，次数不足 $k$，故该行必有一个式子恒零。两个式子各取关于第二变量的首项系数，它们的积关于第一变量也有 $k$ 个根，次数同样不足 $k$，与整环中非零元的乘积非零矛盾。这里证明的是全表覆盖的最小共同次数上限。若只在 $q_z>1$ 的格子要求消失，下界不自动适用。

## 4　这条路线能否证明原问题

从分离与 $\mathcal S$ 出发，若 $\Delta>0$，则 (7) 右边至多为 $\Delta<L/k$，而 $Q>L/k$。若 $\Delta=0$，则右边恰为 $Q$。因此即使允许任意划分以及按格选择最好的划分，**整除读数没有进一步的优化空间**。这给出了用户所问的停止线，不能用换划分或重复提高同类精度来保证所有输入都落在第一种情形。

可以独立尝试的对象只剩下这些式子在通常绝对值下的大小或另一个不变量。这里还能检查一个看似有希望的节省。对任意行列划分，设 $A_0,B_0,A_1,B_1$ 如上，$h_\ell=\gcd(A_\ell(x,y),B_\ell(x,y))$。对 $p>k$，若两端都有 $p$，承载格恰属于一个分组，此时仅该组的 $h_\ell$ 含 $p$ 且指数为 $\nu_p G$。若只在一端有 $p$，两组都无贡献。所以
$$
 (h_0h_1)_{>k}=Q,\qquad
 \max_{\ell=0,1}\frac{A_\ell(x,y)B_\ell(x,y)}{h_\ell^2}
 \ \ge\ \frac{P(x)P(y)}{h_0h_1}.
$$
第二式由两数几何平均得出。换分组可以重分配两组的约分量，却不能增加总的大素数约分。碰撞时 $P(x)P(y)$ 的大素数部分为 $Q^2$，两组约分后四个系数的大素数部分之积仍为 $Q^2$。仅靠均分这个乘积，不能得到每格都很小的导数。这个检验涉及真实系数，区别于 (7) 的同余计算。

因此更值得问的是**带符号的消去**。例如当 $k$ 为偶数时，可选两组都平分，使两式的两个乘积均有相同双次数。对指定格，写 $D_z=\pm(b_z\rho f-a_z\sigma c)$。只有两项符号一致才可能经相减变小。能否单从分离、$\mathcal S$ 和损耗，证明存在某次分组和一格满足 $0<|b_z\rho f-a_z\sigma c|<q_z$？若能则由 (7) 立即排尽碰撞。这个比单纯不整除更强的构造要求尚无存在性保证。不能用 $\Delta>0$ 来选择分组，也没有证明所有可能的证明都必须经过这个不等式。下一步应先检查符号和最小可达大小，若它们只复现 $\Delta$ 或约分守恒，就停止该尝试。当前没有排除新的真实碰撞。

### 4.1　先做符号检验，得到一个二次间隔

把当前格放在 $I\times J$，其余三种情况只需重命名两组。记
$
 X=X_I(x),\ Y=Y_J(y),\ R=X_{I^c}(x),\ S=Y_{J^c}(y),
 \quad R_*=X_{I^c}(-i),\ S_*=Y_{J^c}(-j).
$
此处 $R,S$ 只是两个补集积。记 $A=|b_z\rho f|,\ B=|a_z\sigma c|$，沿用 §3 的约分系数。由 $T_i=X_I'(-i)R_*,\ T_j=Y_J'(-j)S_*$ 及 $\rho=X_I'(-i)S_*,\ \sigma=Y_J'(-j)R_*$ 得
$
 \frac{b_z\rho f}{a_z\sigma c}
 =\frac{f_x S_*^2 RY}{f_y R_*^2 XS}
 =\frac UV \left(\frac{S_*R}{R_*S}\right)^2>0. \tag{8}
$
两项本身总同号，故 $|D_z|=|A-B|$。需要区分的符号是**平方之前的补集比**。将该比写成 $\varepsilon r/s$，$\varepsilon=\pm1$，$r,s$ 为互素正整数。因为 $R\equiv R_*, S\equiv S_*\bmod q_z$，且四个因子均为单位，即使不假设相等，也有
$
 q_z\mid \varepsilon r-s.
$
若碰撞，则 $(A,B)=\gcd(A,B)(r^2,s^2)$。令 $D'_z=|D_z|/\gcd(A,B)$。于是
$
 \boxed{\varepsilon=+1,\ D'_z>0\quad\Longrightarrow\quad
  D'_z=|r-s|(r+s)\ge q_z(q_z+2).} \tag{9}
$
对负号只从 $q_z\mid r+s$ 得出 $q_z\mid D'_z$。这个抽象推论不能加强为相同的二次界。任意奇数 $q=2u+1\ge3$，取 $r=u+1,s=u$ 即有 $r^2-s^2=q$。此例是对根的整除信息的反例，没有声称能用真实碰撞实现。

对正号，(9) 把足够的大小目标放宽到 $0<D'_z<q_z(q_z+2)$，与未约分的导数比较也不同。它的局限可以精确定位。若先假设相等，再只用补集比来估计 $D'_z$，则 $q_z\mid r-s$ 已独立成立，二次间隔会自动满足。若先用全部输入，真正要控制的是
$
 \frac{|Ur^2-Vs^2|}{\gcd(Ur^2,Vs^2)} .
$
这是 (8) 的本原差。仍需要一个独立的实数大小或可达性论证。这一步把根的符号、额外约分和一般输入的缺额分开，没能由 $\mathcal S$ 保证存在击穿间隔的格子。与[旧的平方比方法](erdos677-joint-height.md)相比，这里保留了平方根的具体模数和符号。

## 5　验证范围

* [LeadRough](../LeanSmallProblems/Erdos677/LeadRough.lean) 以晚起点 $m=y$、早起点 $n=x$ 表示。middle、general、count 验证 (3)，threshold、decision、determinant、product 分别验证大小门槛的传递、任意小素数乘子、旧行列式及全格乘积。high 在 $k\ge4,\ N\ge k^2$ 直接证明 $L\le kQ$，无外部估计。Lean 中非严格界已足以推出判别。
* [LeadCut](../LeanSmallProblems/Erdos677/LeadCut.lean) 的 primitive、read 验证给定余因子及同余后的消去，cover 验证整环上的两式次数下界。模每个 $q_z$ 的任意因子都可用 read。具体分组代入、(6)、对全部高度的实数比较和约分量的分配是纸笔证明。解析输入如 §2，未导入未证假设。
* [LeadSquare](../LeanSmallProblems/Erdos677/LeadSquare.lean) 核验比例交叉乘积恒等式、给定平方比后的本原化、两种根符号的下界和奇数模数例子。实际补集的代入和一般输入的 (8) 为纸笔证明。
* [联合首项笔记](erdos677-lead-price.md) §6 汇总本轮三个专题的 Lean、MCP 和公理检查。已对照本地 [GapDet](../LeanSmallProblems/Erdos677/GapDet.lean)、[RoughGrid](../LeanSmallProblems/Erdos677/RoughGrid.lean)、[JetFirst](../LeanSmallProblems/Erdos677/JetFirst.lean)、[ContactBarrier](../LeanSmallProblems/Erdos677/ContactBarrier.lean) 及历史文献笔记。未把已有的缺额分解、平方根层计数或根数界当作独立的新颖性主张。未做整数候选枚举。
