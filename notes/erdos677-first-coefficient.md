# Erdős 677 的有限截断与首项的精确公因数

设 $k\ge2,\ m\ge n+k,\ n\ge0$，记 $L_k=\operatorname{lcm}(1,\ldots,k)$，
$M_s=\operatorname{lcm}(s+1,\ldots,s+k)$。对 $z=(i,j)\in[k]^2$ 写
$$
 g_z=\gcd(m+i,n+j),\qquad U_z=g_z/\gcd(g_z,L_k).
$$
只用有限次整系数运算就能证明首项整除。放开辅助式的大小限制后，同一格的全部首项恰好恢复 $U_z$。

## 1. 消去截断误差

取 $f,G\in\mathbb Z[w,t]$，其中 $f=w+O((w,t)^2)$，即余项总次数至少二。沿过原点的分支，设 $G$ 首个非零项为 $at^r$，允许 $r=0$。从常数项零出发，逐阶选取次数至多 $r$ 的 $P(t)$ 使 $f(P(t),t)\equiv0\bmod t^{r+1}$。每阶新系数的倍率为一，所以 $P$ 有整系数，且 $G(P(t),t)\equiv at^r\bmod t^{r+1}$。令 $Z=w-P(t)$，分别从 $f,G$ 减去代入 $P(t)$ 的值，得到整系数恒等式
$$
 f=ZU+t^{r+1}J,\qquad G=ZR+t^r V,\qquad U(0,0)=1,\quad V(0,0)=a .
$$

这里 $U$ 是 $f(w,t)-f(P(t),t)$ 除以 $w-P(t)$ 的商，常数项等于 $f$ 关于 $w$ 的一次项系数。$J,V$ 分别是 $f(P(t),t),G(P(t),t)$ 除去相应的 $t$ 幂所得的整多项式。即使 $G$ 在格点恰好为零，也只需算到第一个非零系数就可以停止。

设有理点 $(w_*,t_*)\ne(0,0)$ 同时使 $f,G$ 为零，且 $Dw_*,Dt_*\in g\mathbb Z$，$D,g$ 为正整数。置 $d=g/\gcd(g,D)$。两坐标都可写成 $d$ 的整数倍除以与 $d$ 互素的 $D/\gcd(g,D)$，故任何整系数多项式在该点模 $d$ 等于常数项。若 $t_*\ne0$，在有理数中将
$$
 UG-Rf=t^r(UV-tJR)
$$
约去 $t_*^r$，再模 $d$ 得 $d\mid a$。若 $t_*=0$，则 $Z_*=w_*\ne0$，由 $f=0$ 得 $U_*=0$，故 $d\mid1$。两种情形都只扣一次分母。

假设 $M_m\mid M_n$。在[大点插值](erdos677-extra-rows.md)中，取 $(X,Y)=(-i+L_k u,-j+L_k v)$，再作整可逆线性变换得到 $(w,t)$。大点 $(m,n)$ 对应的坐标满足上述条件，取 $D=L_k,\ g=g_z$ 即得 $U_z\mid a_z$。具体地，两个平移量为 $m+i,n+j$，均非零且被 $g_z$ 整除。变换保留这一共同整除，行列式为单位又保证像点不为原点。先把乘积曲线的两个线性系数约成互素整数，再用 Bézout 等式选取变换的第二行，就能把线性部分变为 $w$。

各格可以用不同的辅助式和首阶。只要每格得到非零的 $a_z$，就有 $\prod_z U_z\le\prod_z |a_z|$。左侧乘上 $L_k$ 恰为 $M_m$，而右段逐项相乘至多为 $(k-1)!M_m$。于是只需控制右侧各个首项的乘积就有高度限制。

[JetDivisor](../LeanSmallProblems/Erdos677/JetDivisor.lean) 的 `Erdos677.Jets.local_dvd` 从给定分解在有理点的两条等式推出整除，允许任意坐标指标集。[JetCost](../LeanSmallProblems/Erdos677/JetCost.lean) 的 `Erdos677.Jets.cost` 在 $M_m\mid M_n$ 下，若各格给定两坐标的局部数据、$0<|a_z|\le BC^{r_z}$、$C>0$ 且 $\sum_z r_z\le kD$，则
$$
 (m+1)^k\le(k-1)!\,L_k\,B^{k^2}C^{kD}.
$$
此处 $D$ 已改指次数预算。分支的构造、系数估计和总交数界仍由纸笔给出。

## 2. 全部首项能共同整除到什么程度

[JetExact](../LeanSmallProblems/Erdos677/JetExact.lean) 的 `choose_iff` 给出以下等价式，其中 $N\ge0,\ k\ge1$，$d$ 是任意正整数。
$$
 \left(\forall\,1\le h\le k,\ d\mid\binom Nh\right)
 \iff d\mid N/\gcd(N,L_k).
$$
$N=0$ 直接成立。否则令 $M=\operatorname{lcm}(N,L_k)$。若左边成立，Pascal 递推给 $\binom{N-1}{h-1}\equiv(-1)^{h-1}\pmod d$。由 $h\binom Nh=N\binom{N-1}{h-1}$，得 $d\mid (M/h)\binom{N-1}{h-1}$，故 $d\mid M/h$。因此每个 $h$ 都整除 $M/d$，合并后得 $dL_k\mid M$，再用 $M/L_k=N/\gcd(N,L_k)$ 即得正向。反向由同一恒等式得 $N\mid L_k\binom Nh$，约去公因数即可。

由 Vandermonde 展开，$\binom{x+N}h-\binom xh$ 等于 $\binom Nh$ 加上较低正次数项的整数线性组合，故任意固定 $x\ge0$ 的全部差有相同公因数判据（`shift_iff`）。对两坐标分别取 $(x,N)=(k-i,m+i),(k-j,n+j)$。令 $b=\gcd(g_z,L_k)$，两个判据合起来推出 $db$ 整除两次平移量，故 $d\mid U_z$。反向由 $g_z\mid L_k\binom Nh$ 即得（`packet_iff`）。保留两条坐标轴并加入所有乘积与整线性组合，不改变判据。事实上坐标差的整除由只选一项直接读出，反向用同余对加法和乘法封闭。`binValue_iff` 允许任意正次数盒 $D$，此时将 $L_k$ 换为 $L_D$。

取完整次数盒 $D=k$，用以下 $2k$ 个辅助式
$$
 \binom{k+X}h-\binom{k+m}h,\qquad
 \binom{k+Y}h-\binom{k+n}h,\qquad 1\le h\le k .
$$
它们在大点消失，按 §1 平移后局部系数为整数，这可由 Vandermonde 展开及 $\binom{L_k u}l=(L_k u/l)\prod_{b=1}^{l-1}(L_k u/b-1)$ 直接看出。每格中 $k-i<k+m$、$k-j<k+n$，两处大点自变量均至少为 $h$，所以二项式差的常数项严格为负。这些差直接给出各自的首项，最大公因数恰为 $U_z$。这里包括第二变量次数为 $k$ 的项，故使用完整次数盒，未沿用插值时第二变量次数严格小于 $k$ 的限制。对所有在大点消失、局部整系数且有非零首项的辅助式取最大公因数，§1 给出反向整除，故仍恰为 $U_z$。

这里的等号由有限组零阶项见证，允许常数随大点改变。若要求预先选定辅助式、压低系数或共同限制多个起点，这组见证可能不再适用。此结论只刻画无大小约束时单格首项的共同整除。[平方和估计](erdos677-energy.md)使用跨格的共同预算，[格内展开](erdos677-cell-jet.md)还使用后续系数与多个解之间的约束。
