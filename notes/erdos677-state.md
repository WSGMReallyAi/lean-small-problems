# Erdős 677 的周期系数、两项递推与交点

取 $m=n+d,\ d\ge k\ge1$，设 $X=m+n+k+1$，$L_h=\operatorname{lcm}(1,\ldots,h)$，$L_0=1$，$L=L_k$。仍记 $P(a,k),M(a,k)$ 为 $(a,a+k]$ 中所有整数的乘积和最小公倍数。目标是排除 $M(m,k)=M(n,k)$。本轮研究哪些量可以无损恢复，哪些小量只能用于排除候选。

| 保存的量 | 能恢复的内容与条件 |
| --- | --- |
| $k,n,d$ | 原题全部输入，$X=2n+d+k+1$。也可用 $k,X,d$，须保留 $X\ge d+k+1$ 及 $X-d-k-1$ 为偶数 |
| $k$ 和两起点模 $L_{k-1}$ 的余数 | 精确恢复本节的互素系数 $(A,B)$，仍需保留起点大小才能判断相等 |
| 给定区间时的 $E_1,F_1$ | $k\ge2$ 时精确恢复 $(A,B)$，从而恢复两列所有项。单列任意相邻两项也足够 |
| 任意格集中的有符号互素整数对及 $U_{ij}$ | 有相等解时能读出每一步余项和格集乘积的最大公因数。总量超过 §3 门槛时唯一识别系数对 |
| $T$、格集乘积或一族商的最小公倍数 | 用作上界或联合整除检验。单独保存这些数会丢掉系数方向、位置或重数分配 |

## 1. 从起点余数算出系数并限制它们的乘积

[Period](../LeanSmallProblems/Erdos677/Period.lean) 给出整数递推

$$
c(a,0)=1,\qquad c(a,h+1)=c(a,h)\gcd(a+h+1,L_h),\qquad c(a,k)M(a,k)=P(a,k).
$$

新成员与前面整段最小公倍数的最大公因数，恰好等于它和 $L_h$ 的最大公因数。对任何同时整除新成员和前段某一项的素数幂，取两者之差即可。一项到新成员的距离恰好遍历 $1,\ldots,h$，故反向也成立。由此 $c(a,k)$ 只依赖 $a\bmod L_{k-1}$，补上了[早期笔记](erdos677.md)中的周期性证明。这里未声称这个周期最小。

记 $g_0=\gcd(c(n,k),c(m,k))$，令

$$
A=c(n,k)/g_0,\qquad B=c(m,k)/g_0.
$$

这对系数在判断相等之前就已确定。它们为正、互素，且有精确等价

$$
 M(m,k)=M(n,k)\quad\Longleftrightarrow\quad A P(m,k)=B P(n,k).
$$

相等时严格有 $A<B$。对任意候选区间，无须假定相等，squeeze 证明

$$
\boxed{AB\mid T,\qquad T=\frac{L}{\gcd(L,\operatorname{lcm}(k,d,X))}.} \tag{1}
$$

**逐层证明。** 对素数 $p$，将 $v_p(c(a,k))$ 写成 $q=p^e\le k,\ e\ge1$ 的贡献之和，每层的贡献为

$$
\max\left(0,\left\lfloor\frac{a+k}q\right\rfloor-\left\lfloor\frac aq\right\rfloor-1\right).
$$

这正是该层除去首次命中后的倍数个数。递推每加入一项，仅在它是 $q$ 的倍数且前面已有至少 $q$ 项时对该层加一。两区间每层个数至多差一。若 $q\mid k$ 则个数固定，若 $q\mid d$ 则两区间平移对齐，若 $q\mid X$ 则反序对齐。三者中任一条件都消去该层的差。对同一素数，消掉的层数至少是 $v_p(\gcd(L,\operatorname{lcm}(k,d,X)))$。余下层数控制 $|v_p(c(m,k))-v_p(c(n,k))|=v_p(AB)$。

因此，若 $L\mid\operatorname{lcm}(k,d,X)$，则 $A=B=1$，排除相等。不同素数可以分别由三个变量中的不同变量消去。若 $T>1$，不能反推有解。

## 2. 两列余项的可逆性及高度

沿用[正向](erdos677-diagonal.md)和[反向](erdos677-reflect.md)的 $f_j,E_j,F_j$，其中 $E_0=B-A$。系数取 §1 的约分值。对 $d>k$，[State](../LeanSmallProblems/Erdos677/State.lean) 的 collision_iff 给出

$$
\boxed{M(m,k)=M(n,k)\iff E_k=0\iff F_k=0.}
$$

$d=k$ 已由原有边界定理排除。证明逆向时，先对恒等成立的系数对 $(P(n,k),P(m,k))$ 使用已有的终止关系。递推显示 $(-1)^j f_j(k,-d,X)>0$（$j\le k$），交换 $d,X$ 也成立，因此可以合法消去非零乘子，恢复 §1 的乘积等式。若改用任意系数，末项为零一般只能恢复乘积等式。

**恢复全部递推项。** 给定方向和 $0\le j<k$，从同一列的第 $j,j+1$ 项反推，直至第 $0,1$ 项。中间除数 $(k^2-i^2)(d^2-i^2)$ 或 $(k^2-i^2)(X^2-i^2)$ 对 $1\le i<k$ 为正，初两项唯一确定系数。recover_pair 证明单射性。也可跨方向选两项。写

$$
E_i=B u_1-A u_2,\quad F_j=B v_1-A v_2,\qquad
\Delta_{ij}(d,X)=u_1 v_2-u_2 v_1
$$

其中 $u=(f_i(k,d,X),f_i(k,-d,X))$，$v=(f_j(k,X,d),(-1)^k f_j(k,-X,d))$。[Minor](../LeanSmallProblems/Erdos677/Minor.lean) 的 recover 给出显式逆公式

$$
 A=(v_1 E_i-u_1 F_j)/\Delta_{ij},\qquad B=(v_2 E_i-u_2 F_j)/\Delta_{ij}
$$

只要 $\Delta_{ij}\ne0$。特别地

$$
\Delta_{11}=
\begin{cases}
2k(X^2-d^2)& k\text{ 偶},\\
2dX(k^2-1)& k\text{ 奇},
\end{cases}
$$

故 $k\ge2$ 时一对 $E_1,F_1$ 总够用。单独保存两列终值不能恢复这两个系数，因为在相等解上终值同时为零。

**高度推论。** 相等时 $E_1\ge0$，故 $(B-A)X\le(A+B)kd$。用 $(A+B)^2=(B-A)^2+4AB$ 和 (1)，对任意正因子 $r\mid B-A$ 得

$$
r^2 X^2\le(r^2+4T)(kd)^2,\qquad X^2\le(1+4T)(kd)^2. \tag{2}
$$

这里可保留 $r=\rho_0$。取 $r=1$ 已经把旧估计 $X\le2Lkd$ 中的 $L$ 降至平方根量级，而且 $T$ 会随 $k,d,X$ 进一步缩小。式 (2) 仍允许间距和高度一起增大。

## 3. 一部分格子能否识别公共系数

对格子 $z=(i,j)$ 写 $x=m+i,\ y=n+j,\ c_i^*=(-1)^{i-1}\binom{k-1}{i-1}$。把 $(c_j^*x,c_i^*y)$ 除以这两数的正最大公因数，得到有符号互素对 $(h_z,l_z)$。沿用 $U_z=\gcd(x,y)/\gcd(x,y,L)$，$W(S)=\prod_{z\in S}U_z$。

[Readout](../LeanSmallProblems/Erdos677/Readout.lean) 的 sample 先在[上一轮的整数恒等式](erdos677-lift.md)中约去公因数，才取模。相等时每格都满足 $A h_z\equiv B l_z\pmod{U_z}$。用两对数各自互素和不同格子的 $U_z$ 两两互素，对任意整数 $v,w$ 有

$$
\boxed{\gcd(W(S),|vB-wA|)=
\prod_{z\in S}\gcd(U_z,|v h_z-w l_z|).} \tag{3}
$$

这允许任意格子子集，不要求共线。取 §2 中任一步、任一方向的系数向量即得 step_gcd。即使某项恰好为零，等式仍成立。式 (3) 精确保留与所选格集有关的公因数，不能据此丢掉余项中和 $W(S)$ 互素的部分。

**未知是否相等时的唯一性。** 任取两对正互素候选 $(A,B),(C,D)$，各自前者小于后者，$AB,CD\le T$。如果两对都满足 $S$ 上的全部格子同余，则 $W(S)\mid CB-DA$。由 $C^2< T,\ B\le T$ 及对称关系，若

$$
W(S)^2\ge T^3, \tag{4}
$$

则 $CB,DA<W(S)$，两积相等，约分后系数对完全相同。没有假设候选存在。找不到候选即可排除原等式，找到唯一候选仍要核对 §1 或 §2。

[Row](../LeanSmallProblems/Erdos677/Row.lean) 证明，若 $M(m,k)\mid M(n,k)$，第 $i$ 行满足

$$
W(\text{第 }i\text{ 行})=\frac{m+i}{\gcd(m+i,L)}.
$$

因此 $(m+1)^2\ge L^2T^3$ 时，在假想相等解上任何单独一行都能唯一识别公共系数。另一个唯一性结论是固定 $k,d$ 和系数比之后，至多一个起点满足乘积等式，因为 $\prod_{i=1}^k(1+d/(n+i))$ 严格递减。特别地每个 $n\bmod L_{k-1}$ 的余数类至多有一个相等解。未做余数枚举。

## 4. 同时消去系数、起点和间距

用 $\rho_\delta,\sigma_\nu$ 表示[正向](erdos677-diagonal.md)与[反向](erdos677-reflect.md)窗口的约化商，保持原商 $R_\delta=\rho_\delta\gcd(G_\delta,L)$ 的区分。若 $d>k$ 且相等，则对 $|\delta|,|\nu|\le k$，$i\ge|\delta|,\ j\ge|\nu|$，Minor.cross_dvd 给出

$$
\gcd(\rho_\delta,\sigma_\nu)\mid\Delta_{ij}(-\delta,-\nu).
$$

证明中令左侧为 $q$。两列的整除关系给出 $q\mid E_i,F_j$。用 §2 的交叉乘法可知 $q\mid A\Delta_{ij},B\Delta_{ij}$，进而 $q\mid\Delta_{ij}$。又 $q\mid d+\delta,X+\nu$，故能将两参数替换成负偏移。右侧只涉及长度、偏移和步数。这个整除结论无须除以行列式，行列式为零时没有限制力。例如两偏移均为 $\pm1$ 且 $i=j=1$ 时，奇数长度得到 $2(k^2-1)$，偶数长度得到零。

**交点给出更强结论。** [Directions](../LeanSmallProblems/Erdos677/Directions.lean) 完全不假设区间相等。设 $x,y$ 是同一格的两成员。取 $D=|a x+b y|,\ S=|c x+e y|$，两个左窗口都含 $y$，约化商分别为 $D/\gcd(D,M_1),S/\gcd(S,M_2)$，其中 $M_1,M_2$ 为窗口最小公倍数。若 $q$ 同时整除这两个商，则

$$
q\mid ae-bc.
$$

事实上，记 $g=\gcd(x,y)$。两个窗口的共同因子都被 $g$ 整除，故 $gq$ 整除两个线性式。消元后 $gq$ 同时整除 $(ae-bc)x,(ae-bc)y$，约掉 $g$ 即得。取方向 $(1,-1),(1,1)$，只要两条线交于实际格子，两商最大公因数就整除 $2$。这比上一段奇数长度的邻项界更强。

设 $S_1,S_2$ 是任意两组正反偏移，要求每个跨组组合都满足

$$
|\delta|+|\nu|<k,\qquad k+1+\delta+\nu\equiv0\pmod 2.
$$

这保证交点两下标 $(k+1+\nu\pm\delta)/2$ 均为 $1,\ldots,k$ 内的整数。任一素数幂若整除一组商的最小公倍数，必在其中一项出现。因此 families 给出

$$
\boxed{\gcd\left(\operatorname{lcm}_{\delta\in S_1}\rho_\delta,
                  \operatorname{lcm}_{\nu\in S_2}\sigma_\nu\right)\mid 2.}
$$

特别地 $k\ge3$ 为奇数时可以两组都取 $\{-1,1\}$。一般情形可按奇偶分组，两个半宽之和须小于 $k$。这只限制跨组重复，组内仍要保留各条线的整除关系。

## 5. 边界与后续

以上六个模块均经 Lean 核验，未依赖主猜想。尚未从 (1) 至 (4) 推出所有候选矛盾。例如没有证明每个余数类唯一可能的起点都不满足终值条件，也没有证明格子同余必在不同区域给出互相矛盾的系数。下一步可用 (3) 检查两片不相交区域对同一对系数的要求，同时把 §4 的两组最小公倍数放入带宽估计。若偏移奇偶不合，不能套用交点结论。
