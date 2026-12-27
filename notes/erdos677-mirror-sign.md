# Erdős 677 的有符号行列、镜像和正反窗口

假设 $k\ge2,\ m\ge n+k,\ n\ge0$，两段最小公倍数相等。写
$$
 H=\log m,\quad L=\operatorname{lcm}(1,\ldots,k),\quad
 P(x)=\prod_{i=1}^k(x+i),\qquad
 F(x,y)=A P(x)-B P(y).
$$
用[周期系数](erdos677-state.md)取互素的 $1\le A<B\le L$，有 $F(m,n)=0$。考虑四族正整数
$$
 x_i=m+i,\quad y_j=n+j,\quad
 D_\delta=m-n+\delta,\quad S_\nu=m+n+k+1+\nu,
 \qquad 1\le i,j\le k,\quad |\delta|,|\nu|<k .
$$
每个格 $z=(i,j)$ 对应 $i,j,\delta=i-j,\nu=i+j-k-1$ 四条线。记 $U_z=\gcd(x_i,y_j)/\gcd(x_i,y_j,L)$。以下为纸笔推导，使用[全表平方和](erdos677-energy.md)。

## 1. 统一高度公式

对任意整数指数 $a_i,b_j,c_\delta,e_\nu$，包括负数，令
$$
 R=\prod_i x_i^{a_i}\prod_j y_j^{b_j}\prod_\delta D_\delta^{c_\delta}\prod_\nu S_\nu^{e_\nu},
 \qquad T=\sum|a_i|+\sum|b_j|+\sum|c_\delta|+\sum|e_\nu|.
$$
若 $R=N/Q>0$ 为既约比，定义 $\mathcal H(R)=\log(NQ)$。有
$$
 \boxed{\begin{aligned}
 \mathcal H(R)/H={}&\frac1k\sum_{i,j}|a_i+b_j+c_{i-j}+e_{i+j-k-1}|\\
 &+\frac1k\sum_{|\delta|<k}|\delta|(|c_\delta|+|e_\delta|)
 +O\left((1/k+k/\sqrt H)T\right).
 \end{aligned}}                                                     \tag{1}
$$
误差常数绝对，指数大小与支撑无需预先固定。若仅使用行列，可删去误差中的 $1/k$。§7 的 (10) 按实际交数修正主项后，对四族都可删去这个误差，且只需单向整除。当 $H\le k^2$，因四族各项至多 $5m$、主项至多 $T$，直接有 (1)。下文考虑 $H\ge k^2$。

对 $k\ge100$，在 $\sum_i a_i=0$ 下，两个主项之和 $\gg T$。特别地，沿 $k\to\infty,\ H/k^2\to\infty$ 的任何假想碰撞序列，对充分大的 $k$，所有比值
$$
 \frac{x_i}{x_{k+1-i}},\quad \frac{y_i}{y_{k+1-i}}\quad (2i<k+1),
 \qquad
 \frac{D_t}{D_{-t}},\quad \frac{S_t}{S_{-t}}\quad (1\le t<k)
$$
同时乘法独立，任何非平凡整数幂乘积的 $\mathcal H$ 至少为指数绝对值和乘以 $H$ 的一个绝对正常数倍。这不要求每格都含素数，不要求某一给定的大素数幂存在。

系数条件有实际作用。若所有 $a_i=1,\ b_j=-1,\ c=e=0$，则 $\mathcal H(R)=\log(AB)=O(k)$，主项为零。

## 2. 格外有理交点的统一估计

设 $s$ 个互异的点 $(\alpha,\beta)$ 坐标的既约分子分母绝对值至多 $k^{C_0}$，且每点若在 $F=0$ 上则光滑。取 $1\le s\le C_0 k^2$。对每个点给定 $1\le d\le k^{C_0}$，使 $d\alpha,d\beta$ 为整数，定义
$$
 q_{\alpha\beta}=\gcd(d(m-\alpha),d(n-\beta)).
$$
假设均非大点 $(m,n)$。隐常数可依赖固定的 $C_0$。有
$$
 \sum_{\alpha,\beta}\log q_{\alpha\beta}
 \le sH/k+O\left(k\sqrt{sH\log(2k)}+sk\log(2k)\right).              \tag{2}
$$
若所有坐标在 $\tfrac12\mathbb Z$ 内，绝对值 $\le 2k$，且 $d=2$，则在 $H\ge k^2$ 时改善为
$$
 \boxed{\displaystyle
 \sum_{\alpha,\beta}\log q_{\alpha\beta}\le sH/k+O(k\sqrt{sH}) .}    \tag{3}
$$

**一般坐标。** 在每点写 $x=\alpha+u/d,\ y=\beta+v/d$。$f(u,v)=d^k F(x,y)$ 有整系数，系数绝对值至多 $\exp(O(k\log(2k)))$。若点在曲线外，$q_{\alpha\beta}$ 整除非零的 $f(0,0)$。在曲线上取两线性系数的正最大公因数 $g$，由光滑性非零。$f(gu,gv)/g^2$ 有整系数且线性部分本原。依[交数预算 §1](erdos677-extra-rows.md) 取整可逆基变换，局部参数级数第 $h\ge1$ 项大小至多 $\exp(O(kh\log(2k)))$，因为新的 $j\ge2$ 次齐次部分一范数至多 $\exp(O(kj\log(2k)))$。

对全部点使用[交数预算 §2](erdos677-extra-rows.md) 的同一非零分块式 $G$，$\deg G\le D,\ \deg_yG<k,\ G(m,n)=0$，系数上界 $B_*$ 满足 $\log B_*\le H/k+O(H/D+1)$。这里用该节取式部分，对任意 $D\ge1$ 成立。把 $G(\alpha+gu/d,\beta+gv/d)$ 整体乘以 $d^D(k!)^{\lfloor D/k\rfloor+2}$ 即可清分母。每项至多 $D/k+2$ 个二项式因子，拆成至多 $D$ 个一次因子后，未代入 $g$ 的系数一范数至多 $B_*\exp(O((D+k)\log(2k)))$。若交数为 $r$，代入整系数分支后首个非零系数的对数至多
$$
 \log B_*+O((D+k+kr)\log(2k)).
$$
确实只用到至多 $r$ 次项，代入 $g$ 只多出 $\exp(O(kr\log(2k)))$，有序分拆至多 $2^{O(r)}$。[有限截断](erdos677-first-coefficient.md)给出 $q_{\alpha\beta}/\gcd(q_{\alpha\beta},g)$ 整除该首项。因 $F$ 绝对不可约，$\sum r\le kD$。合并各点并取 $D=\lceil\sqrt{sH/\log(2k)}/k\rceil$ 时，若此取整前小于一，则对所有点直接用 $\log q_{\alpha\beta}\le H+O(\log(2k))$。否则得到 (2)。

**半整数坐标。** 改用 $x=\alpha+Lu,\ y=\beta+Lv$，并取
$$
 f(u,v)=4^k\left(A\binom{k+\alpha+Lu}{k}-B\binom{k+\beta+Lv}{k}\right).
$$
对 $0\le b\le k$，$4^k\binom{k+\alpha}{b}$ 是大小 $\exp(O(k))$ 的整数。分母方面，任一奇素数幂在公差二的分子积中命中至少 $\lfloor b/p^j\rfloor$ 次，因而约去 $b!$ 的奇部，二次幂由 $b+\nu_2(b!)\le2k$ 控制。大小用 $(4k)^b/b!\le\exp(4k)$。由 Vandermonde 及 $\binom{Lu}h\in\mathbb Z[u]$，得 $f$ 整系数且第 $h$ 次齐次部分一范数至多 $\exp(O(k(h+1)))$。

若点在曲线外，在大点坐标 $u=(m-\alpha)/L,\ v=(n-\beta)/L$ 代入，得 $q_{\alpha\beta}/\gcd(q_{\alpha\beta},2L)$ 整除 $f(0,0)$，所以 $\log q_{\alpha\beta}\ll k$。若在曲线上，同样用线性部分的公因数 $g\le\exp(O(k))$ 缩放，此时统一分母为 $2Lg$。对 $G$ 只需整体乘 $4^{k(\lfloor D/k\rfloor+2)}$ 就得到整系数式。所引分块估计将首项对数控制在 $\log B_*+O(D+k+kr)$。故合计上界为
$$
 sH/k+O(sH/D+sk+k^2D).
$$
取 $D=\lceil\sqrt{sH}/k\rceil$ 即得 (3)。两种证明都只需大点满足小系数乘积等式。


## 3. 每条窗口剩余因子的重复量

记任一线 $l$ 所对应的数为 $N_l$，该线上的格集为 $I_l$，定义
$$
 W_l=\prod_{z\in I_l} U_z,\qquad B_l=N_l/W_l .
$$
各 $U_z$ 两两互素且逐格整除该线的数，所以 $B_l$ 是正整数。行列的 $B_l$ 都整除 $L$，因为两段最小公倍数相同。[窗口商](erdos677-diagonal.md) 中 $B_l$ 对应含低层修正的版本。对于每条正反窗口 $l$，将证明
$$
 \begin{aligned}
 &\sum_{\substack{l'\ne l\\l'\text{ 为窗口}}}\log\gcd(B_l,B_{l'})
   +\sum_z\log\gcd(B_l,U_z)\ll E,\\
 &\text{对任意一条线 }l_0,\qquad
 \sum_{l\text{ 为窗口}}\sum_{z\in I_{l_0}}\log\gcd(B_l,U_z)\ll E,
 \qquad E=k^2+H/k+k\sqrt H .
 \end{aligned}                                                     \tag{4}
$$

### 3.1 两个窗口之间

平行的不同窗口的公因数至多 $2k$。考虑 $D_\delta,S_\nu$，取
$$
 i=(k+1+\delta+\nu)/2,\qquad j=(k+1-\delta+\nu)/2 .
$$
则 $\gcd(D_\delta,S_\nu)\mid\gcd(2x_i,2y_j)$，其中延用 $x_i=m+i,\ y_j=n+j$ 到半整数下标。

若交点在实际网格，$U_{ij}$ 同时整除两个 $W_l$，故 $\gcd(B_l,B_{l'})\mid2L$。若 $i,j$ 是整数但点在网格外，则 $F(-i,-j)\ne0$。因为 $|2i-k-1|+|2j-k-1|=2\max(|\delta|,|\nu|)\le2(k-1)$，至少有一个下标在区间内，若乘积式成立则另一个也须在内。对所有 $F(-i,-j)\ne0$ 的点，由 §2 半整数证明的曲线外估计得 $\log\gcd(B_l,B_{l'})\ll k$。

**半整数例外每个窗口至多一个。** 写 $K(u)=|P(-u)|$。对 $i,j\in\tfrac12+\mathbb Z$，若 $F(-i,-j)=0$，要求 $K(i)/K(j)=B/A>1$。固定 $i-j=\delta$，当 $\delta=0$ 显然不可能。沿 $(i,j)\mapsto(i+1,j+1)$，比值增大的充要条件为
$$
 i^2(j-k)^2-j^2(i-k)^2=k(j-i)\big(2ij-k(i+j)\big)>0 .
$$
这是因为 $K(i+1)/K(i)=|i/(i-k)|$。最后一个括号等于 $((i+j-k)^2-k^2-\delta^2)/2<0$，由 $2\le i+j\le2k$ 得到。于是全程严格单调。固定 $\nu$ 时，以 $k+1-j$ 代替 $j$，同理。例外点光滑，因为在半整数 $u$ 上，$P'(-u)/P(-u)=\sum_{\ell=1}^k(\ell-u)^{-1}$ 只有在 $u=(k+1)/2$ 才可能为零。以 $u$ 为中心配对后，多出的一侧同号，两偏导同时为零将使 $K(i)=K(j)$。由 (3) 的单点情形，每个例外至多贡献 $H/k+O(k\sqrt H)$。

### 3.2 窗口与格上的共同因子

对固定窗口 $l$ 和 $z\notin I_l$，$\gcd(B_l,U_z)$ 整除两个平行偏移的非零差，因而整除 $L_{2k}$。各 $U_z$ 两两互素，所以固定 $l$ 时这些贡献合计 $O(k)$，再对所有窗口相加只需 $O(k^2)$。

考虑 $z=(i,j)\in I_l$。写 $c_i^*=(-1)^{i-1}\binom{k-1}{i-1}$，$\epsilon=-1$ 表示差窗口，$\epsilon=1$ 表示和窗口。由[整系数局部坐标](erdos677-extra-rows.md)得
$$
 \gcd(B_l,U_z)\mid L\big(A c_j^*+\epsilon B c_i^*\big).             \tag{5}
$$
具体地，取 $p\mid U_z$，记 $l_p=\nu_p(L)$，$b=\nu_p(\gcd(x_i,y_j))>l_p$，$h=\nu_p(N_l)\ge b$。有
$\nu_p(U_z)=b-l_p,\ \nu_p(B_l)=h-b+l_p$，因为 $W_l$ 其余因子都与 $U_z$ 互素。取 $u=x_i/L,\ v=y_j/L$，最小赋值为 $b-l_p$。所引局部式的线性部分为 $A c_j^*u-B c_i^*v$（允许整体改变符号），其赋值至少 $2(b-l_p)$。又 $\nu_p(u+\epsilon v)=h-l_p$。将 $v$ 换成 $-\epsilon u$，或将 $u$ 换成 $-\epsilon v$，选保留赋值较小的变量，得
$$
 \nu_p(A c_j^*+\epsilon B c_i^*)\ge\min(b-l_p,h-b).
$$
故 (5) 成立。

若 (5) 右端非零，对数贡献 $O(k)$。若为零，则 $|P'(-i)|/|P'(-j)|=B/A$。记 $T_i=(i-1)!(k-i)!$，有 $T_i=T_{k+1-i}$，且相邻之比 $i/(k-i)$ 严格递增。因此在每一行或列至多有两个这样的格，在每条差或和线上至多一个，理由为固定非零下标差时 $T_i/T_j$ 严格单调，零差时比值为一，和线可通过反射化为差线。每个例外由[平方和](erdos677-energy.md)的单格上界至多贡献 $H/k+O(k\sqrt H)$。固定一条窗口只有 $k$ 个可能入射格，固定一条线 $l_0$ 也只有 $k$ 格且每格只入射两条窗口，得到 (4)。


## 4. 四族指数共同约分

各条线指数统记 $w_l$，每格总指数记 $f_z=\sum_{l:z\in I_l}w_l$。精确分解为
$$
 R=\prod_z U_z^{f_z}\prod_l B_l^{w_l}.
$$
行列的 $B_l$ 总共至多改变 $\mathcal H$ 达 $O(kT)$。其余因子先不彼此约分。对任意一组正整数 $M_a$ 和有符号整数指数 $v_a$，约分使 $\sum_a|v_a|\log M_a$ 降低的量至多
$$
 2\sum_{a<b}(|v_a|+|v_b|)\log\gcd(M_a,M_b).
$$
这是对每个素数将正负两侧总赋值的较小者用全部跨侧两两最小值之和控制。因各 $U_z$ 互素，用 (4) 和 $|f_z|\le\sum_{l:z\in I_l}|w_l|$ 即得
$$
 \mathcal H(R)=\sum_l |w_l|\log N_l-
 \sum_z C_z\log U_z+O(ET),
 \qquad C_z=\sum_{l:z\in I_l}|w_l|-|f_z|\ge0 .                       \tag{6}
$$

**每个格保留多少抵消。** 有 $C_z\le 2\sum_{l<l':z\in I_l\cap I_{l'}}\min(|w_l|,|w_{l'}|)$。每格只有六对线，不同线至多相交一次，所以
$$
 \sum_z C_z^2\le24\sum_{l<l'}|w_lw_{l'}|\le12T^2 .
$$
这一步很关键。若对四族单独估计，每条线可有 $k$ 个格，误差多出 $\sqrt k$。现在对抵消量使用[全表平方和](erdos677-energy.md)，得到
$$
 \sum_z C_z\log U_z=(H/k)\sum_z C_z+O(k\sqrt H\,T).
$$

还需 $\log N_l=H+O(k)$。从 $P(m)/P(n)=B/A\le4^k$ 得 $m\le4(n+k)$，当 $m>8k$ 时 $n>m/8$。另由
$1+1/L\le B/A\le(1+(m-n)/(n+1))^k$ 得 $m-n\ge(n+1)/(2kL)$。若 $m>32 k^2 L$，则 $D_\delta\ge m/(32kL)$。其余情形 $H=O(k)$，直接用所有线数均为正且至多 $5m$。把这些估计代入 (6)，按行列各含 $k$ 格、窗口各含 $k-|\delta|$ 格求和即得 (1)。若只取行列，约分误差只有 $O(kT)$，故无 $1/k$ 项。

### 主项为何强制独立

把 (1) 的两个主项之和记作 $J$，且 $\sum_i a_i=0$。下面给出绝对常数的 $T\ll J$。取 $\eta=1/100$，设 $k\ge100$。正反窗口中 $|\delta|\ge\eta k$ 的指数绝对值之和至多 $J/\eta$。删去它们后留下窄带，第一主项至多增大 $J/\eta$。记新格上绝对值平均和（仍除以 $k$）为 $J_1\le(1+1/\eta)J$。

写 $T_1=\sum|a_i|+\sum|b_j|$。由 $\sum a_i=0$，有 $k^{-1}\sum_{ij}|a_i+b_j|\ge\sum_j|b_j|$，三角不等式又给出其至少是 $\sum_i|a_i|-\sum_j|b_j|$，故至少为 $T_1/3$。窄带在每一行和列上各至多覆盖 $4\eta k+2$ 个位置，故带外已保证 $J_1\ge (1/3-4\eta-2/k)T_1$。再去掉行列项后，剩余格上绝对值平均和至多 $J_1+T_1$。每条窄带内的窗口至少有 $k-\eta k-(2\eta k+1)$ 个位置没有另一窄带的窗口经过，故可控制所有余下窗口指数。这样得到 $T\ll J$。

因此在 $k\to\infty,\ H/k^2\to\infty$ 下，满足这一归一化的每组指数同时有 $\mathcal H(R)\gg HT$，给出 §1 的独立性。更一般地对任意指数，把 $a_i$ 的平均数从所有 $a_i$ 中减去并加到 $b_j$，不改变 $J$，由此可控制偏离整表乘积关系的部分。

## 5. 用镜像比做小量时的障碍

现在专看平衡的行、列幂积，即 $c=e=0,\ \sum a_i=\sum b_j=0$，两向指数均不全为零。镜像符号是其中一种选择。写 $d_a=\sum|a_i|/2,\ d_b=\sum|b_j|/2$，设 $r$ 为最小的正整数使
$$
 A_r=\sum_i a_i i^r,\qquad B_r=\sum_j b_j j^r
$$
至少一个非零。由 Vandermonde 可逆有 $1\le r\le k-1$。沿 $k\to\infty,\ H/k^2\to\infty$ 的假想碰撞序列，统一有
$$
 \boxed{ \log\max(N,Q)\ge (2-o(1))rH. }                             \tag{7}
$$
在 $d_a+d_b=O(r)$ 时，还能证明
$$
 \boxed{ \log|R-1|=-(1+o(1))rH. }                                  \tag{8}
$$
因而把两侧分别消去低阶矩得到的高阶近似，与既约分母的最小间隙 $1/Q$ 比较，在 (8) 的范围相差约一倍指数，无法直接形成矛盾。

**消去多少矩要付多少次数。** 由 Newton 恒等式，$d_a,d_b\ge r$。例如偏移中按 $a_i$ 正负部分各重复得到两个大小 $d_a$ 的多重集。若前 $d_a$ 项幂和相同则两集合相同，矛盾。再用
$$
 r^2\ll k\log(2d_a).
$$
事实上 $f(z)=\sum_i a_i z^i$ 在 $z=1$ 至少 $r$ 重。由 Jensen 圆平均公式（也可对一次因子逐个积分），非零整系数多项式的 $\log|f|$ 在单位圆上的平均非负。恒有 $|f|\le2d_a$。在 $|\theta|\le r/(2ek)$ 上，逐项用指数函数的实参数 Taylor 余项，得
$|f(e^{\mathrm i\theta})|\le 2d_a(k|\theta|)^r/r!\le2d_a 2^{-r}$。代入平均即得。

若 $\max(d_a,d_b)>3r$，均匀主项 $\sum|a_i+b_j|/k\ge2\max(d_a,d_b)$，用 (1) 即得 (7)。否则 $r=O(\sqrt{k\log(2k)})$，非零列的数量至多 $2d_b$，所有交叉抵消只使主项从 $2(d_a+d_b)$ 至多下降 $8d_a d_b/k=o(r)$，再用 (1) 即得 (7)。普遍有 $\log\max(N,Q)\ge\mathcal H(R)/2$。

**实际首项不会被另一方向抵消。** 令 $\xi=(B/A)^{1/k}$。在所取高度下 $\deg \xi=k$，由[格集质量 §1](erdos677-joint-mass.md)的分数次幂余项论证。又 $m/n=\xi+O(k/m)$，因为夹住两段几何平均有 $|n-\xi^{-1}m|\le k$ 且 $\xi\le4$。于是
$$
 \log R=\frac{(-1)^{r-1}}{r m^r}(A_r+\xi^r B_r)
       +O\left(m^{-r-1}\exp(O(r\log(2k)))\right)
$$
在 $d_a+d_b=O(r)$ 时一致成立。$A_r+\xi^r B_r$ 非零，用 $A Z^k-B$ 与 $A_r+Z^r B_r$ 的整数结式，保留首项系数 $A^{\deg(A_r+Z^r B_r)}$，其余共轭处绝对值至多 $\exp(O(r\log(2k)))$，得实根处绝对值至少 $\exp(-O(kr\log(2k)))$。因 $r=O(\sqrt{k\log(2k)})$，这个损失是 $o(H)$，远小于多出的一次 $m^{-1}$。故 (8) 成立，且 $\log Q=\mathcal H(R)/2+o(1)$。此估计不排除利用更精细的分子整除或其他独立方程。

本页的高度公式给出许多方向共享的必要条件，尤其排除上述高处范围内有非平凡镜像乘法关系的候选。它未给出所有三行候选都必须具有此关系的理由，也未排除所有首例。未枚举，尚未形式化。

## 6. 曲线上任意小半整数光滑点也分到一格的质量

在本节和下节只要 $M_m\mid M_n$ 即可。仍可取 $1\le A<B\le L$，使得 $F(m,n)=0$，并使用[全表平方和](erdos677-energy.md)。对
$$
 o=(\alpha,\beta)\in(\tfrac12\mathbb Z)^2,\quad
 |\alpha|,|\beta|\le 2k,\quad F(o)=0,\quad \nabla F(o)\ne0,\quad o\ne(m,n),
 \qquad q_o=\gcd(2m-2\alpha,2n-2\beta)
$$
有
$$
 \boxed{\displaystyle \log q_o=H/k+O(k\sqrt H).}                    \tag{9}
$$
这包括未落在任何一个原格的点。上侧由 (3) 的单点情形得到，$H<k^2$ 时用 $\log q_o\le H+O(1)$。下侧只需处理 $H\ge C k^4$，否则由 $q_o\ge1$ 即得。以下 $C$ 为充分大的绝对常数。

**沿一个分支指定主部。** 记 $B_j(X)=\binom{k+X}j$。必要时对调两个坐标以及相应的数据，使
$$
 f(u,v)=4^k\big(A B_k(\alpha+Lu)-B B_k(\beta+Lv)\big),\qquad
 g=f_u(0,0)\ne0 .
$$
对调时下文的 $m,n$ 指换序后的两个坐标，$H$ 始终为较大者的对数。由 §2，$f$ 有整系数，$|g|\le\exp(O(k))$。将 $f(gU,g^2t)$ 除以 $g^2$，整系数式的一次项为 $U+f_v(0,0)t$。由[交数预算 §1](erdos677-extra-rows.md) 的同一幂级数估计，有唯一的 $U(t)\in t\mathbb Z[[t]]$ 使该式消失，且 $|[t^h]U|\le\exp(O(kh))$。这里各 $h\ge2$ 次齐次部分范数为 $\exp(O(kh))$，将一次项换成新变量仍然如此。

置 $Q_0=Lg^2,\ t=(Y-\beta)/Q_0,\ \chi(t)=\alpha+LgU(t)$，构造
$$
 K(X,t)=4^{2k}L\,\frac{B_k(X)-B_k(\chi(t))}{X-\chi(t)}
       =\sum_{j=0}^{k-1} K_j(t)B_j(X).
$$
有 $K_j\in\mathbb Z[[t]]$，$|[t^h]K_j|\le\exp(O(k(h+1)))$，且 $K_{k-1}=4^{2k}L/k$。为此，用 Vandermonde 将商展开为
$$
 \sum_{a=1}^k \frac1a \binom{k+\chi(t)}{k-a}
    \sum_{j=0}^{a-1} B_j(X)\binom{-1-k-\chi(t)}{a-1-j}.
$$
每个含 $\chi(t)$ 的二项式乘 $4^k$ 后，先视作 $gU(t)$ 的多项式，按 §2 有整系数，第 $b$ 次系数绝对值 $\le \exp(O(k(b+1)))$。再合成级数时只需 $b\le h$，有序分拆数至多 $2^h$。余下的 $a$ 整除 $L$。

取充分小的绝对常数 $c>0$，再放大 $C$，令
$$
 s=\lfloor c\sqrt H\rfloor\ge2k^2,\qquad r=\lfloor s/k\rfloor-k .
$$
选择不全为零的整数 $b_v$，使
$$
 \mathcal R(X,Y)=\left[K(X,t)\sum_{v=1}^{s} b_vt^{-v}\right]_{<0}
           =\sum_{w=r+1}^s\sum_{j=0}^{k-1} c_{wj} B_j(X)t^{-w}.
$$
方括号表示仅取负次项。要消掉 $1\le w\le r$ 的各系数，共 $kr\le s-k^2$ 个整数线性条件。每个输入限于 $0,\ldots,b_*$，输出各坐标绝对值至多 $s b_* \exp(O(ks))$。取 $\log b_*\asymp 1+s^2/k$，常数充分大，则输入数严格多于输出数，取差即可，且
$$
 \log(2+\max|c_{wj}|)\ll ks+s^2/k .
$$
由 $K_{k-1}$ 为非零常数，$\mathcal R$ 非零。

**大点非零。** 令 $G=(2Y-2\beta)^s\mathcal R$，则 $\deg_X G<k,\ \deg G\le s+k$。在任一原格代入 $X=-i+Lu,\ Y=-j+Lv$，所得多项式为整系数，第 $h$ 次齐次部分一范数 $\le\exp(O(ks+s^2/k+kh))$。这里分母已清，出现的因子是 $(2Q_0)^w(2Y-2\beta)^{s-w}$，常数的代价至多 $\exp(O(ks))$，每次引入变量再乘 $L$。若 $G(m,n)=0$，则按[交数预算 §1](erdos677-extra-rows.md) 的整系数参数和首项整除，在各原格有
$$
 \log U_z\ll ks+s^2/k+k r_z,\qquad \sum_z r_z\le k(s+k),
$$
其中 $r_z$ 为 $G,F$ 的交数。后一式用 $F$ 绝对不可约且 $\deg_X G<k$。这迫使
$$
 kH-O(k\log(2k))\le \sum_z\log U_z\ll k^3s+k s^2,
$$
与 $s\le c\sqrt H,\ H\ge Ck^4$ 矛盾。故 $\mathcal R(m,n)\ne0$。

**主部的实际分母。** 在素数 $p$ 处，写 $t_*=(n-\beta)/Q_0$。若 $\nu_p(t_*)\le0$，则 $\mathcal R(m,n)$ 为 $p$ 进整数。若 $\nu_p(t_*)>0$，上述整系数级数收敛，且
$$
 (m-\chi(t_*))K(m,t_*)=0
$$
由 $F(m,n)=F(\chi(t_*),n)=0$ 得到。若 $m\ne\chi(t_*)$，主部的值是余下非负次项之和的相反数，仍为 $p$ 进整数。若 $m=\chi(t_*)$，则 $m-\alpha=LgU(t_*)$ 和 $n-\beta=Q_0t_*$ 的赋值都至少为 $\nu_p(t_*)$。此时 $\nu_p(q_o)\ge\nu_p(t_*)$，故无论哪个素数，$\mathcal R(m,n)$ 的既约分母都整除 $q_o^s$。

在实数处，由 §4 两个坐标都与 $\exp(H)$ 同阶，$\log |t_*|\ge H-O(k)$。故
$$
 -s\log q_o
 \le\log|\mathcal R(m,n)|
 \le k(H+O(1))-(r+1)(H-O(k))+O(ks+s^2/k)
 \le -sH/k+O(kH).
$$
除以 $s$ 即得 (9)。这一构造沿用[平方和下侧](erdos677-energy.md)的主部思想，但只需光滑点的一个局部分支。差商 $K$ 在同一投影上自动消去其余分支。

## 7. 按曲线交数计算全部有符号高度

令 $l$ 遍历 §1 的四族直线，$\lambda_l(X,Y)$ 为对应的仿射式，$N_l=\lambda_l(m,n)$，$w_l$ 为其有符号指数。令 $\mathcal Z$ 是这些直线与 $F=0$ 的所有互异复交点的集合，$r_{ol}$ 是将 $F$ 限制到 $l$ 后在 $o$ 的零点重数，非入射处取零。每条线的限制式都恰为 $k$ 次，因为 $A<B$，故 $\sum_o r_{ol}=k$。有
$$
 \boxed{\displaystyle
 \frac{\mathcal H(R)}H
 =\frac1k\sum_{o\in\mathcal Z}\left|\sum_l r_{ol} w_l\right|
    +O\left(\frac{k}{\sqrt H}T\right).}                            \tag{10}
$$
相较 (1)，(10) 把切线格和格外共享点都按实际重数计入主项，消去了误差中的 $1/k$。它对任意高度、任意指数同时成立。若 $H\le k^2$，由左右主项均为 $O(T)$ 即可，以下设 $H>k^2$。

### 7.1 共享点的类型

称至少落在两条线上的 $o\in\mathcal Z$ 为共享点，集合记为 $\mathcal S$。在任一行或列上，所交的 $k$ 个点恰是原格，重数均为一。由 §3.1，其余共享点恰为曲线上的格外正反窗口交点 $(-i,-j)$，$i,j\in\tfrac12+\mathbb Z$，每条窗口至多一个。它们与原格都光滑且坐标绝对值至多 $2k$。

原格上的窗口交数至多二。将和线通过反射 $Y\mapsto-k-1-Y$ 变成差线，同时将 $B$ 替为 $(-1)^kB$。若限制式一次项为零，则 $|P'(-i)|/|P'(-j)|=B/A>1$，从而 $i\ne j$。此时二次项为共同的非零导数因子乘以
$$
 \sum_{a\ne i}\frac1{a-i}-\sum_{a\ne j}\frac1{a-j}\ne0
$$
（两和均取 $1\le a\le k$），因为该和随下标严格递减。参见[窗口最高幂 §2](erdos677-position.md)。

格外共享点上两个窗口的交数都是一。令 $J(i)=P'(-i)/P(-i)=\sum_{a=1}^k(a-i)^{-1}$。对半奇整数 $i$ 和正整数 $t$，
$$
 J(i+t)-J(i)=-4k\sum_{a=0}^{t-1} f(a),\qquad
 f(a)=\frac1{(2i+2a)(2k-2i-2a)} .
$$
这里 $\nu_2(\sum_{a=0}^{t-1} f(a))=\nu_2(t)$。当 $t$ 为奇数时，每项的分子分母都是奇数。若 $t$ 为偶数，将后半与前半配对，$f(a+t/2)-f(a)$ 的分母为奇数，分子被 $2t$ 整除。故总和与前半和的两倍之差的赋值至少为 $1+\nu_2(t)$，归纳即证。于是 $J$ 在半奇整数上单射。差线为切线须 $J(i)=J(j)$，和线为切线须 $J(i)=J(k+1-j)$，二者均与 $|P(-i)|/|P(-j)|>1$ 矛盾。

### 7.2 两两互素的点因子与逐线扣除

取 $L_*=\operatorname{lcm}(1,\ldots,8k)$。对 $o=(\alpha,\beta)\in\mathcal S$，沿用 (9) 的 $q_o$。在原格取 $g_o=1$，在格外取 $g_o$ 为 §2 半整数式 $f$ 两个线性系数的正最大公因数，此处把 $L$ 换成 $L_*$。定义
$$
 E_o=\frac{q_o}{\gcd(q_o,2L_*g_o)} .
$$
所有 $g_o$ 都至多为 $\exp(O(k))$。**各 $E_o$ 两两互素。** 若 $p$ 同时整除 $E_o,E_{o'}$，则 $p^{1+\nu_p(L_*)}>8k$ 同时整除两点的两个坐标差的两倍。但至少有一个这样的差非零，绝对值至多 $8k$，矛盾。

对原格 $o=(-i,-j)$，有 $E_o=\gcd(x_i,y_j)/\gcd(x_i,y_j,L_*)$，因各 $U_z$ 互素，
$$
 \prod_{z=(i,j)} \frac{U_z}{E_{(-i,-j)}}\mid L_*/L .
$$
这里乘积按 $z=(i,j)$ 取各格的商。故由全表平方和与 (9)，
$$
 \sum_{o\text{ 为原格}}(\log E_o-H/k)^2\ll k^2H,\qquad
 |\log E_o-H/k|\ll k\sqrt H\quad(o\text{ 为格外共享点}).           \tag{11}
$$

对 $p\mid E_o$，记 $e=\nu_p(E_o)>0$。大点的坐标
$$
 u=(m-\alpha)/(L_*g_o),\qquad v=(n-\beta)/(L_*g_o)
$$
最小赋值恰为 $e$。原格用[整系数参数](erdos677-extra-rows.md)（$L$ 换成 $L_*$），格外用 §2 的 $f(g_ou,g_ov)/g_o^2$。两种情形都得到线性项本原的整系数方程。将一次项作为 $w$，再选 $t$ 使 $(w,t)$ 为整可逆基变换。此时 $\nu_p(w)\ge2e$，故 $\nu_p(t)=e$，大点落在同一整系数分支。若 $o\in l$，则沿分支
$$
 \lambda_l(X,Y)=L_*g_o\sum_{b\ge r_{ol}}d_b t^b,\quad
 d_b\in\mathbb Z,\quad 0<|d_{r_{ol}}|\le\exp(O(k)).
$$
首阶为交数，因为点光滑且所用参数是局部坐标。首项大小由 §2 的级数估计及 $r_{ol}\le2$ 得到。故 $E_o^{r_{ol}}\mid N_l$。依两两互素性可令
$$
 V_l=\frac{N_l}{\prod_{o\in\mathcal S} E_o^{r_{ol}}}\in\mathbb N_{>0}.
$$
再令 $r=r_{ol}>0$。若 $e>\nu_p(d_r)$，首项的赋值严格最低，故 $\nu_p(V_l)=\nu_p(L_*g_o d_r)$。若 $e\le\nu_p(d_r)$，直接用 $\nu_p(E_o)=e$。两种情形合并给出
$$
 \gcd(E_o,V_l)\mid L_*g_o|d_r| \quad(o\in l).
$$
若 $o\notin l$，则 $\gcd(E_o,V_l)\mid 2\lambda_l(\alpha,\beta)$，右端为非零整数，绝对值至多 $16k$。特别地对一条固定的 $l$，所有不入射点的公因数之积整除 $L_{16k}$。

不同直线 $l,l'$ 的 $\log\gcd(V_l,V_{l'})\ll k$。平行情形直接由偏移差可知。不平行时，交点 $o$ 的坐标为绝对值至多 $2k$ 的半整数（行与窗口相交时另一坐标在 $[-2k,2k]$ 内），且 $\gcd(N_l,N_{l'})\mid q_o$。若 $F(o)\ne0$，用 §2 的曲线外估计。若 $F(o)=0$，则 $o\in\mathcal S$，两数都已扣去至少一份 $E_o$，故 $\gcd(V_l,V_{l'})\mid q_o/E_o$，结论成立。

### 7.3 抵消量与主项

记 $f_o=\sum_l r_{ol} w_l,\ C_o=\sum_l r_{ol}|w_l|-|f_o|$，非共享点上 $C_o=0$。从精确分解
$$
 R=\prod_{o\in\mathcal S} E_o^{f_o}\prod_l V_l^{w_l}
$$
和 §4 的两两约分估计得到
$$
 \mathcal H(R)=\sum_l|w_l|\log N_l-\sum_{o\in\mathcal S}C_o\log E_o
               +O(k^2T).
$$
具体地，按 $|w_l|$ 加权的公因数误差对每条线至多 $O(k^2)$，因为它与其他 $O(k)$ 条线的剩余因子以及至多 $k$ 个入射点逐对仅花 $O(k)$，所有不入射点合计 $O(k)$。

对 $|f_o|$ 项，直接用 $|f_o|\le\sum_{l_0}r_{ol_0}|w_{l_0}|$。固定 $l_0$，至多 $k$ 个入射点，每点再与穿过该点的至多四条线配对，合计 $O(k^2)$。其余配对按第二条线 $l$ 合并，对所有不入射 $l$ 的点由两两互素性仅花 $O(k)$，再对全部 $O(k)$ 条线求和即得，且 $r_{ol_0}\le2$。

原格上由 §4 同一对数抵消估计和 $r_{ol}\le2$ 得 $\sum C_o^2\ll T^2$。格外共享点上因每条窗口至多经过一个这样的点，$\sum C_o\le T$。故 (11) 给出
$$
 \sum_{o\in\mathcal S} C_o\log E_o
 =\frac Hk \sum_{o\in\mathcal S} C_o+O(k\sqrt H\,T).
$$
由 $\log N_l=H+O(k)$ 及 $\sum_o r_{ol}=k$ 即得 (10)。

(10) 将几何交数和原格质量结合，说明哪些小点能让不同整因子系统性地约去。对固定 $k$ 和固定曲线，对每一组固定指数，若 $\sum_o|f_o|>0$，则在充分高处必有 $R\ne1$。仍缺少由碰撞强制某个此类关系的论证。以上均为纸笔推导，未枚举或形式化。

## 8. 主项为零的全部指数，$k\ge4$

记 $J_*=\frac1k\sum_o|f_o|$ 为 (10) 的主项。对任意实指数，$k\ge4$ 时，
$$
 \boxed{J_*=0\quad\Longleftrightarrow\quad
         a_i=u,\ b_j=-u,\ c_\delta=e_\nu=0\quad\text{对某个 }u.}   \tag{12}
$$
并且在 $\sum_i a_i=0$ 下有 $T\ll J_*$，常数绝对。因此存在绝对常数 $C$，对所有 $k\ge4,\ H\ge Ck^2$，只需单向整除，所有满足 $\sum_i a_i=0$ 的整数指数同时有 $\mathcal H(R)\gg HT$。特别地 §1 的全部镜像比此时乘法独立。

**先清除偏移较大的窗口。** 设 $J_*=0$。一条窗口若有一个不在其他直线上的曲线交点，该窗口指数必为零。偏移 $t$ 的窗口有 $k-|t|$ 个原格，其中至多一个切线格，格外至多再有一个共享点且交数为一。故 $|t|\ge3$ 必有这样的独占交点。

如 §7.1，反射列可将和线变成差线，$B$ 换成 $B'=(-1)^k B$，差线原本取 $B'=B$。同时反射两下标还可令 $t>0$。以下在 $i-j=t$ 上讨论。对 $t=2$，原格和格外共享点均有 $0<j<k-1$，由 $2\le i+j\le2k$ 及端点不可能为格外半奇整数即得。在 $F(-i,-j)$（用 $B'$）中约去对应 $k-2$ 个原格的公共因子后，剩余方程为
$$
 \frac{j(j+1)}{(k-j)(k-1-j)}=B'/A .
$$
在上述区间严格递增。切线格须为剩余方程的根，格外共享点也须为根，两者不能并存。因此 $|t|=2$ 亦必有独占交点。对 $t=1$，同理 $0<j<k$，剩余方程为 $-j/(k-j)=B'/A$。所以 $D_{\pm1}$ 与偶长的 $S_{\pm1}$ 各有独占交点。

**剩余网格方程。** 将列号反射，写 $b'_j=b_{k+1-j}$。窗口支撑只可能落在 $i+j=k+1$ 以及 $|i-j|\le h$，其中奇长取 $h=1$，偶长取 $h=0$。在这些位置之外都有 $a_i+b'_j=0$。由第 $1,k$ 列，分别控制 $h+2\le i\le k-1$ 和 $2\le i\le k-h-1$，两个区间有交且覆盖全部内行。因此内行的 $a_i$ 同取值 $u$，两端列的 $b'_j$ 均为 $-u$。交换行列同理，两端行取 $v$，内列取 $-v$。在 $i=j=1$ 与 $i=j=2$ 上都只剩窗口 $S_0$，且它不切，所以
$$
 v-u+e_0=0,\qquad u-v+e_0=0.
$$
得 $u=v,\ e_0=0$。由 $(1,k)$ 格即得 $c_0=0$，余下两个可能的窗口各看一个入射格即可。反向直接代入，证明 (12)。

**常数一致。** 从 (1) 的主项 $J$ 改成 $J_*$ 时，每条窗口至多将原先单列的两份权重分别移到切线格和格外共享点，因此 $|J-J_*|\le4T/k$。由 §4，充分大的 $k$ 在 $\sum a_i=0$ 时有 $J_*\gg T$。剩下有界多个 $k\ge4$，每个 $k$ 只有有限种交数矩阵，因为 $A,B\le L_k$。在 $\sum a_i=0,\ T=1$ 的紧集上，由 (12) 知连续函数 $J_*$ 的最小值严格为正。取有限多个下界的最小值即得绝对常数，无需枚举。

**未归一化时。** (12) 是几何主项的核，其中整数指数给出的实际数值为 $(B/A)^u$。对任意整数指数写 $s=\sum_i a_i$，令 $T^\circ$ 为行指数换成 $a_i-s/k$、列指数换成 $b_j+s/k$ 后的总绝对值。将这些归一化指数乘以 $k$ 即恢复为整数，故在同一高度范围内有
$$
 \mathcal H\big(R^k(A/B)^s\big)\gg kHT^\circ,\qquad
 \mathcal H(R)\ge cHT^\circ-\frac{|s|}k\,\mathcal H(B/A)
$$
其中 $c>0$ 为绝对常数。后一式用高度的次可加性。第二项可能很大，单凭此式尚不能处理所有未归一化的指数。引入端点赋值符号后，[去归一化的证明](erdos677-raw-sign.md) 在充分大 $k$ 和 $H\ge Ck^4$ 时解决了这一步。尚未证明任一真实碰撞都会强迫归一化后出现不允许的抵消或其他矛盾。
