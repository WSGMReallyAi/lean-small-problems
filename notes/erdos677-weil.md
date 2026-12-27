# Erdős 677 的有限域点数与秩二分支的最高幂损耗

本页将[最高幂的二次型计数](erdos677-peak-row.md)推广到任意固定次数，是纸笔证明。取 $m\ge n+k,\ n\ge0,\ k\ge2$，$M_z=\operatorname{lcm}_{1\le i\le k}(z+i)$，并令
$$
 X=2m+k+1,\qquad Y=2n+k+1,\qquad \tau_i=k+1-2i,\quad 1\le i\le k.
$$
给定常数 $d_0,C_1,L>0$，令 $F\in\mathbb Z[x,y]$ 非零，总次数不超过 $d_0$，系数绝对值至多 $k^{C_1}$，且 $F(X,Y)=0$，两段的最小公倍数相等。允许 $F$ 随 $k$ 和候选变化。若
$$
 \max_{i,j}|F(\tau_i,\tau_j)|\le L k^d,\qquad d\ge 1,
$$
其中 $d$ 固定，且 $|F|$ 在偏移格上对两坐标分别反号不变，则
$$
 \boxed{\log Y\le ((d-1)/4+o(1))\,k\log k.} \tag{1}
$$
若只在同时反号下不变，分母 $4$ 换为 $2$。若两坐标可独立反号，且 $d\ge 2$，则 §5 的指数和估计进一步给出
$$
 \boxed{\log Y\le \tfrac14(d-4/3)\,k\log k+O(k\log\log k).} \tag{1'}
$$
[秩二分支](erdos677-small-dual.md)式 (5) 的八次整式 $\mathcal R$ 在 $DK\ne0$ 时非零，由其式 (6) 可取 $d=24$，所以两条上界的主项系数分别是 $23/4$ 和 $17/3$。本页只需要该文 §§1–4 的代数消元与实直线处理，不使用其渐近界。

## 1. 大整数点强制一个几何不可约分量

取在 $(X,Y)$ 为零的一个本原整系数不可约因子 $f$。其系数绝对值均为 $k^{O(1)}$。确实，把 $y$ 换为 $x^{d_0'+1}$，其中 $d_0'=\lceil d_0\rceil$，每个因子的各单项式变成不同幂次，次数有固定上界。原式根模至多 $1+k^{C_1}$，因子的首项系数整除原式首项系数，展开各根乘积得出断言。

若 $f$ 只依赖一坐标，用整根界即有 $\log Y=O(\log k)$，所以仅需看两坐标都出现的情况。若 $f$ 在 $\overline{\mathbb Q}$ 上可约，各几何不可约因子归一化后相互共轭。因整数点固定于全部共轭，它必在至少两个分量上，故 $f_y(X,Y)=0$。但 $\operatorname{Res}_y(f,f_y)$ 非零、次数有界、系数皆为 $k^{O(1)}$，又在 $X$ 处消失，仍有 $\log Y=O(\log k)$。因此只需看 $f$ 绝对不可约。

### 坏素数乘积为什么只有多项式大小

齐次化 $f$ 为三元型 $\widetilde f$，总次数 $e\le d_0$。它仍绝对不可约，因为新增变量不整除 $\widetilde f$。我们证明存在非零整数 $A_f$，$|A_f|\le k^{O(1)}$，使得对每个 $\ell\nmid A_f$，$f\bmod\ell$ 仍同次数且绝对不可约。以下只用 Hilbert 零点定理和多项式环的 Noether 性。

固定 $1\le j<e$。引入矩阵变量 $Z=(Z_{\alpha\beta})$，行列下标分别为次数 $j,e-j$ 的三元单项式。对每个次数 $e$ 的单项式下标 $\gamma$ 写
$$
 B_\gamma(Z)=\sum_{\alpha+\beta=\gamma} Z_{\alpha\beta}.
$$
给定非零型的系数向量 $a$，考虑齐次方程组
$$
 \text{所有二阶子式}=0,\qquad
 a_\nu B_\gamma(Z)-a_\gamma B_\nu(Z)=0\quad(\nu,\gamma\text{ 任意}). \tag{2}
$$
在任意代数闭域上，存在非零解等价于型可分解为指定次数的两因子。确实非零解必为秩一矩阵，$B_\gamma$ 是其两个向量所给型的乘积系数，不会全零，与 $a$ 成比例即足够。反向取两系数向量的外积。

在特征零，(2) 只有零解时，零点定理说每个 $Z_{\alpha\beta}$ 的某个幂在所生成的理想中。因此存在正整数 $s$，使次数 $s$ 的所有单项式都在理想里。这等价于将 (2) 的左端分别乘所有相应次数的单项式，得到的系数向量张成整个 $s$ 次齐次空间。对给定 $s$，满秩条件是系数 $a$ 上的 Zariski 开条件，并随 $s$ 增大而保持，因为可继续乘变量。由系数空间的 Noether 性，这列开集最终稳定，故可取一个只依赖 $e,j$ 的 $s$，同时适用于所有在特征零无非零解的 $a$。

取 $a$ 为 $\widetilde f$ 的系数。上述矩阵的某个满秩子式为非零整数，大小至多 $k^{O(1)}$，因为矩阵规模只依赖固定次数，条目为系数的整线性组合或固定整数。令 $A_f$ 为每个 $j$ 取一个此类子式的乘积，再乘 $f$ 的某个非零最高次系数。对 $\ell\nmid A_f$，所有满秩证书仍成立，(2) 在 $\overline{\mathbb F}_\ell$ 中无非零解。这证明了断言。次数 $e=1$ 时只需最高次系数。以上不要求在正特征中重新证明同一个稳定门槛。

## 2. 每个素数扣去最高幂以外的贡献

取奇素数 $\ell\le k$ 且 $\ell\nmid A_f$。对绝对不可约仿射平面曲线用 [Hasse–Weil 界的平面版本，Tao 定理 3](https://terrytao.wordpress.com/2012/08/31/the-lang-weil-bound/#weil)，$f\bmod\ell$ 在 $\mathbb F_\ell^2$ 上有 $\ell+O_{d_0}(\sqrt\ell)$ 个零点。每个都给出 $F$ 的零点，因 $f$ 在 $\mathbb Z[x,y]$ 中整除 $F$。此处不要求仿射模型本身光滑。

每种模 $\ell$ 剩余类在 $\tau_i$ 中至少出现 $\lfloor k/\ell\rfloor$ 次。另一方面，整个网格中 $F=0$ 的格数为 $O(k)$，因为逐行看一元多项式时，恒零行也只有 $O(1)$ 条。因此在**全部非零格值**中被 $\ell$ 整除的格数 $n_\ell$ 满足
$$
 n_\ell\ge (\ell-O(\sqrt\ell))\lfloor k/\ell\rfloor^2-O(k)
 \ \ge\ k^2/\ell-O(k^2/\ell^{3/2}+k).
$$

令 $\sigma=4$ 表示可独立反号，$\sigma=2$ 表示仅可同时反号。独立反号时全部网格至多有 $\lceil k/2\rceil^2$ 条轨道，另一情形至多有 $\lceil k^2/2\rceil$ 条。每条轨道的各格值有相同绝对值，所以非零轨道各取一个代表不会改变最小公倍数。至少 $n_\ell/\sigma$ 条轨道的代表含有素因子 $\ell$。每个 $\ell$ 只取最高幂，因此相对这些代表的乘积，对数至少减少 $(n_\ell/\sigma-1)\log\ell$，各素数可同时扣除。

由[最高幂检验 §4](erdos677-peak-row.md)的初等估计，
$$
 \sum_{\ell\le k}\log\ell=O(k),\quad
 \sum_{\ell\le k}\frac{\log\ell}{\ell}=\log k+O(1),\quad
 \sum_{\ell\mid 2A_f}\frac{\log\ell}{\ell}=O(\log\log k).
$$
末项可按 $\ell\le\max(2,\log|2A_f|)$ 与否分开估计，使用 $|A_f|\le k^{O(1)}$。再用 $\sum_\ell\log\ell/\ell^{3/2}<\infty$，得到
$$
 \boxed{\log\operatorname{lcm}_{F(\tau_i,\tau_j)\ne0}|F(\tau_i,\tau_j)|
 \le \frac{k^2}{\sigma}(d-1)\log k+O(k^2\log\log k).} \tag{3}
$$
这里始终使用全表的非零格。下节删去某些行只影响所需整除的左端，不会在右端破坏反号对称或有限域计数。

## 3. 网格零点与所需的整除

按[秩二分支 §3–4](erdos677-small-dual.md)处理整零格，只使用其中的初等格点数和直线对齐论证。去掉所有实直线分量后，剩余分量共至多 $O(k^{2/3})$ 个网格零点。所引证明中的切点数、弧数只依赖次数上界，其余估计来自单调严格凸或凹弧上的整数差向量互异。删去这些点所在行，再删去各条直线上仅有一个格点时的对应行。剩下 $s=k-O(k^{2/3})$ 行，记为 $I$。

含两个或更多格点的直线有 $O(1)$ 条，各有整数方程 $l(x,y)=ux+vy+w=0$，其中 $|u|,|v|\le k-1,\ |w|\le2k^2$。若某条通过 $(X,Y)$，用线上一格 $(\tau_i,\tau_j)$ 即得 $u(m+i)+v(n+j)=0$，两系数均非零，$(m+i)/(n+j)$ 的既约分子至多 $k-1$。由[比例与割 §1](erdos677-cuts.md)，
$$
 (m+1)^{\lfloor k/2\rfloor}\le(k-1)!\,4^{2k(k-1)}
$$
已给出 $\log Y=O(k)$，足够证明 (1)。

否则这些 $l(X,Y)$ 都非零，绝对值至多 $O(km)$。固定 $i\in I$，任取整除 $m+i$ 的素数幂 $q$。由最小公倍数相等，存在 $j$ 使 $q\mid n+j$，从而 $X\equiv\tau_i,\ Y\equiv\tau_j\bmod q$。若 $F(\tau_i,\tau_j)\ne0$，该整数被 $q$ 整除。若为零，则格点必在保留的某条直线上，故 $q\mid l(X,Y)$。于是整个 $I$ 上的最小公倍数整除 (3) 中的最小公倍数与各条 $|l(X,Y)|$ 的乘积。又各行中第一个命中以外的合计损耗整除 $(k-1)!$，见[最高幂检验 §2](erdos677-peak-row.md)。因此
$$
 (m+1)^s\le (k-1)!\left(\prod_l |l(X,Y)|\right)
       \operatorname{lcm}_{F(\tau_i,\tau_j)\ne0}|F(\tau_i,\tau_j)|.
$$
把直线因子中 $m$ 的有界次幂移到左侧，得到
$$
 (k-O(k^{2/3}))\log m\le\frac{k^2}{\sigma}(d-1)\log k+O(k^2\log\log k).
$$
由 $Y\le2m$ 即得 (1)。所有误差常数只依赖 $d_0,C_1,L,d$ 这些预先固定的界。

## 4. 在八次消元式上的应用

秩二分支 $DK\ne0$ 时，[八次式](erdos677-small-dual.md)的 $x^8,y^8$ 系数同为 $a^2D^2\ne0$，$\mathcal R(X,Y)=0$，且两坐标可独立反号。由该文 (3)–(5) 的整数系数公式，各系数为 $k^{O(1)}$，由 (6) 有 $|\mathcal R(\tau_i,\tau_j)|\le 2\cdot10^{16}k^{24}$。代入 (1) 给出
$$
 \boxed{\log Y\le \tfrac{23}4 k\log k+O(k\log\log k).}
$$
作为比较，[对偶结式的式 (7)](erdos677-dual-bend.md)单用严格候选已给 $\log Y\le6 k\log k+O(k)$，特定系数的代数次数较低时还会更强。本页的统一节省使用了真实区间的整除和有界次数几何分量，不能直接移到只给严格读数的模型。没有排除全部秩二点或留下的秩三点。本页推导及 Hasse–Weil 输入均未在 Lean 中形式化。

## 5. 连大于长度的素数也计入

本节证明 (1')。保持 §1 的不可约因子 $f$，可假定它绝对不可约且依赖两个坐标。取 $\sigma=4$。所有除数与最高幂的论证都沿用 §§2–3，只改进重复轨道的下界。

### 5.1 直线情形

若 $f=a x+b y+c$，则 $ab\ne0$。对每个 $\ell\le k$ 且 $\ell\nmid 2ab$ 的素数，模 $\ell$ 网格覆盖整个平面。由独立反号，$F$ 在直线 $ax+by+c=0$ 和 $-ax+by+c=0$ 上都消失。确实，每个点均可由整偏移格表示，第一坐标反号后仍在整数网格上，且 $|F|$ 不变。两条线有 $2\ell-1$ 个不同的点。于是 §2 的 $n_\ell$ 至少为 $(2\ell-1)\lfloor k/\ell\rfloor^2-O(k)$。由 $|ab|\le k^{O(1)}$，坏素数仍只损失 $O(k^2\log\log k)$。此时 (3) 的 $d-1$ 可以换成 $d-2$，足够证明 (1')。

### 5.2 高次曲线上的加法特征和

设 $2\le e=\deg f\le d_0$，令
$$
 B=\frac{k^{4/3}}{(\log k)^2}.
$$
以下只论充分大的 $k$，有 $B>k$。对 $k<\ell\le B$ 且 $\ell\nmid 2 A_f$ 的每个素数，写 $V_\ell=\{(x,y)\in\mathbb F_\ell^2:f(x,y)=0\}$，$e_\ell(t)=\exp(2\pi i t/\ell)$。

除 §2 的点数界外，这里另用 [Mak–Zaharescu，Lehmer points and visible points on affine varieties over finite fields，v4，第 8–9 页引理 3.3](https://arxiv.org/pdf/1110.4691v4#page=8) 的曲线情形。对所有 $(u,v)\ne(0,0)\bmod\ell$，
$$
 \left|\sum_{(x,y)\in V_\ell} e_\ell(ux+vy)\right|\ll_{d_0}\sqrt{\ell}. \tag{4}
$$
引理中的维数取 $1$，仿射空间维数取 $2$。由 §1，约化曲线几何不可约且仍为次数 $e$，因而不包含在任何直线中。此处可限 $\ell>e$。若从曲线上的函数版本核对非退化条件，在光滑射影模型上，$ux+vy$ 非常数，极点除子的次数至多 $e$（分母来自无穷远直线），故不可能写成 $g^\ell-g+c$，其中 $c$ 为常数。这样的非常数函数每个极点的阶数都是 $\ell$ 的倍数。

令 $D_\ell(u)=\sum_{i=1}^k e_\ell(u\tau_i)$。因步长为 $-2$ 且 $\ell$ 为奇素数，几何和给
$$
 D_\ell(0)=k,\quad
 \sum_{u\bmod \ell}|D_\ell(u)|\ll \ell\log\ell .
$$
确实非零项至多 $\ell/(2|2u|_\ell)$，其中 $|\cdot|_\ell$ 表示最小绝对值代表元的绝对值，求和时各正距离只需算两次。用正交性展开，
$$
 \begin{aligned}
 \#\{(i,j):\ell\mid f(\tau_i,\tau_j)\}
 &=\frac1{\ell^2}\sum_{u,v\bmod\ell} D_\ell(-u)D_\ell(-v)
        \sum_{(x,y)\in V_\ell} e_\ell(ux+vy)\\
 &=\frac{k^2}\ell+O\left(\frac{k^2}{\ell^{3/2}}+\sqrt\ell\,\log^2\ell\right).
 \end{aligned} \tag{5}
$$
零频率用了 §2，非零频率用了 (4)。

### 5.3 真零点不能扣得过多

式 (5) 中需要去除满足 $F(\tau_i,\tau_j)=0$ 的点。此时若仍按每个素数 $O(k)$ 个扣除，合计误差会过大。由 §3，非直线分量共至多 $O(k^{2/3})$ 个整数格点。每条含至少两个整数格点的直线取 §3 的方程，$\ell>k$ 保证其法向量模 $\ell$ 非零。因 $f\bmod\ell$ 绝对不可约且次数至少二，将它限制到这条线上得到非零多项式，故共有点至多 $e$ 个。此处步长为 $-2$ 的 $k$ 个偏移在模 $\ell$ 意义下各不相同，所以每个交点至多来自一个网格点。每条至多含一个整数网格点的直线只需再排除一个点。这样 (5) 中总共只需扣除 $O(k^{2/3})$，即使 $F$ 含其他直线分量也成立。

由于 $\sum_{\ell\le B}\log\ell=O(B)$，新范围内的总误差满足
$$
 \sum_{k<\ell\le B}
 \left(\frac{k^2}{\ell^{3/2}}+\sqrt\ell\,\log^2\ell+k^{2/3}+1\right)\log\ell
 \ \ll\ k^2+B^{3/2}\log^2 B+k^{2/3}B\ \ll\ k^2.
$$
故沿用 §2 的轨道计数，把 $k$ 以内和新增范围内的素数同时扣除，各自只保留一次最高幂。坏素数的损失不超过 §2 同一估计，因为那里已经计入全部整除 $2A_f$ 的素数。合计节省至少
$$
 \frac{k^2}4\log B-O(k^2\log\log k)
 =\frac{k^2}4\cdot\frac43\log k-O(k^2\log\log k).
$$
因此 (3) 中的 $d-1$ 可用 $d-4/3$ 代替，再按 §3 照常处理所有保留行和直线，便得 (1')。

**应用。** 八次式的参数由 §4 给出，$d=24$，两坐标独立反号，故
$$
 \boxed{DK\ne0\quad\Longrightarrow\quad
 \log Y\le\frac{17}3\,k\log k+O(k\log\log k)}
$$
适用于[秩二分支](erdos677-small-dual.md)的真实碰撞。这里允许 $\mathcal R$ 有实直线分量，不必排除判别式退化。外部解析输入方面，(1) 和 $23/4$ 只用平面点数界，(1') 和 $17/3$ 另用加法特征和界。§1 的坏素数控制直接由零点定理及 Noether 性推导，§3 的曲线切分按所引文使用 Bézout 定理。以上没有对秩三的读数给出相同的高度上限。

## 6. 与只用方向次数的门槛取较小者

取 $q=\xi^2$，$e=[\mathbb Q(q):\mathbb Q]$。在[对偶结式](erdos677-dual-bend.md) §4 中直接用 $q$ 的本原极小多项式以及
$$
 W(T)=T^2\mathcal P(T+T^{-1})
$$
求结式。$W(q)\ne0$ 已由该文 §3 保证。因 $A^2q^k=B^2$，极小多项式的首项系数至多 $A^2$，每个共轭的模都是 $q<16$。与该文 (7) 完全相同的估计给出
$$
 1\le A^8 q^{2e} (7\cdot10^8 k^{12})^{e-1}\,9\cdot10^{19}k^{14}/Y^2,\qquad
 \log Y\le 6e\log k+O(k).
$$
这对只有两行的严格候选就适用。事实上 $q^e$ 等于 $q$ 的数域范数的绝对值，所以是有理数，且没有更小的正整数次幂有理，否则极小多项式次数更小。于是 $e\mid k$。若 $k$ 偶，则 $q^{k/2}=B/A$，故 $e\le k/2$。若 $k$ 奇而 $e<k$，则 $e\le k/3$。

综合所有分支，设 $k\ge5,\ T\ge k^{24}$。对真实碰撞且 $\lambda_3>1$，有
$$
 \log Y\ \le\
 \min\{6e\log k+O(k),\ (17/3)k\log k+O(k\log\log k)\}.
$$
故 $k$ 偶时可取主项系数 $3$，$k$ 奇且 $e<k$ 时可取 $2$。有限域估计的统一改进集中在奇数且 $e=k$ 的情形。对任意固定 $\epsilon>0$，充分大 $k$ 时 $T\ge k^{(17/3+\epsilon)k}$ 的每一带若有真反例，它必落在三行分支，适用[镜像恢复](erdos677-mirror.md)。这里没有给真反例本身的全局高度上界。
