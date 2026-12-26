# Erdős 677 的正反中心素数幂与两个位置以外的强制质量

本页为纸笔推导。接续[相邻分数与反解](erdos677-farey.md)、[正反窗口](erdos677-reflect.md)和[有理方向](erdos677-alignment.md)。主要外部参照为 Danesh–Bianchetti 的 [Prime-Power Transport and a Three-Site Reduction](https://doi.org/10.14445/22315373/IJMTT-V72I9P101)（[全文](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf)），该文命题 6 研究平方提升，式 (103)–(112) 分配正向间距的素数幂，命题 11、12 和定理 14 以算术级数和平方根分离排除大间距下至多两个活跃位置的情形。以下复用两位置分离的思路，改为直接处理中心比例 $p/q$ 的 $p-q,p+q$，同时保留任意删去的质量。位置按本页的赋值条件定义，与原文式 (137) 的位置数不可直接互换。

## 1. 将两方向写成同一问题

设 $k\ge3,\ m\ge n+k,\ n\ge0$ 为整数，假设两段最小公倍数相等。取真实周期系数的最简比 $A:B$，令 $K=k-1,\ L=\operatorname{lcm}(1,\ldots,K)$。使用[先前结论](erdos677-exclusive.md) $1\le A<B,\ AB\mid L$ 及乘积恒等式。写

$$
x=2m+k+1=pg,\qquad y=2n+k+1=qg,\qquad g=\gcd(x,y),
\qquad \mathcal A=\{-K,-K+2,\ldots,K\}.
$$

任取 $s=\pm1$，定义
$$
\begin{aligned}
D&=p-sq, & Z&=gD=x-sy, & z&=sy,\\
E&=A-s^kB,& J&=Ap-s^{k-1}Bq, &
\Theta_\alpha&=Jg+E\alpha=AZ+E(z+\alpha),\\
P(T)&=\prod_{\alpha\in\mathcal A}(T+\alpha).
\end{aligned}
$$

于是 $Z$ 分别为 $2(m-n)$ 和 $2(m+n+k+1)$，$z+Z=x$，$AP(x)=s^k BP(z)$。两侧第 $\alpha$ 和 $s\alpha$ 个偏移对应 $x+\alpha$ 和 $s(z+\alpha)$。所有 $\Theta_\alpha$ 都非零，而且

$$
 |E|K<|J|g\le kBZ,\qquad |\Theta_\alpha|\le(k+1)BZ. \tag{1}
$$

事实上 $B/A=\prod_{i=1}^k(m+i)/(n+i)>(m+k)/(n+1)$，仅取前两因子已足够，因为 $(m-n)(m+1)>(k-1)(n+2)$。所以 $By-Ax>K(B+A)$。当 $Jg=Ax+By$ 时下界更明显。对 $s=-1$，$|J|g\le BZ$。对 $s=1$，利用
$1-A/B\le\sum_{i=1}^k(m-n)/(m+i)$
和 $y<2(m+1)$ 得 $By-Ax\le kBZ$。最后 $|E|\le2B,\ Z\ge2k$。

## 2. 任意中心素数幂的逐层约束

对任一素数 $\ell$ 记 $v=v_\ell,\ v(0)=+\infty$，置
$$
 \lambda=v(Z),\quad c=v(E),\quad h=v(2L).
$$
选取 $\alpha$ 使 $v(z+\alpha)$ 最大，令 $u=z+\alpha$。有
$$
 v(u),\ v(u+Z)\ \ge\ \lambda-c . \tag{2}
$$
若 $v(u)<\lambda-c$，则 $\prod_\beta(1+Z/(z+\beta))$ 模 $\ell^{c+1}$ 为 1。代入乘积恒等式推出 $v(E)>c$，矛盾。后一项由 $u+Z$ 得出。

若 $\lambda>c+h$，则 $\alpha$ 唯一，因为不同偏移的差为不超过 $2K$ 的非零偶数，赋值至多 $h$。此时对其余项有 $v(z+\beta)=v(\beta-\alpha)\le h$。从
$$
 \Theta_\alpha=A(u+Z)
 \left[1-\prod_{\beta\ne\alpha}\left(1+\frac{Z}{z+\beta}\right)\right]
$$
得到
$$
 v(\Theta_\alpha)\ge 2\lambda-c-h. \tag{3}
$$
若 $\lambda\le c+h$，由 $\Theta_\alpha=AZ+Eu$ 和 (2) 得 $v(\Theta_\alpha)\ge\lambda$，故 (3) 仍成立。特别地，**每个** $\ell^\lambda\parallel Z$ 都满足
$$
 \boxed{\ell^{2\lambda}\le 2K |E| (|J|g+|E|K)}. \tag{4}
$$
这里 $\ell^h\le 2K$，无需把单个素数的损耗放大成 $2L$。对 $\ell^\delta\parallel D$ 可以把左端换成 $\ell^{2\delta}$，再用[偏移界](../LeanSmallProblems/Erdos677/RayExclusion.lean) $g^2\le L_*^2(B-A)q^{k\bmod2}$ 消去高度，其中 $L_*$ 是所有正偏移的最小公倍数。

进一步，当 $\lambda>c+h$ 时，两侧最大赋值分别由 $u$ 和 $u+Z$ 承担，碰撞假设使两赋值相等。其他各项在两侧对应赋值相等，乘积恒等式及 $(A,B)=1$ 给出 $\ell\nmid AB$。这时除 $\alpha$ 外的乘积比模 $\ell^{\lambda-h}$ 为 1。由 $\lambda-h>c$，将 $\Theta_\alpha=AZ+Eu$ 与 (3) 比较，得到精确等式

$$
 v(u)=v(u+Z)=\lambda-c. \tag{5}
$$

## 3. 只从 $p,q$ 选素数，再提升共同尺度

设 $\delta=v(D)$。考虑满足
$$
 \delta>c+h \tag{6}
$$
的素数。它们由 $k,A,B,p,q,s$ 决定，完全不依赖 $g$。对这些素数，$\ell\nmid pq$，且 $\lambda=\delta+v(g)$。式 (5) 使 $v(sqg+\alpha)>v(g)$，故
$$
 \alpha\ne0,\qquad v(\alpha)=v(g),\qquad v(J)=c,\qquad
 \frac JE g + \alpha\equiv0\pmod{\ell^{2(\delta-c+v(g))-h}}. \tag{7}
$$
其中 $J=AD+sqE$。式 (7) 的除法按分子分母同时消去 $\ell^c$ 解释。两方向达到 (6) 的素数互不重合，因为 $\gcd(p-q,p+q)\mid2$，而 $\ell=2$ 时 $h\ge1$。

固定一组满足 (6) 的素数，每处指定一个允许的非零 $\alpha$，就得到一组关于同一个 $g$ 的同余。中国剩余定理直接合并，若总模数超过高度上界，每组指定至多保留一个尺度。跨素数的偏移允许不同。

### 任意精度的提升

单个满足 (6) 的素数也可单独使用。令 $d=\delta-c>h$。对固定非零 $\alpha$，初始同余为 $sq t+\alpha\equiv0\pmod{\ell^d}$。记
$$
 H(u)=u\prod_{\beta\ne\alpha}\left(1+\frac{u}{\beta-\alpha}\right)
     =u+\sum_{r=2}^k b_r u^r,\qquad v(b_r)\ge-(r-1)h .
$$
置 $u=sqt+\alpha$，考察
$$
 F_\alpha(t)=H(u)+\frac AE \left[H(u+Dt)-H(u)\right].
$$
该式为原乘积差除以 $E P'(-\alpha)$。将 $t=t_0+\ell^d b$ 代入，$t_0$ 任取初始同余解。则 $\ell^{-d}F_\alpha(t)$ 是关于 $b$ 的有理系数多项式，各系数的分母均可约到与 $\ell$ 互素。其一次近似为
$$
 \ell^{-d}\left(\frac JE t_0+\alpha\right)+\frac JE b .
$$
其余各项系数都被 $\ell$ 整除。事实上 $u$ 的各系数均被 $\ell^d$ 整除，$Dt$ 的各系数均被 $\ell^{d+c}$ 整除。差的每一项有至少一个 $Dt$，故消去 $E$ 后，第 $r$ 次项再除 $\ell^d$ 仍至少保留 $(r-1)(d-h)$ 个 $\ell$。因 $J/E$ 为单位，初始解每提高一位都有唯一提升。具体地，若当前关于 $b$ 的多项式为 $f$ 且 $f(b)\equiv0\bmod\ell^j$，$j\ge1$，则下一位为 $-f(b)\ell^{-j}(J/E)^{-1}\bmod\ell$。

因此只需把同余提升到模数超过 $g$ 上界，固定该素数时至多得到 $k-(k\bmod2)$ 个待检尺度。这个应用提供从共享素数幂直接反推尺度的局部方法。[实变量反解](erdos677-farey.md)在完整比例已知时已给至多一个真解，局部提升的价值在于可以独立核对不同素数、不同方向对该解的要求。

若两个方向都没有 (6) 中的素数，则 $D_s\mid 2L |E_s|$，从而
$$
 p\le L(|A-B|+|A-(-1)^k B|)\le2L^2 .
$$
结合 $g$ 的已有上界，整支高度只依赖于 $k$。

## 4. 删去两个位置后仍须保留多少素数幂

本节给出固定 $k,A,B,p,q$ 后的排除条件。只用到两方向中任选的一个。以下 $\alpha_\ell$ 表示满足 (6) 的素数在 (5) 中的唯一位置。对任意两个不同偏移 $a,b\in\mathcal A$，当 $k$ 为奇数时要求其中之一是 0。定义
$$
 C_s=(2L)^2|E|,\qquad
 R_{a,b}=\prod_{\substack{\ell\ \text{满足 (6)}\\
                  \alpha_\ell\notin\{a,b\}}}
             \ell^{\delta-c-h}.
$$
则任何碰撞都必须满足
$$
 \boxed{Z\le 4\big(4 k^2 B^2 C_s^2 R_{a,b}^2\big)^k.} \tag{8}
$$
特别地，在右端取 $R_{a,b}=1$ 得到只依赖于 $k,A,B$ 的显式阈值。超过该阈值时，偶数长度的 $p-sq$ 必有至少三个不同的满足 (6) 的素数，且其位置互异。奇数长度至少有两个这样的素数且位置互异。对任意指定的 $a,b$，式 (8) 还给出了其他位置总质量的下界。由于 $Z\ge D$，比例本身已能触发此条件。两个方向可以同时使用。

### 平方整除

记 $R=R_{a,b}$。先证明
$$
 Z^2\mid (C_s R)^2\Theta_a\Theta_b . \tag{9}
$$
对每个 $\ell\mid Z$ 分三种情况。

* 若 $\lambda\le c+h$，则 $\lambda\le v(C_s)$。
* 若 $\lambda>c+h$ 且式 (5) 的位置是 $a$ 或 $b$，则由 (3) 与 $v(C_s)\ge c+h$ 足够。
* 其余情形下 $\lambda>c+h$，位置 $\alpha$ 必非零。由 $v(z+\alpha)=\lambda-c>h$ 且 $0<|\alpha|\le K$，有 $v(g)\le v(z)=v(\alpha)\le h$。故
$$
 \lambda\le \delta+h\le c+2h+\max(0,\delta-c-h)=v(C_s R).
$$
最后一步在 $\delta>c+h$ 时使用了此位置计入 $R$。

这样处理只保留了偏移最小公倍数的代价，避免在 (9) 中引入阶乘。若要直接以 $Z$ 而非 $D$ 选素数，则可不限制 $a,b$ 的选择，把 $C_s$ 换成 $2L|E|$，把 $R$ 中指数换成 $\lambda-c-h$ 并对全部 $\lambda>c+h$ 且位置在 $a,b$ 以外的素数取积。此时第三种情形直接成立。相应的 (8) 也成立。

### 与实数比例比较

令 $r=x/y,\ \xi=(B/A)^{1/k}$，取正数
$$
 \theta=\left|\frac{A\xi-s^{k-1}B}{\xi-s}\right|.
$$
由 [RayConvergent.center_approx](../LeanSmallProblems/Erdos677/RayConvergent.lean) 有 $0<\xi-r\le 3K^2/y^2$，故
$$
 \left|\frac{|J|g}{Z}-\theta\right|
 \le\frac{|E|(\xi-r)}{(\xi-s)(r-s)}
 \le\frac{3|E|K^2}{Z^2},\qquad
 \left|\frac{|\Theta_a|}{Z}-\theta\right|\le\frac{3|E|K}{Z}. \tag{10}
$$
最后一步用到 $Z\ge 2k$。$b$ 同理。

$\theta^2$ 是无理代数整数。首先 $\xi$ 的次数大于二。若次数为 $d\le2$，由范数知 $(B/A)^d$ 是有理数的 $k$ 次幂。取任意 $\ell\mid B$，则 $v_\ell(B)\ge k/d\ge k/2$，与 $B\mid L$ 和 $2^{k/2}>k-1$ 矛盾。定义 $\theta$ 的分式在去掉绝对值后是可逆有理分式，因为 $E\ne0$，故其平方不能为有理数。另一方面，
$$
 \frac{A\xi-s^{k-1}B}{\xi-s}
 =-s^{k-1} A\sum_{i=1}^{k-1} s^{k-1-i}\xi^i .
$$
每个 $A\xi^i$ 的 $k$ 次幂为整数 $A^{k-i}B^i$。因此 $\theta^2$ 为代数整数，每个共轭的绝对值都不超过 $K^2B^2$。

由 (9)，取 $U=C_s R$ 则 $N=U^2|\Theta_a\Theta_b|/Z^2$ 是正整数。由 (1)、(10) 与 $\theta\le KB$，
$$
 0< |N-U^2\theta^2|
 \le\frac{3U^2|E|K(2k+1)B}{Z}
 \le\frac{16 U^2k^2 B^2}{Z}.
$$
所有其他共轭的绝对值都不超过 $U^2 ((k+1)^2+K^2)B^2\le 4U^2 k^2 B^2$。取 $\mathbb Q(\xi)$ 到 $\mathbb Q$ 的范数，非零代数整数的范数绝对值至少为 1，次数至多为 $k$，即得 (8)。

### 对称位置的平方加强

若允许取 $b=-a$，其中 $a\ne0$，则在 (9) 所用的同一 $U=C_s R$ 下有
$$
 \boxed{Z^2\le 3k\big(4 k^2 B^2 U^2\big)^k.} \tag{8a}
$$
这里包括偶数长度按 $D$ 选素数的情形，也包括任意长度按 $Z$ 选素数的版本，后者沿用该版本的 $C_s,R$。事实上 (1) 给出 $\Theta_a\Theta_{-a}=(Jg)^2-E^2a^2>0$，故两个位置的一次偏移恰好抵消。由 (10) 第一式、$|J|g/Z\le kB$、$\theta\le KB$ 及 $|E|\le2B$，
$$
 0<|N-U^2\theta^2|
 \le \frac{U^2}{Z^2}\big(3|E|K^2(k+K)B+E^2K^2\big)
 \le\frac{12 k^3 B^2 U^2}{Z^2}.
$$
其余共轭仍各至多为 $4U^2k^2 B^2$。同样取范数，得到 (8a)。

奇数长度按 $D$ 选素数时，原来的两位置条件要求包含 0。若改取 $a,-a$，沿用按 (6) 计算的 $R_{a,-a}$，则须处理没有被删去的正中项。此时可用
$$
 U=C_s R_{a,-a}\frac{g}{\gcd(g,(2L)^2)} .
$$
证明 (9) 时仅多出 $\lambda>c+h$ 且 $\alpha=0$ 的分支。由 (5)，$v(g)=\min(v(x),v(y))=\lambda-c$。上式给 $v(U)\ge c+2h+\max(0,v(g)-2h)\ge\lambda$，足够补上 (9)。故 (8a) 仍然成立，特别地 $g\mid(2L)^2$ 时可直接沿用原 $U$。

### 可在反解之前使用的推论

对 $s=-1$，$Z\ge p+q$。任选一个素数幂 $\ell^\delta\parallel p+q$，用 $a,b$ 覆盖该素数所属的位置（若没有则任取），奇数长度仍包含 0。于是可直接用 $(p+q)/\ell^\delta$ 替换 (8) 中的 $R_{a,b}$。偶数长度可同时去掉两个不同素数的最高幂。因此，若去掉这些最高幂后余因子至多为 $J_0$，则
$$
 p+q\le 4 (4 k^2 B^2 C_{-1}^2 J_0^2)^k .
$$
再由 $g^2\le L_*^2(B-A)q^{k\bmod2}$ 可得所有这些比例的高度上界。若 $J_0$ 固定，右端对数为 $O(k^2)$。正向有对应的 $p-q$ 上界。实际使用时，若先用 (7) 的低阶同余确定位置，便可同时删去同一位置上的任意多个素数，再把精确剩余质量代入 (8)。

## 5. 更换相邻基底能否继续提供独立条件

这里不要求碰撞。固定任意一格的两个偏移 $\alpha,\beta$，取 $pv-qu=1$。定义
$$
 D_0=p\beta-q\alpha,\qquad G_0=g+v\alpha-u\beta.
$$
由整数可逆线性变换，
$$
 2\gcd(m+i,n+j)=\gcd(x+\alpha,y+\beta)=\gcd(D_0,G_0).
$$
改取 $(u+tp,v+tq)$ 只让 $G_0$ 变成 $G_0-tD_0$，故任意多组这种基底的共同条件完全相同。若考虑原始偏移方向 $(a,b)$ 上的所有格 $(\alpha,\beta)=r(a,b)$，则 $D_0=r(pb-qa)$。除去 $2L$ 的低层后，所有这些格的约化公因数两两互素，且分别整除 $pb-qa$，故它们的乘积也整除 $pb-qa$。这里取 $r\ne0$，$|r|\le K$。

还可以把[逐格一次同余](erdos677-lift.md)加入反解。取互素的有符号系数 $a_0,b_0$ 和固定目标整数 $H,w>0$，令
$$
 J_0=a_0p-b_0q,\quad R_0=a_0u-b_0v,\quad e=\gcd(w,J_0).
$$
则同时成立
$$
 H\mid x+\alpha,\quad H\mid y+\beta,\quad
 Hw\mid a_0(x+\alpha)-b_0(y+\beta)
$$
恰好等价于
$$
 He\mid D_0,\qquad G_0=Ht,\qquad
 (J_0/e)t\equiv -R_0 D_0/(He)\pmod{w/e}. \tag{11}
$$
因为线性式等于 $J_0G_0+R_0D_0$，且 $\gcd(J_0,R_0)=1$。一旦首个整除通过，最后的同余给出 $g$ 模 $Hw/e$ 的唯一剩余类。因而对任意多个格子，可以先检验只依赖比例的整除，再检查剩余类的两两相容性，最后按中国剩余定理恢复公共尺度。

### 在碰撞下选取逐格模数

取 $X=m+i,\ Y=n+j,\ c=\gcd(X,Y),\ H=2c,\ w=c/\gcd(c,L)$，其中 $L=L_{k-1}$。取 $c_i=(-1)^{i-1}\binom{k-1}{i-1}$，将 $(Ac_j,Bc_i)$ 同除以正最大公因数 $r_0$ 得到 $(a_0,b_0)$。由于[原逐格同余](../LeanSmallProblems/Erdos677/Forms.lean)使用 $L_k$，这里说明较小的 $L_{k-1}$ 为什么足够。定义有符号余积
$$
 V_i=(-1)^{i-1}\binom{X-1}{i-1}\binom{X+k-i}{k-i},\qquad
 W_j=(-1)^{j-1}\binom{Y-1}{j-1}\binom{Y+k-j}{k-j}.
$$
[Exclusive.rest](../LeanSmallProblems/Erdos677/LocalSample.lean) 中取 $H'=k-1$，因为 $i-1,k-i,j-1,k-j$ 均不超过 $H'$，有
$$
 c\mid X\mid L(V_i-1),\qquad
 c\mid Y\mid L(W_j-1).
$$
故 $V_i\equiv W_j\equiv1\bmod w$。另一方面，令 $P_m=\prod_{\ell=1}^k(m+\ell)$，$P_n$ 同理。由二项式展开
$$
 X V_i=c_i P_m/(k-1)!,\qquad Y W_j=c_j P_n/(k-1)!.
$$
碰撞时 $AP_m=BP_n$，于是 $Ac_j X V_i=Bc_i Y W_j$。先在整数等式中消去 $c r_0$，再取模 $w$，得到
$$
 a_0(X/c)V_i=b_0(Y/c)W_j,\qquad
 a_0(X/c)\equiv b_0(Y/c)\pmod w .
$$
乘回 $2c$，用 $2X=x+\alpha,\ 2Y=y+\beta$ 即得 (11) 前的第三项 $Hw\mid a_0(x+\alpha)-b_0(y+\beta)$，前两项由 $H=2c$ 直接成立。也可以只要求 $H,w$ 分别整除上述值。(11) 的充分性只针对显示出的三个局部整除，未保证起点、周期系数和全部格子符合原题。

## 6. 范围与局限

上述证明覆盖所有候选编号，允许小素数的高次幂，没有预设 $g\ge k$ 或外部位置估计。查重使用了上引论文和库内的 [Affine](../LeanSmallProblems/Erdos677/Affine.lean)、[正反商](erdos677-reflect.md)、[矩阵的任意方向读数](erdos677-matrix.md)及[共同素数幂上界](erdos677-gcd.md)。仅凭邻分数的更换无法打破第 5 节的等价。第 4 节新增约束来自正反中心乘积的高阶整除与实比例之间的联合限制。违反 (7) 或 (8) 可由反证法推出两段最小公倍数不等，但未必恰在所选的素数上出现指数分歧。若许多素数分别占据不同位置，(8) 允许剩余乘积很大。尚未排除这种情形。未做枚举，未对本页新增推导作 Lean 形式化。
