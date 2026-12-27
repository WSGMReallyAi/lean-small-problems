# Erdős 677 的三系数和五系数各自只留下有限个候选

**纸笔结论。** 固定长度 $k\ge4$，只要求真实的约化周期系数、首项方向正确，以及[三系数或五系数读数](erdos677-short-block.md)中的任意一种能读出较小中心，所有高度和方向合起来也只剩有限对整数起点。第 1–5 节只用三系数，第 6 节单独处理五系数。两种论证均不需要完整乘积等式、单位块同余或固定公因数。下文给出显式的高处子空间覆盖数。它本身不给出候选的最大高度，也不能排除某个候选恰是碰撞。

## 1. 允许的对象

取 $0\le n<m$，令
$$
 P_z=\prod_{i=1}^k(z+i),\qquad M_z=\operatorname{lcm}_{1\le i\le k}(z+i),
 \qquad L_z=P_z/M_z,\qquad A:B=L_n:L_m,\quad (A,B)=1 .
$$
双倍中心 $X=2m+k+1=pg,\ Y=2n+k+1=qg$，其中 $g=\gcd(X,Y)>0$。只保留 $Ap^k<Bq^k$，于是 $1<t=X/Y<\xi=(B/A)^{1/k}$。设 $e_j$ 是 $(k+1-2i)^2$（$1\le i\le\lfloor k/2\rfloor$）的初等对称函数，$e_0=1$。写
$$
 S=e_1=\frac{k(k^2-1)}6,\quad T_j=e_j(Bq^{k-2j}-Ap^{k-2j})\ (0\le j\le2),
 \quad a=\frac{T_1}{T_0},\quad b=\frac{T_2}{T_1},\quad R=a-b .
$$
三项 $T_j$ 都为正。本文只加以下粗误差要求
$$
 \boxed{0<R-g^2<\frac{2g}{9q}.} \tag{1}
$$
原题的 $m\ge n+k$ 可额外保留。真实碰撞 $M_m=M_n$ 等价于 $AP_m=BP_n$。它在原题间距下满足上述方向和 (1)，所用的高度输入与推导见[粗读数证明第 1–2 节](erdos677-short-block.md)。以下则直接从候选条件出发，不依赖那里的高度下界。

甚至可以把 (1) 放宽为只要求读出较小的双倍中心
$$
 \lfloor q\sqrt R\rfloor=Y \quad\Longleftrightarrow\quad
 0\le R/g^2-1<2/Y+1/Y^2 . \tag{1'}
$$
要求读出较大的双倍中心 $\lfloor p\sqrt R\rfloor=X$ 也蕴含 (1')。仅要求 $\lfloor\sqrt R\rfloor=g$ 时缺少 $q$ 带来的精度，本页不据此断言有限性。

## 2. 全部周期系数都给出次数至少三的方向

每个素数幂 $\ell^j$ 在长度为 $k$ 的区间命中 $r$ 次，对 $\nu_\ell(L_z)$ 的贡献为 $\max(r-1,0)$。两段的命中数至多差一，在 $\ell^j\ge k$ 时贡献都为零。故
$$
 AB\mid\operatorname{lcm}(1,\ldots,k-1),\qquad
 \ell^{\nu_\ell(B)}\le k-1\quad(\ell\mid B).
$$
参见 [Period.layers](../LeanSmallProblems/Erdos677/Period.lean)。尤其只需考虑有限个系数对，并且 $1<\xi\le B^{1/k}<k$。

取任意 $\ell\mid B$，记 $d=[\mathbb Q(\xi):\mathbb Q]\le k$。由 $\xi^k=B/A$ 在这个数域取范数，再取 $\ell$ 赋值，得 $k\mid d\,\nu_\ell(B)$。若 $d\le2$，则
$$
 0< d\,\nu_\ell(B)\le 2\log_2(k-1)<k ,
$$
矛盾。末步用 $2^{k/2}>k-1$，从 $k=4$ 起归纳即可。因此 $d\ge3$。本节只需 $AB$ 的上述整除性。

## 3. 将粗读数变为两个同时变小的线性型

记
$$
 M=\frac S k(\xi-\xi^{-1})>0,\qquad z=S/Y^2,\quad u=(t/\xi)^k,\quad v=a/g^2 .
$$
$M$ 是逼近中的常数，与区间最小公倍数 $M_z$ 区分。由 $2e_2\le S^2$ 和
$1-u/t^4\le 2(1-u/t^2)$ 有 $0<b/g^2\le z$。因此
$$
 1<v<1+\frac{2}{Y}+\frac1{Y^2}+z,\qquad 1-u=\frac z v(1-u/t^2).
$$
设 $D=1-\xi^{-2}$。因 $u/t^2=\xi^{-2}(t/\xi)^{k-2}$，
$$
 D\le 1-u/t^2\le D+(1-u).
$$
令 $w=z/v$。当 $Y\ge S$ 时 $0<w\le z\le1/Y<1$，于是
$wD\le1-u\le wD/(1-w)$，另有 $u\ge1-w$。把 $1-u$ 除以 $1-t/\xi$ 得到的几何和在 $ku$ 与 $k$ 之间。代入给出
$$
 \frac1{1+2/Y+1/Y^2+z}\le\frac{(\xi-t)Y^2}M\le\frac1{(1-z)^2}.
$$
因 $Y\ge S\ge10$，得到
$$
 \boxed{|XY-\xi Y^2+M|\le4M/Y,\qquad (X-\xi Y)^2\le4M^2/Y^2.} \tag{2}
$$
[中心矩误差第 1 节](erdos677-moment-window.md)在完整加权乘积方程下给出的第一组误差也足以用于下文。这里 (2) 覆盖通过 (1') 的整个高处候选集。

## 4. 定量子空间定理的代入

事实上以下有限性原理适用于任意固定的正实代数数 $\xi>1$、次数至少三，任意固定的实代数数 $M$，以及任意 $\eta>0$。正整数对满足
$$
 |XY-\xi Y^2+M|\le C Y^{-\eta}
$$
时只有有限多对，其中 $C$ 也是固定常数。关键是整数向量
$$
 \mathbf x=(1,Y^2,XY,X^2)
$$
的四个线性型
$$
 \mathcal L_1=Z_1,\quad \mathcal L_2=Z_2,\quad
 \mathcal L_3=Z_3-\xi Z_2+M Z_1,\quad
 \mathcal L_4=Z_4-2\xi Z_3+\xi^2 Z_2.
$$
行列式为一。最后一个型在该向量上的值恰为 $(X-\xi Y)^2=O(Y^{-2})$。四型绝对值之积为 $O(Y^{-\eta})$。

为使引用和常数可逐项复核，直接用 J.-H. Evertse、R. G. Ferretti 的 [A further improvement of the quantitative Subspace Theorem，预印本 v1，第 12–14 页，定理 3.1，式 (3.1)–(3.10)](https://arxiv.org/pdf/1008.2340v1#page=13)。采用原文的 $K=\mathbb Q$，赋值集只取无穷处，维数取 $4$。原文的绝对高度 $H(\mathbf x)$ 在这里就是 $X^2$，因为向量含有 $1$，且高处 $X>Y$。向量有理，式 (3.7) 的所有伽罗瓦作用都固定它。行列式因子 $A_\infty=1$。于是只需逐项满足
$$
 |\mathcal L_i(\mathbf x)|/H(\mathbf x)\le H(\mathbf x)^{d_i},\qquad
 d_i\le0,\qquad \sum d_i=-4-\varepsilon,\quad 0<\varepsilon\le1 .
$$
对一般原理取 $\theta=\min(\eta,1)/8$，指数为 $(-1,0,-1-3\theta,-2+\theta)$。由 $H(\mathbf x)\asymp Y^2$ 可知高处满足，$\varepsilon=2\theta$。该定理给出有限个在 $\mathbb Q$ 上定义的真线性子空间，覆盖所有充分高的向量。

**对 (2) 的显式覆盖。** 定理中线性型个数上界取 $4$，每个型的系数域次数上界取 $k$。用原文的非齐次绝对高度 $H^*(\alpha)=H(1,\alpha)$，由 $H^*(\xi)=B^{1/k}<k$ 和 $H^*(\xi^{-1})=H^*(\xi)$ 得
$$
 H^*(M)\le 2 k^2 H^*(\xi)^2,\qquad \max_i H^*(\mathcal L_i)\le 2k^5 .
$$
这里使用各处最大范数相乘得到的积、和高度上界，和只在无穷处合计损失因子 $2$。第三个型的高度至多 $H^*(M)H^*(\xi)$，第四个至多 $2H^*(\xi)^2$。

取 $\varepsilon=1/4$ 和
$$
 (d_1,d_2,d_3,d_4)=(-1,0,-17/12,-11/6).
$$
当 $Y\ge k^{24}$ 时有 $Y\ge S$ 且 $Y^{1/6}\ge k^4>4M\xi^{5/6}$。故 $4M/Y\le X^{-5/6}$，$4M^2/Y^2\le X^{-5/3}$，满足所列指数。原文式 (3.9) 的门槛 $\max((2k^5)^{1/(12k)},4^{16})$ 也已达到。代入式 (3.10)，每个固定 $k,A,B$ 的所有这些向量都包含于至多
$$
 \boxed{N(k)=10^9\,2^8\,4^{14}\,4^3\,\log(48k)\,\log(4\log(12k))} \tag{3}
$$
个真有理线性子空间的并。此处 $\log$ 为自然对数。

## 5. 每个子空间的有限性与局部提升的量词

将每个真有理线性子空间放入某个有理超平面。如果同一个超平面
$$
 c_0+c_1Y^2+c_2XY+c_3X^2=0
$$
包含无穷多对候选，因每个固定 $Y$ 只有有限个 $X$，可以取 $Y\to\infty$。除以 $Y^2$ 取极限，由 $X/Y\to\xi$ 得 $c_1+c_2\xi+c_3\xi^2=0$。次数至少三迫使 $c_1=c_2=c_3=0$，代回又有 $c_0=0$，矛盾。这也证明了第 4 节的一般原理。第 2 节再将有限性从固定系数对推广到每个固定 $k$。

因此对任一固定 $k$，任何需要满足 (1) 的非碰撞区间族，都不能像[最大单位块的低位构造](erdos677-local-block.md)那样通过任意预设的提升轮数，前提是每个候选都要求通过至少一个非平凡块，且该检验在第 $j$ 轮强制 $b^{2^j}\mid F(x)$，其中 $b\ge2$，$F(x)$ 为该候选确定的非零整数。确实，所有非碰撞候选的 $|F(x)|$ 有共同有限上界，而 $2^{2^j}$ 无界。对该文的最大单位块，$F(x)$ 的非零性可由[读数与最小公倍数之差](erdos677-short-block.md)第 5 节直接核对。若没有非平凡块、允许随轮数改变同一输入的误差整数，或允许 $k$ 随精度增长，不能直接作此推断。

这是对较弱候选条件的有限性结论。它不依赖完整碰撞方程的已有有效高度界。(3) 控制的是覆盖所需子空间的个数。上述极限论证没有给出这些子空间的系数、最后一个候选的高度或足够的局部轮数。本文没有给出候选必空的证明。以上推导和引用的子空间定理尚未在 Lean 中形式化。

## 6. 五个系数的读数可以独立使用

还可以**完全删去 (1) 与 (1')**，只保留方向和系数，改为要求
$$
 \boxed{\lfloor q\sqrt U\rfloor=Y}. \tag{4}
$$
这里 $U$ 是[五系数修正](erdos677-short-block.md)第 3 节的量。更严格的 $0<U-g^2<1/(72q^2)$ 当然蕴含 (4)。我们证明 (4) 在 $Y\ge k^{24}$ 处仍给出 (2)，故有限性与覆盖数 (3) 不变。需要先排除 $1-F'(R)$ 在实方向上接近零的危险。

沿用第 1 节的 $a,b,R$，令 $T_3,T_4$ 按相同公式定义，超过 $\lfloor k/2\rfloor$ 的项取零。写
$$
 c=T_3/T_1,\qquad d=T_4/T_1,\qquad K=S/q^2,\qquad
 F(x)=a\left(1-\frac b x+\frac c{x^2}-\frac d{x^3}+\frac{Kd}{4x^4}\right),
 \qquad U=\frac{F(R)-RF'(R)}{1-F'(R)} .
$$
在整个 $1<t<\xi$ 上，$a\ge K$、$b\le K$、$c\le Kb/2$、$d\le Kc/3$。首式由 $a/K=(1-u/t^2)/(1-u)$，其余见[交错截断式 (2)](erdos677-short-block.md)，这些系数界只用方向。以下证明
$$
 R>a/2,\qquad F'(R)\le 5/6. \tag{5}
$$

置 $\lambda=b/a,\ \lambda_0=e_2/S^2,\ C=c/a^2,\ \omega=t^{-2}$，
$$
 J_i=\frac{(1-u\omega^i)(1-u)^{i-1}}{(1-u\omega)^i},\qquad
 \lambda=\lambda_0 J_2,\quad C=\frac{e_3}{S^3}J_3 .
$$
有 $1-J_2=u(1-\omega)^2/(1-u\omega)^2$，故 $\lambda\le\lambda_0<1/2$，得 (5) 第一式。另有
$$
 J_3-3J_2+2=\frac{u(1+u)(1-\omega)^3}{(1-u\omega)^3},\qquad
 \frac{e_3}{S^3}=\lambda_0-\frac13+\frac{\sum_i(k+1-2i)^6}{3S^3},
$$
末式求和与 $e_j$ 取同一半表。若 $\lambda\ge1/3$，则 $\lambda_0\ge1/3,\ J_2\ge2/3$，从而
$$
 C\ge(\lambda_0-1/3)(3J_2-2)
 =\lambda-1/3+(1-J_2)(1-2\lambda_0)\ge\lambda-1/3 .
$$
写 $r=R/a=1-\lambda,\ \eta=K/R\le2$。由 $d\le Kc/3$，
$$
 F'(R)=\frac{\lambda}{r^2}-\frac{2C}{r^3}+(3-\eta)\frac{ad}{R^4}
 \le\frac{\lambda}{r^2}-\frac C{r^3}\left(2-\eta+\frac{\eta^2}3\right)
 \le\frac{\lambda}{r^2}-\frac{5C}{4r^3}.
$$
若 $\lambda\le1/3$，右端至多 $3/4$。否则令 $j=1/2-\lambda\ge0$，得
$$
 r^3(1-F'(R))\ge r^3-\lambda r+\frac54(\lambda-1/3)
 =\frac1{12}-\frac j2+\frac52 j^2+j^3\ge\frac7{120}>\frac{r^3}6,
$$
其中 $r\le2/3$。这证明了 (5)。

现在从 (4) 反推 $v=a/g^2$。由 $b/R\le1,\ c/R^2\le1,\ d/R^3\le2/3$，得
$|F(R)|\le4a,\ |RF'(R)|\le5a$，所以 $g^2\le U\le54a$。于是 $\eta\le108z$。取 $Y\ge k^{24}$，此时 $\eta\le1/8$。再用
$$
 b/R\le\eta,\qquad c/R^2\le\eta^2/2,\qquad d/R^3\le\eta^3/6
$$
得到 $|F(R)/a-1|\le2\eta,\ |F'(R)|\le3\eta$。因此
$$
 |U/a-1|=\left|\frac{F(R)/a-1+\lambda F'(R)}{1-F'(R)}\right|
 \le21\eta\le2268z\le\frac1{10Y}.
$$
由 (4) 的 $1\le U/g^2<(1+1/Y)^2$ 知 $|v-1|\le3/Y$。用第 3 节的几何和推导，此时 $w=z/v\le2z$，故
$$
 \frac1{1+3/Y}\le\frac{(\xi-t)Y^2}{M}
 \le\frac1{(1-3/Y)(1-2z)^2}\le 1+\frac4Y .
$$
末步只需 $Y\ge100,\ z\le1/(100Y)$。这就给出 (2)。通过 (4) 的候选可直接使用第 4–5 节的结论，无需先假定三系数误差或切线斜率界。
