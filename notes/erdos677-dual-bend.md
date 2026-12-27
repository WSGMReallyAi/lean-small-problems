# Erdős 677 的弯曲格、第三个整数与显式三行门槛

**纸笔结论。** 固定 $k\ge5$ 及互素正整数 $A<B$，设 $AB\mid\operatorname{lcm}(1,\ldots,k-1)$。令 $\xi=(B/A)^{1/k}$，取高度带 $T\le Y\le2T$。对[严格五系数读数](erdos677-count-read.md) $\mathcal C_*$，若带内存在整数候选 $X>Y$，$1<X/Y<\xi$，则下文新格的第三逐次极小值在 $T\ge k^{16k}$ 时至多为 $1$。所以只要该带没有三条独立短行，就能排除所有候选，包括潜在首例。门槛也可改成 §4 中依赖实际系数和代数次数的较小值。这个结论既不假定已有参照点，也不要求完整碰撞。

## 1. 候选与对偶向量

沿用[两点间距 §1](erdos677-two-reads.md)，写
$$
 \begin{gathered}
 C=k^2-1,\quad n=8(k^2-4),\quad m=5C,\quad d=n-m,\quad
 w=\xi-\xi^{-1},\quad M=Cw/6,\quad \nu=2C(k^2-4)/45,\\
 r=X/Y,\qquad \delta=\xi-r,\qquad \sigma=\xi^2-\xi^{-2}.
 \end{gathered}
$$
本页 $m,n$ 是系数。§1–3 均以 $T\ge k^{24}$ 为初步假设，§4 的统一三行门槛另取 $T\ge k^{16k}$。由 $AB\le4^{k-1}$ 有 $1<\xi<4$。只要 $T\ge k^{24}$，引用该文式 (2) 得
$$
 |Y^2\delta-M|\le2 k^4/(5Y^2),\quad
 X^2=\xi^2Y^2-2\xi M-\nu\sigma/Y^2+E,\qquad |E|\le10^6 k^6/Y^4 .
 \tag{1}
$$
特别地 $0<M<k^2,\ 0<Y^2\delta<k^2$。定义
$$
 P_1=2n\xi(\xi^2+1),\qquad P_2=(n+m)\xi^2+d,\qquad
 L=P_1-2\xi P_2=-2m\xi(\xi^2-1).
$$
令 $\mathcal L$ 为对 $(a,b,c)\in\mathbb Z^3$ 作下列变换得到的格
$$
 \left(\frac aH,\ \frac{k^2(P_1a+P_2b)}{80T^2},\
       16T^2(a\xi^2+b\xi+c)\right),\qquad
 H=\frac{T^4}{250 k^6}.
$$
[二阶选行 §2](erdos677-bent-rows.md) 用比式 (1) 更细的余项证明单位球内每一行都可取整。$P_2>0$ 保证变换可逆。按单位欧氏球取逐次极小值 $\lambda_i$。若 $\lambda_3>1$，则有非零整数三元组 $(u,v,Q)$ 和实数 $\theta,\eta$ 满足
$$
 \begin{aligned}
  u&=Q\xi^2+P_1\theta+\eta,& v&=Q\xi+P_2\theta,\\
  1&\le Q\le32T^2,&
  |\theta|&\le k^2/(20T^2),\quad |\eta|\le 2\cdot10^{10} k^6/T^4 .                    \tag{2}
 \end{aligned}
$$
事实上由[三维格体积界](erdos677-count-read.md)有 $\lambda_1\lambda_2\lambda_3<2\det\mathcal L$，这里行列式取正。前两个独立极小向量的叉积除以 $\det\mathcal L$ 给出长度小于 $2$ 的非零对偶向量。与原格三条基向量取内积读出整数 $u,v,Q$，先得 $|\theta|\le k^2/(40T^2)$、$|\eta|\le2/H=500k^6/T^4$，放宽为 (2) 中的两个误差界，并有 $|Q|\le32T^2$。若 $Q=0$，由 $|P_1|\le1088k^2,\ |P_2|\le211k^2$ 和高度界知 $|v|,|u|<1$，矛盾。整体变号即可使 $Q>0$。

## 2. 一次消去两个连续参数

引入三个整数
$$
 D=uQ-v^2,\qquad B_1=uY^2-2vXY+QX^2,\qquad
 J=C(u-Q)-3(uY^2-QX^2).
$$
第三个整数来自配对乘积的次项。设
$$
 \tau=Q/Y^2,\qquad h=\theta Y^2,\qquad Z=\xi^2+\xi^{-2},
 \qquad \beta=\frac{\xi^2+1}{\xi^2-1}.
$$
三项的主部为
$$
 D_0=\tau Lh,\qquad B_0=Lh+\tau M^2,\qquad
 J_0=-3(P_1 h+\tau\nu\sigma)
      =\frac{3n}{m}\beta(Lh-\tau M^2).
$$
末个等式使用 $P_1=-(n/m)\beta L$ 和 $\nu\sigma=(n/m)\beta M^2$。两项加减的平方差消去了 $\tau,h$。因 $\beta^2=(Z+2)/(Z-2)$，令
$$
 \mathcal P(z)=9n^2(z+2)\left(B_1^2-\frac{C^2}9(z-2)D\right)-m^2J^2(z-2).
 \tag{3}
$$
将 $D,B_1,J$ 换为主部后，该式在 $Z$ 处恰为零。

以下给出误差，避免当 $\xi$ 接近 $1$ 时对 $\beta$ 单独作上界。由 (1)、(2) 有
$$
 \begin{aligned}
 D-D_0&=Q\eta-P_2^2\theta^2,\\
 B_1-B_0&=2\delta P_2h+Y^2\eta+\tau[(Y^2\delta)^2-M^2],\\
 J-J_0&=C(P_1\theta+\eta)-3Y^2\eta+3QE.
 \end{aligned}                                                    \tag{4}
$$
最后一行用 $C(\xi^2-1)=6\xi M$。将
$$
 \tau\le32,\quad |h|\le k^2/5,\quad |\eta|\le3.2\cdot10^{11} k^6/Y^4,\quad
 |L|\le600k^2,\quad \nu\sigma\le(32/45)k^4
$$
代入，每个差绝对值都至多 $2\cdot10^{13} k^6/Y^2$。因此
$$
 \max(|D|,|D_0|)\le4000 k^4,\quad
 \max(|B_1|,|B_0|)\le160 k^4,\quad
 \max(|J|,|J_0|)\le800 k^4.
$$
每个满足 $\alpha^k=B/A$ 的共轭方向都有 $|\alpha|=\xi$，故 $|\alpha^2+\alpha^{-2}\pm2|\le19$。直接代入及逐项替换主部，得到
$$
 \begin{aligned}
 |\mathcal P(\alpha^2+\alpha^{-2})|
 &\le19(576\cdot160^2+64\cdot19\cdot4000+25\cdot800^2) k^{12}
 <7\cdot10^8 k^{12},\\
 |\mathcal P(Z)|
 &\le 19(576\cdot320+64\cdot19+25\cdot1600)
       \cdot 2\cdot10^{13} k^{14}/Y^2 .
 \end{aligned}
$$
故 $|\mathcal P(Z)|<9\cdot10^{19}k^{14}/Y^2$。

## 3. 排除代数退化

### 3.1 $\mathcal P(Z)=0$ 只可能落在四次幂有理的情形

由[约化周期系数的次数](erdos677-subspace-read.md)知 $\xi$ 的次数至少为三。对任意实数 $x>1$，若 $x^k$ 及 $x+x^{-1}$ 都有理，则 $x$ 有理。否则 $x$ 和 $x^{-1}$ 为不同的二次共轭根，不可能有同一有理 $k$ 次幂。先取 $x=\xi^2$ 得 $Z$ 无理。

多项式 (3) 不会恒零。否则二次项给 $D=0$，在 $\pm2$ 处取值得 $B_1=J=0$。但
$$
 B_1 Q=D Y^2+(vY-QX)^2 .
$$
这时 $vY=QX,\ uY^2=QX^2$，给出 $J=C(u-Q)>0$，矛盾。

若 $\mathcal P(Z)=0$，其次数至多二，故 $Z$ 为二次无理数。另一共轭根 $Z'$ 为实数。相应嵌入可延拓至 $\mathbb Q(\xi)$，于是 $Z'=\alpha^2+\alpha^{-2}$，其中 $|\alpha|=\xi>1$。取虚部可知 $\alpha^2$ 为实数，所以 $Z'=-Z$。这给出 $Z^2\in\mathbb Q$，即 $\xi^4+\xi^{-4}\in\mathbb Q$。再取 $x=\xi^4$ 便知 $\xi^4$ 有理。

### 3.2 四次幂有理时严格五系数读数本身失败

设 $\xi^4=a_0/b_0$ 为既约正分数。由 $a_0^k=B^4,\ b_0^k=A^4$ 得 $1\le b_0<a_0\le256$。以下证明只用严格读数，仍允许 $AP_m\ne BP_n$。

记
$$
 \sigma_i=k+1-2i\quad(1\le i\le k),\quad
 Z_V=V^2-C/3,\quad
 G(V)=\left(\prod_{i=1}^k(V^2-\sigma_i^2)\right)^{1/k}.
$$
由[严格读数到乘积的估计](erdos677-count-read.md)第 4 节，置
$$
 P(x)=\prod_{i=1}^{\lfloor k/2\rfloor}(1-\sigma_i^2 x),\quad
 z_0=kC/(6Y^2),\quad \rho=(X/(\xi Y))^k,
$$
则 $P(1/Y^2)>1/2$，且 $|P(1/Y^2)-\rho P(1/X^2)|\le3z_0^5$。由正反配对，
$$
 \frac{G(X)^2}{\xi^4G(Y)^2}=
 \left(\frac{\rho P(1/X^2)}{P(1/Y^2)}\right)^{4/k}.
$$
在 $[1/2,3/2]$ 上 $x^{4/k}$ 的导数至多 $8/k$，所以
$$
 |b_0G(X)^2-a_0G(Y)^2|\le 48a_0Y^4z_0^5/k
 \le 12288 k^{14}/Y^6.                                         \tag{5}
$$

令 $\mu_j=k^{-1}\sum_i(\sigma_i^2-C/3)^j$。由等差数列的二、四、六次幂和公式，或由 $\sum_i\exp(\sigma_i t)=\sinh(kt)/\sinh t$ 比较系数，得到
$$
 \mu_1=0,\qquad
 \mu_2=\frac{4C(k^2-4)}{45},\qquad
 \mu_3=\frac{16C(k^2-4)(k^2-16)}{945}.
$$
特别地 $k^6/250<\mu_3\le k^6$。对 $V\ge Y$ 有
$$
 G(V)^2=Z_V^2-\mu_2-\frac{2\mu_3}{3Z_V}+E_V,\qquad
 |E_V|\le20 k^8/V^4 .                                           \tag{6}
$$
事实上取 $t=k^2/Z_V<1/4$。将 $G(V)^2/Z_V^2$ 取自然对数得到 $-\mu_2/Z_V^2-2\mu_3/(3Z_V^3)$ 加上绝对值至多 $2\sum_{j\ge4}t^j/j\le t^4$ 的尾项。整个对数的绝对值至多 $2t^2$，还原指数时一阶以外的误差至多 $4t^4$。乘回 $Z_V^2$ 即得 (6)。

定义
$$
 I=b_0 Z_X^2-a_0 Z_Y^2+(a_0-b_0)\mu_2\in\tfrac1{45}\mathbb Z .
$$
由 (5)、(6) 得
$$
 \left|I-\frac{2\mu_3}3\left(\frac{b_0}{Z_X}-\frac{a_0}{Z_Y}\right)\right|
 \le 11000 k^8/Y^4 .
$$
括号严格小于 $-1/Y^2$，因为 $Z_X>Z_Y$ 且 $a_0-b_0\ge1$。主项绝对值在 $k^6/(375Y^2)$ 与 $342 k^6/Y^2$ 之间。对 $Y\ge k^{24}$ 得 $-1/45<I<0$，这不可能。故此情形根本没有严格候选，结合 §3.1 得到在有候选时 $\mathcal P(Z)\ne0$。

## 4. 结式给出的三行门槛

令 $f$ 为 $\xi$ 的本原整系数极小多项式，次数为 $e\le k$，正首项系数为 $a_f\le A$。多项式
$$
 Q_*(x)=x^4\mathcal P(x^2+x^{-2})\in\mathbb Z[x]
$$
次数至多为八。由非零整数结式及 §2 的界，
$$
 \begin{aligned}
 1&\le |\operatorname{Res}(f,Q_*)|
 \le A^8 \xi^{4e}
      (7\cdot10^8 k^{12})^{e-1}\,
       \frac{9\cdot10^{19}k^{14}}{Y^2},\\
 Y^2&<(AB)^4 (7\cdot10^8 k^{12})^{e-1}\,9\cdot10^{19}k^{14}.    \tag{7}
 \end{aligned}
$$
这里用到了 $A^8\xi^{4e}\le(AB)^4$ 与对实方向的严格上界。公式 (7) 直接给出依赖实际系数的门槛。若 $T\ge k^{24}$ 且 $T^2$ 不小于 (7) 右端，则带内存在严格候选就强迫 $\lambda_3\le1$。

统一地，$7\cdot10^8<k^{13}$，$9\cdot10^{19}<k^{29}$，$(AB)^4\le4^{4(k-1)}<k^{7(k-1)/2}$。故 (7) 右端严格小于
$$
 k^{(25+7/2)(k-1)+43}\le k^{32k}.
$$
这就证明了
$$
 \boxed{\quad T\ge k^{16k},\quad\text{带内有严格候选}
          \quad\Longrightarrow\quad\lambda_3\le1 .\quad}
$$
此结论不要求三个短行在没有候选时也存在。若三行均已找到，仍需检验其整数读数所确定的点是否满足原题全部条件。这里消除了高处的第三极小值异常，尚未排除三行恢复出的单个整数点。
