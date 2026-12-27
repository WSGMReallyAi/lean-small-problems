# Erdős 677 的整基、镜像格与三行候选的缺额

沿用[二阶选行](erdos677-bent-rows.md)的 $k,A,B,T,\xi$ 和严格候选 $\mathcal C_*$。先区分三个问题。三条最短独立行的分母能否排除候选？三项整数坐标怎样同时读出全表的最高素数幂？若读数和实际周期相符，但两段没有碰撞，需要多少处失败？

## 1. 三个逐次极小向量本身构成整基

以下论证对任意实可逆三维线性变换 $L$ 成立。对格 $L\mathbb Z^3$ 用欧氏球，逐次选取张成空间以外最短的向量 $Lr_i$，长度为 $\lambda_i$。记 $R$ 为以 $r_i^t$ 为行的整数矩阵。由 Hadamard 行列式界及[椭球体积证明](erdos677-count-read.md) §5，
$$
 0<|\det R|\,|\det L|\le\lambda_1\lambda_2\lambda_3
 \le\frac6\pi|\det L|<2|\det L|.
$$
所以 $|\det R|=1$。这一步连 $\lambda_3\le1$ 都不需要。前两行的叉积也是本原整数向量，因为它和第三行的内积为 $\pm1$。此结论针对逐次极小的选行，任意三条短行未必如此。

当 $\lambda_3\le1$ 时，三行均有整数预期值 $N_i$。Cramer 公式的分母 $D=\det R$ 必为单位，故对**任意**三项整数读数，替列行列式都通过整除检验。对任意整数向量 $w$、任意整数 $q$，
$$
 q\mid(Rw)_i\ (\forall i)\quad\Longleftrightarrow\quad q\mid w_i\ (\forall i).
$$
因此换一组整基再取三个残差的公共模数无法增益。真正还可检验的是 $R^{-1}N=(Z_1,Z_2,Z_3)$ 是否为 $(X^2,XY,Y^2)$，包括正平方、$Z_2>0$、$Z_2^2=Z_1 Z_3$、带宽与起点奇偶和间距等条件。通过这些条件才有下文的实际中心。

## 2. 三个坐标同时恢复镜像两格

写 $x_i=m+i,\ y_j=n+j,\ X=2m+k+1,\ Y=2n+k+1$，$m\ge n+k,\ n\ge0$。记 $\bar i=k+1-i,\ \tau_i=k+1-2i$，$z=(i,j),\ \bar z=(\bar i,\bar j)$。令
$$
 (a,b)=(x_i,y_j),\quad(c,d)=(x_{\bar i},y_{\bar j}),\qquad
 g_z=\gcd(a,b),\quad g_{\bar z}=\gcd(c,d),\quad g=\gcd(X,Y).
$$
由 $X=a+c,\ \tau_i=c-a$ 及另一坐标的同类公式，取
$$
 P_i=\frac{Z_1-\tau_i^2}4=ac,\quad
 Q_z=\frac{Z_2-\tau_i\tau_j}2=ad+bc,\quad
 V_j=\frac{Z_3-\tau_j^2}4=bd.
$$
于是
$$
 E_z=\gcd(P_i,Q_z,V_j)=g_zg_{\bar z}.                            \tag{1}
$$
理由是三项恰为 $(aU+bV)(cU+dV)$ 的系数。两边先各除以内容后，模任意素数都是两个非零多项式相乘，乘积仍非零。这是 Gauss 引理。它也直接推广到任意有限维向量和任意有限个因子，只要保留乘积的所有系数。用原始残差时须先乘 $R^{-1}$ 再分别除以 $4,2,4$。直接对原始三项取 gcd 会得到 $2E_z$ 或 $4E_z$，例如 $(a,b,c,d)=(1,2,2,1)$ 与 $(1,1,1,1)$ 分别给出这两种情况。

**从乘积到最高幂。** 设 $g_1,g_2,T>0$ 满足
$$
 \gcd(g_1,T)=\gcd(g_2,T)=\gcd(g_1,g_2).
$$
对任意素数，若两个指数不同，$T$ 的指数就等于较小者，若相等则至少等于该共同指数。因此
$$
 \gcd(g_1g_2,T^2)=\gcd(g_1,g_2)^2,\qquad
 \frac{(g_1g_2)^2}{\gcd(g_1g_2,T^2)}=\operatorname{lcm}(g_1,g_2)^2. \tag{2}
$$
在 (1) 中取 $T=g$，假设由 $(a,b)+(c,d)=(X,Y)$ 直接得到。取单个坐标时用 $T=X$ 或 $Y$。故
$$
 \boxed{\frac{E_z^2}{\gcd(E_z,\gcd(Z_1,Z_3))}=
 \operatorname{lcm}(g_z,g_{\bar z})^2,\qquad
 \frac{P_i^2}{\gcd(P_i,Z_1)}=\operatorname{lcm}(x_i,x_{\bar i})^2.} \tag{3}
$$
列公式用 $V_j,Z_3$。这些等式包含素数 2 和中央自镜像格。

对任意格集 $S$ 合并 (3)，所得为 $S\cup\bar S$ 上最小公倍数的平方。全表得 $G^2$，其中
$$
 M_m=\operatorname{lcm}_i x_i,\quad M_n=\operatorname{lcm}_j y_j,\qquad
 G=\gcd(M_m,M_n)=\operatorname{lcm}_z g_z .
$$
最后一步逐素数交换 $\max_{i,j}\min$ 与两个最大值的较小者。按行列分别合并得到 $M_m^2,M_n^2$。再用 $\prod_i P_i=(\prod_i x_i)^2$ 和列公式，可直接核验实际损耗比的平方是否为 $A^2/B^2$，完全不需要对三项坐标开方或对大整数分解。以上精确恢复的是镜像对的对称量，单独的 $E_z$ 无法分辨两格方向。

**任意统一截断。** 对每个 $L>0$，在 (2) 的同一假设下还有
$$
 \frac{g_1g_2}{\gcd(g_1g_2,L\gcd(L,T))}
 =\frac{g_1}{\gcd(g_1,L)}\,\frac{g_2}{\gcd(g_2,L)}.
$$
这由相同的最小指数比较给出。取 $L=L_k$、$T=g$，(1) 的左边经此修正即为[分层计数](erdos677-multiscale.md)所用的 $U_z U_{\bar z}$。对全表相乘得到 $(G/L_k)^2$，因每段长 $k$ 都含 $1,\ldots,k$ 各数的倍数。若把镜像轨道只算一次，单点轨道要单独保留 $U_z$，不可把 $U_z^2$ 计作一次。

## 3. 实际周期下，严格候选若失败则两边都要有许多缺额

现在要求 $k\ge5,\ Y\ge k^{24}$，$A:B$ 为这两个起点的真实损耗 $\ell_n:\ell_m$，其中 $\ell_a=\prod_i(a+i)/M_a$，且严格五系数条件成立。写
$$
 U=M_n/G,\qquad V=M_m/G,\qquad e=|U-V|,\qquad
 \eta=1-\xi^{-2},\qquad z_0=\frac{k(k^2-1)}{6Y^2}.
$$
由[严格读数到乘积](erdos677-count-read.md) §4，
$$
 \left|1-\frac VU\right|=\left|1-\frac{A\prod_i x_i}{B\prod_i y_i}\right|
 \le6\eta z_0^5.
$$
确实，该节正偏移乘积之差至多 $3\eta z_0^5$，分母大于 $1/2$。若 $e>0$，则
$$
 U\ge\frac e{6\eta z_0^5},\qquad V\ge e\left(\frac1{6\eta z_0^5}-1\right).
$$
更一般地，只要正整数 $H_0$ 满足 $6H_0\eta z_0^5<1$，就有 $H_0e<U$，故 $U,V$ 均至少为 $H_0$。取 $H_0=(2Y)^9+1$ 即可，因为
$$
 6H_0\eta z_0^5<\frac{513 k^{15}}{6^4Y}<1.
$$
这里需要稍强于 $X<4Y$ 的余量。由 $B\le4^{k-1}$，有 $X/Y<4^{1-1/k}<4k/(k+1)$，后一式用 $(1+1/k)^k<4$。故 $4Y-X>4Y/(k+1)>k$，每个 $x_i,y_j$ 都小于 $2Y$。所以两侧各自至少要有十种不同素数使自己的最高指数严格大于另一侧。否则相应的缺额由至多九个不超过 $2Y$ 的素数幂相乘得到，矛盾。每侧也至少需要十个不同的区间项来承载这些素数幂，因为分到同一项的不同素数幂之积仍整除该项。这两个素数集合互不相交。类似地用 (3) 的配对量，一对最多承载 $(2Y)^2$，每侧至少需要五个镜像轨道。

**边界。** 结论给出“完全相等或两边同时大幅缺失”的必要条件。它没有证明候选必有缺额。对已经发生的真实碰撞 $U=V=1$，以上误差界自动成立。若改动系数但不改起点，近似控制的是加权乘积，不能直接用于 $U,V$。

[MirrorContent](../LeanSmallProblems/Erdos677/MirrorContent.lean) 和 [MirrorRead](../LeanSmallProblems/Erdos677/MirrorRead.lean) 证明替列恒等式、单位行列式下的整除等价、二元内容、镜像平方与截断、任意有限合并及给定整数误差的承载数下界。三维几何、代入真实周期及解析误差得十项的步骤为纸笔推导。这里没有声称对所有 $k$ 与所有起点已排除首例。
