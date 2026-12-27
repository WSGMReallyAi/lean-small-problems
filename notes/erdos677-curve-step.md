# Erdős 677 的不同周期系数合计与第三逐次极小值

以下为纸笔推导，未使用有效 Mordell 高度界或有限枚举。沿用[二阶选行](erdos677-bent-rows.md)的格、带 $T\le Y\le 2T$ 和严格五系数条件 $\mathcal C_*$。取 $k\ge5,\ T\ge k^{24}$，$A<B$ 互素且 $AB\mid L_{k-1}$，$\xi=(B/A)^{1/k}$，$1<X/Y<\xi$。令 $\lambda_3$ 为该格相对单位欧氏球的第三逐次极小值。对真实碰撞，$m\ge n'+k,\ n'\ge0$，两段长 $k$ 的最小公倍数相等，$X=2m+k+1,\ Y=2n'+k+1$，取实际周期系数 $A:B$。每个实际碰撞满足相应的严格条件。

**结论。**

1. 每个严格候选满足
$$
 \boxed{\lambda_3\ll k^6 Y^{-\gcd(k,2)/k}.}                         \tag{1}
$$
2. 任取实数 $P\ge1$，把所有**实际碰撞**放在一起计数。只要求存在一个上述带，使 $Y\ge k^{24}P^4,\ \lambda_3\ge1/P$，则不同起点对总数满足
$$
 \boxed{N(k,P)\ll k^{15}P^4\log^3(kP).}                           \tag{2}
$$
两式隐常数绝对。式 (2) 同时允许周期系数、中心公因数、方向、带端点和起点余数改变。一个点即使在多个带出现也只计一次。$P=1$ 覆盖所有缺第三短行的情形。取任意固定 $c>0$ 及 $P=k^c$，则也覆盖部分三行分支，且[六频下界](erdos677-sums.md)保证充分大的 $k$ 上每个实际碰撞均满足高度条件。尚未控制所有 $\lambda_3<1/P$ 的点，也未证明计数为零。

## 1. 允许把对偶向量按第三极小值放大

记 $C=k^2-1,\ n=8(k^2-4),\ w=\xi-\xi^{-1},\ M=Cw/6$，其中 $n$ 是系数，左段起点写为 $n'$。令 $P_0=1/\lambda_3>0$。选前两条逐次极小行，取原始整数行的叉积 $(u,v,Q)$，选正负号使 $Q\ge0$。由[对偶估计 §1](erdos677-dual-bend.md)，这次两个像向量的面积除以格余体积至多为 $2P_0$，因而
$$
 \begin{aligned}
 u&=Q\xi^2+P_1\theta+\eta,\quad v=Q\xi+P_2\theta,\quad
 0\le Q\le32P_0T^2,\\
 |\theta|&\le P_0 k^2/(40T^2),\qquad
 |\eta|\le 500P_0 k^6/T^4 .
 \end{aligned}
$$
若 $P_0>Y$，(1) 显然成立。否则 $Q=0$ 会迫使 $|u|,|v|<1$（用 $P_1\le1088k^2,\ P_2\le211k^2$），故 $Q>0$。对 (2) 的点有 $P_0\le P\le Y$。

用[联立 Pell 方程 §1–2](erdos677-small-dual.md)的整数
$$
 \begin{gathered}
 D=uQ-v^2,\quad K=uY^2-2vXY+QX^2,\quad J=C(u-Q)-3(uY^2-QX^2),\\
 S=vY-QX,\qquad R=uY-vX,\qquad RY-SX=K,\\
 L=5J(RY+SX)+n[R^2+S^2-D(X^2+Y^2)].
 \end{gathered}
$$
将 $(u,v,Q,\theta,\eta)$ 同除 $P_0$ 再套用原来的实数大小估计即可。原证明 §1 的误差计算只用实数等式和大小，没有使用该向量的整数性。还原后由各表达式的齐次性得
$$
 \begin{aligned}
 |D|&\ll k^4P_0^2,\quad |K|+|J|\ll k^4P_0,\quad |L|\ll k^8P_0^2,\\
 |S-sY|+|R-sX|&\ll k^4P_0/Y,\qquad s=QM/Y^2>0 .
 \end{aligned}                                                    \tag{3}
$$
同样地，[对偶估计 §2](erdos677-dual-bend.md)中的
$$
 \mathcal P(z)=9n^2(z+2)\left(K^2-\frac{C^2}9(z-2)D\right)-25C^2J^2(z-2)
$$
满足 $\|\mathcal P\|_1\ll k^{12}P_0^2$ 和
$|\mathcal P(\xi^2+\xi^{-2})|\ll k^{14} P_0^2/Y^2$。这里系数为整数。非零性仍按所引 §3 作用于未缩放的整数。若 $D=K=J=0$，由 $QK=DY^2+S^2$ 得 $S=0$，进而 $J=C(u-Q)>0$，矛盾。若倒数迹是此非零二次式的根，则 $\xi^4$ 有理，所引 §3.2 已由严格读数排除。

令 $b_0=\gcd(k,2)$，$e_0=k/b_0$。现在直接对 $\xi^2$ 取结式。其本原极小多项式 $f$ 次数 $e\le e_0$、首项系数至多 $A^{2/b_0}$，全部共轭根模等于 $\xi^2$，因 $f$ 整除 $A^{2/b_0}t^{e_0}-B^{2/b_0}$。对次数至多四的整多项式 $t^2\mathcal P(t+t^{-1})$，
$$
 1\le |\operatorname{Res}(f,t^2\mathcal P(t+t^{-1}))|
 \le \exp(O(k))\, (C_1 k^{12}P_0^2)^e\, k^2/Y^2 .
$$
$C_1$ 可取充分大以保证括号至少一，因为 $\mathcal P$ 是非零整式。换 $e$ 为 $e_0$ 后开 $2e_0$ 次方即得 (1)。这里允许 $P_0<1$，故 (1) 对极小值大于一时也成立。

## 2. 一条固定辅助曲线上的所有周期

这里改用更弱的单向条件 $M(m,k)\mid M(n',k)$，仍要求 $m\ge n'+k,\ n'\ge0$，用 $h=\log X$ 量高度。由于 $X>Y$，以下结果覆盖 §3 所需的真实碰撞。若右边区间更长，$M(m,\ell)\mid M(n',k)$ 且 $\ell\ge k$，只取右区间最初 $k$ 项也适用，仍按不同起点对计数。

令 $F$ 为非零整多项式，次数有绝对上界，对两坐标独立变号保持绝对值。写
$$
 \tau_i=k+1-2i,\qquad H_0\ge24\log k,\qquad
 \max_{i,j}|F(\tau_i,\tau_j)|\le C_2 e^{H_0}
$$
其中 $C_2\ge1$ 为绝对常数。令 $\Lambda\ge1$。对充分大的 $k$ 和任意有限个落在 $F(X,Y)=0$ 上、$h\ge\Lambda H_0$ 的不同起点对，证明
$$
 \boxed{\sum_s h_s\le
 \left(\frac{1}{4(1-(24\Lambda)^{-1})^2-2/\Lambda}+o(1)\right)kH_0.}  \tag{4}
$$
允许 $F$ 随 $k,H_0$ 改变，但同一批解须共享 $F$。不要求共享周期系数。当所有 $h_s/H_0$ 一致趋于无穷，首项系数降至 $1/4$，即使用单个点的高度估计时也没有损失。§3 只用 $\Lambda=1,\ H_0=24\log k+4\log P$，可得每条曲线 $O(k)$ 个点。

对每个解 $s$ 的每格取 $U_{ij}=\gcd(m+i,n'+j)/\gcd(m+i,n'+j,L_k)$，它们两两互素。对偏移 $(\tau_i,\tau_j)$ 按两坐标独立反号分轨。在非零值轨道 $o$ 上取 $a_{s,o}$ 为该轨所有 $U_{ij}$ 之积。各格 $U_{ij}\mid F(\tau_i,\tau_j)$，故 $a_{s,o}$ 整除该轨道共同的绝对值。因此
$$
 B_*=\sum_o \log\operatorname{lcm}_s a_{s,o}
 \le \lceil k/2\rceil^2(H_0+\log C_2)\le (1/4+o(1))k^2 H_0 .
$$

每个点仍有大量因子在这些非零格上。确实，对于每个素数，超过 $L_k$ 中指数的那部分只可能在两段各一个位置出现。由单向整除，右段的这部分必在左段同样出现，且 $L_k\mid M(m,k)$。所以 $L_k\prod U_{ij}=M(m,k)\ge (m+1)^k/(k-1)!$，全表总量至少 $kh-k\log k-O(k)$。度数有界的零点按[联立 Pell 方程 §3–4](erdos677-small-dual.md)处理。非直线分量至多有 $O(k^{2/3})$ 个格点，各扣 $O(h)$。含至少两格的直线取小系数 $u x+v y+w=0$。若不经过实际中心，其上 $U_{ij}$ 的乘积整除不为零的 $uX+vY+w$，总共扣 $O(h)$。若经过实际中心，某一格上有 $u(m+i)+v(n'+j)=0$，以 $a$ 为 $(m+i)/(n'+j)$ 的既约分子。由[比例界 §1](erdos677-cuts.md)，
$$
 \lfloor k/2\rfloor\log(m+1)\le\log((k-1)!)+2ak\log4 .
$$
由 $h\ge24\log k$ 得 $a\gg h$。本原步长在第一坐标的绝对值为 $a$，故线上至多 $1+O(k/h)$ 格，代价 $O(h+k)$。直线条数有绝对上界，孤立格点各扣 $O(h)$ 即可。于是对每个解
$$
 (1-(24\Lambda)^{-1}-o(1))kh_s\le W_s:=\sum_o\log a_{s,o}\le kh_s.
$$

对于两个不同的解 $s,t$，同轨道上相同素数幂的出现必使两个 $X^2$ 同余，也使两个 $Y^2$ 同余。由各轨道互素，
$$
 \prod_o\gcd(a_{s,o},a_{t,o})\mid
 \gcd(|X_s^2-X_t^2|,|Y_s^2-Y_t^2|).
$$
两个差至少一个非零。因此交叠的对数总量至多 $2\max(h_s,h_t)\le 2h_sh_t/(\Lambda H_0)$。把 $a_{s,o}$ 拆成每个 $(o,p,j)$ 上 $p^j\mid a_{s,o}$ 的示性函数，赋权 $\log p$，记 $W=\sum_s h_s$，Cauchy–Schwarz 直接给出
$$
 \left(\sum_s W_s\right)^2\le B_*\sum_{s,t}\sum_o\log\gcd(a_{s,o},a_{t,o})
 \le (1/4+o(1))k^2H_0\left(kW+\frac{2W^2}{\Lambda H_0}\right).
$$
因 $4(23/24)^2>2$，代入左侧下界吸收右侧二次项即得 (4)。上述渐近估计在 $H_0,\Lambda$ 上一致。这里实际只用了各轨道共有一个受控的整数倍数，以及零格属于有限条有界次数曲线。即使非零格上的倍数并非多项式取值，同样的证明仍适用。

## 3. 计数时先消去第四个整数

每个要计的点任选一个符合条件的格和叉积。由 (1) 知 $H=\log Y\ll k\log(kP)$，故所有点落在 $O(k\log(kP))$ 个形如 $[T',2T')$ 的二进带中，这些带无需与格的带相同。对有界的 $k$，$AB\mid L_{k-1}$ 给出有界多种比例，由[逐带唯一性](erdos677-bent-rows.md)（二进带自 $k^{24}$ 起）就有 $O_k(\log(kP))$ 个解，足够证明 (2)。以下只考虑充分大的 $k$，均可用 (3) 并把 $P_0$ 换成 $P$ 作上界。

写
$$
 \begin{gathered}
 a=Cn,\qquad b=5CJ+3nK,\qquad c=5CJ-3nK,\\
 U=(CL-nKJ-bK)/2,\qquad V=(CL+nKJ+cK)/2 .
 \end{gathered}
$$
由[联立 Pell 方程 §2](erdos677-small-dual.md)，
$$
 a(S^2-DX^2)+bSX=U,\qquad a(R^2-DY^2)+cRY=V,\qquad RY-SX=K.  \tag{5}
$$
这里 $a\asymp k^4,\ |b|+|c|\ll k^6P,\ |U|+|V|\ll k^{10}P^2$。判别式 $\Delta_b=b^2+4a^2D,\ \Delta_c=c^2+4a^2D$ 都非负，否则 $(2aS+bX)^2-\Delta_b X^2=4aU$ 或另一式与 $Y\ge k^{24}P^4$ 矛盾。

当 $K\ne0$ 时，每个固定的 $(D,K,J,L)$ 都对应一条可用 (4) 的曲线。取所引 §2 式 (5) 的 $F=\mathcal R$，常数项 $a^2K^4>0$，次数至多八，两坐标独立变号不变。在偏移格上该式中 $H_1,I_1,Z_1$ 分别为 $O(k^8P),O(k^{12}P^2),O(k^{14}P^3)$，故 $|F|\ll k^{24}P^4$。直接累乘四个参数的范围会损失 $L$ 的整段长度。以下只在零判别式时保留这段长度。

**情形一，$K=0$。** 由 $QK=S^2+DY^2$，$l=S/Y$ 是有理数且 $l^2=-D$ 为整数，故 $l$ 是整数。若 $l=0$，则 $v=Qr,\ u=Qr^2$，因而 $Q\ge q^2$，其中 $r=X/Y=p/q$ 既约。由[二阶选行 §4](erdos677-bent-rows.md)的计算，$|\eta|>k^2/(672T^2)$，与 $|\eta|\le500Pk^6/T^4$ 矛盾。于是 $1\le|l|\ll k^2P$，$R=lX$，$L=2lV_0$，其中
$$
 V_0=5JXY+nl(X^2+Y^2),\qquad |V_0|\ll k^8P^2.
$$
固定 $l,J,V_0$ 用 $F=(nl(x^2+y^2)-V_0)^2-25J^2x^2y^2$。该式非零，偏移格上 $|F|\ll k^{16}P^4$。参数至多有 $O(k^{14}P^4)$ 种，由 (4) 每种 $O(k)$ 点。

**情形二，$K\ne0,\ D=0$。** 此时 $S^2=QK$，$K>0$。由 (3) 知 $S$ 是正整数且 $S\le2sY=2S^2M/(KY)$，所以 $R>S\ge Y/(2k^2)$。在 (5) 中 $S\mid U,\ R\mid V$，故 $U=V=0$。于是 $bX^2-cY^2=aK$。这一非零曲线只需 $J,K$ 两参数，偏移值 $O(k^8P)$，由 (4) 共 $O(k^9P^2)$ 点。

**情形三，$DK\ne0,\ \Delta_b\Delta_c=0$。** 例如 $\Delta_b=0$ 时 $D=-d^2$，$1\le d\ll k^2P$ 整数，且 $5CJ+3nK=\pm2ad$。所以 $C\mid3nK$，而 $\gcd(C,3n)\le72$，故 $K$ 至多 $O(k^2P)$ 种，选定符号后 $J$ 已定。$\Delta_c=0$ 同理。再乘 $L$ 的 $O(k^8P^2)$ 种取值，由 (4) 共 $O(k^{13}P^4)$ 点。

**情形四，$DK\ne0,\ \Delta_b,\Delta_c>0$。** 在这里固定 $D,K,J$，不固定 $L$。取 $a(z^2-D)+bz$ 的根 $\sigma$ 距 $S/X$ 最近，取 $a(z^2-D)+cz$ 的根 $\rho$ 距 $R/Y$ 最近。另一根与相应实数的距离至少为根距的一半，故 (5) 给出
$$
 |S/X-\sigma|\ll\frac{k^{10}P^2}{Y^2\sqrt{\Delta_b}},\qquad
 |R/Y-\rho|\ll\frac{k^{10}P^2}{Y^2\sqrt{\Delta_c}} .
$$
每一根绝对值均为 $O(k^2P)$，由根积得 $1/|\sigma|\ll k^2P/|D|$。用 $K/Y^2=R/Y-(S/X)r^2$ 和 $1<r<4$ 得
$$
 \left|r^2-\frac{\rho}{\sigma}\right|\ll \frac{E}{Y^2},\qquad
 E=\frac{k^2P}{|D|}
 \left(k^4P+k^{10}P^2\left(\frac1{\sqrt{\Delta_b}}+\frac1{\sqrt{\Delta_c}}\right)\right).       \tag{6}
$$

在 $T'\le Y<2T'$ 内固定 $g=\gcd(X,Y)$，则 $g^2\mid K$，且不同点给出不同的既约分数 $r$，分母至多 $2T'/g$，故其平方间距至少 $g^2/(4T'^2)$。由 (6) 只有 $O(1+E/g^2)$ 种点。对 $g$ 和至多四对根合计，得每带每个三元组的上界
$$
 O\left(\#\{g\ge1:g^2\mid K\}+E\right).
$$

在 (3) 范围内对 $D,K,J$ 求和。第一项总共 $O(k^{12}P^4)$，用 $\sum_{1\le K\le Z}\#\{g:g^2\mid K\}\le Z\sum_{g\ge1}g^{-2}$。$E$ 括号内第一项贡献 $O(k^{14}P^4\log(kP))$，其中 $D$ 上是调和级数。对最后两项，任意固定 $D\ne0$ 时有
$$
 \sum_{K,J:\,\Delta_b>0}\frac1{\sqrt{\Delta_b}}\ll k^2P\log(kP),
$$
求和限于 (3) 的范围。事实上 $\gcd(5C,3n)\le360$，所以 $b=5CJ+3nK$ 的每个值只出现 $O(k^2P)$ 次。对 $|b|\ll k^6P$ 直接求和，$D>0$ 时单取 $b=0$ 后用调和级数。$D<0$ 时令 $t=2a\sqrt{-D}$，对 $|b|>t$ 的首个绝对值用正整数 $\Delta_b\ge1$，后续用 $\sqrt{\Delta_b}\ge |b|-t$，也只有对数损失。同理可处理 $\Delta_c$。再对 $1/|D|$ 求和，$E$ 余项总共 $O(k^{14}P^4\log^2(kP))$。乘上二进带数即为 (2)。

## 4. 限制

(4) 保留了不同周期之间的因子交叠，一条辅助曲线就能同时控制所有这些点。相反，(6) 只用整数中心的有理间距，甚至不需要实际区间，却能免去一般分支固定 $L$ 的代价。两者用于不同分支。当前的限制是 (1) 随 $Y$ 增长只给 $\lambda_3$ 的上界，(2) 需要下界，因而还没有排除任意高的单个三行候选。本文新增部分尚未形式化。
