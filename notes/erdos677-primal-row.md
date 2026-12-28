# Erdős 677 的整数行、互反四次式和两行独立性

## 1. 结论

沿用[二阶选行 §1–2](erdos677-bent-rows.md)。设 $k\ge5$，互素正整数 $A<B$ 满足 $AB\mid L_{k-1}=\operatorname{lcm}(1,\ldots,k-1)$。记
$$
 K=k^2,\quad C=K-1,\quad n=8(K-4),\quad m_0=5C,\quad d=n-m_0=3(K-9),
 \quad \xi=(B/A)^{1/k},\quad e=[\mathbb Q(\xi):\mathbb Q].
$$
本页 $n$ 是辅助系数，两个区间的起点写为 $m$ 和 $n'$。设 $T\ge k^{24}$，存在满足所引文献中严格五系数条件 $\mathcal C_*$ 的整数中心 $X>Y$，$T\le Y\le2T,\ 1<X/Y<\xi$。不要求先知道这个点。对非零整数行 $(a,b,c)$ 定义
$$
 \begin{aligned}
 F&=a\xi^2+b\xi+c,\\
 W&=2n\xi(\xi^2+1)a+((2n-d)\xi^2+d)b,\\
 l&=\left\|\left(250k^6a/T^4,\ KW/(80T^2),\ 16T^2 F\right)\right\|_2 .
 \end{aligned}
$$
记此格的逐次极小值为 $\lambda_1\le\lambda_2\le\lambda_3$，对偶格的为 $\nu_1\le\nu_2\le\nu_3$。

**定理一（逐行与整带）。** 令 $J=\max(1,T^{1/e}/2048)$，则
$$
 \boxed{\quad l\ge\frac{C J}{400T^3},\qquad
 \lambda_2^2\le\lambda_2\lambda_3<\frac{8\,560\,000\,k^8}{TJ},
 \qquad \nu_1\nu_2>\frac{TJ}{8\,560\,000\,k^8}.\quad}              \tag{1}
$$
特别地，$\lambda_2<2926k^4/\sqrt{TJ}$。若 $\lambda_3\ge1/P$，则 $\nu_2>TJ/(8\,560\,000\,k^8 P)$。由此可以在求出中心前排除违反 (1) 的整带。此前[第三平方 §6](erdos677-third-square.md) 得到 $\lambda_2\lambda_3\ll k^6/\sqrt Y$。新界与旧界的量级之比为 $O(k^2/(\sqrt T J))$。因子 $T^{1/e}$ 的额外收益在 $e$ 很大时可以很小。

**定理二（真实点的平面）。** 令 $M_s=\operatorname{lcm}_{1\le i\le k}(s+i)$，$\ell_s=\prod_i(s+i)/M_s$。假设 $m\ge n'+k,\ M_m=M_{n'}$，取 $X=2m+k+1,\ Y=2n'+k+1,\ A:B=\ell_{n'}:\ell_m$。当 $k\to\infty$ 且 $H=\log m$ 满足 $H/(k\log(2k))\to\infty$ 时，任意两条实现头两个极小值的独立行，经过 §2 的同一个线性映射后，给出的两个整数对仍线性独立。更一般地，对固定 $\epsilon>0$，只须两行独立且 $l_1 l_2\le T^{-1-\epsilon}$。有限形式和正反窗口的联立整除见 §6。

[严格读数](erdos677-short-block.md)和[候选计数](erdos677-count-read.md)给出真碰撞到 $\mathcal C_*$ 的连接。[六频下界](erdos677-sums.md)保证对充分大的 $k$ 可取 $T\ge k^{24}$，所以 (1) 不需要再假定反例有某种特殊形状。六频下界未给出定理二的高度增长，二者的适用范围有差别。本文没有证明任一带中必无候选，也没有证明原猜想。

## 2. 同一个读数的线性和二次约束

把近似读数和实际值同时保留。写
$$
 \begin{gathered}
 N=aX^2+bXY+cY^2,\quad s=C(a+c)-3N,\quad v=Cb,\quad w=C(a-c),\\
 u=ds-nw,\quad j=-dv,\quad h=ds+nw,\\
 D_1=uY-jX,\quad D_2=jY-hX,\quad R=uh-j^2,\quad
 \Sigma=X^2+Y^2,\quad \Delta=X^2-Y^2,\quad L=3\Sigma-2C .
 \end{gathered}                                                     \tag{2}
$$
整数 $N$ 线性依赖于行，即使 $l>1$ 也用实际值。设
$$
 Q=C^2(4n^2ac-d(2n-d)b^2)-((n-d)C(a+c)+3dN)^2
   =d(2n-d)(s^2-v^2)-n^2w^2+6dn sN .
$$
$Q=0$ 时，右边的完全平方含因子 $C^2$，故 $C\mid 3dN$。因 $d=3C-24$，有 $C\mid 72N$，并有 $C\mid u,j,h$。若 $g=\gcd(X,Y)$，则 $Cg\mid D_1,D_2$。

**共同为零的情形。** 若 $D_1=D_2=0$，则
$$
 2dXYs=\Sigma j,\qquad 2nXYw=-\Delta j,\qquad
 -2dnXY L N=(n-d) j\Delta^2 .                                     \tag{3}
$$
前两式来自 $uY=jX,\ jY=hX$，最后一式用 $-LN=s\Sigma+w\Delta+2vXY$。若 $Nj=0$，由 $X>Y>0,\ L>0,\ n>d>0$ 知两者均为零，继而 $s=v=w=0$，只剩零行。代入 $Q$，
$$
 \begin{aligned}
 (2dXY)^2 Q
 &=2d(n-d)\Delta^2 j^2+12d^2 nXY\Sigma jN\\
 &=8 C d^2 n XY jN\ne0 .
 \end{aligned}                                                     \tag{4}
$$
因此非零行在 $Q=0$ 时给出的整数对必非零。这一步无需任何上界。另有 $Nj=XY(au+bj+ch)$，可用 $XY\le |Nj|$ 作独立检查。

## 3. 实数估计与第一层长度界

设 $V=T^2l,\ E=T^2/K,\ Z=400TV$。使用[二阶选行 §2](erdos677-bent-rows.md) 在取整前的线性估计。将实行除以 $l$ 使三个格坐标均至多一，估计后再乘回 $l$，无需约定任意长行也能取整。以 $t=\xi$，有 $1<t<\sqrt 8$，并有
$$
 \begin{gathered}
 |N+(2at+b)C(t-t^{-1})/6|\le l/2,\qquad
 T|tY-X|\le 2K,\qquad
 T^2|C(t^2-1)-6tY(tY-X)|\le16K^2.                               \tag{5}
 \end{gathered}
$$
末项由所引 §2 中 $|u_{\rm old}-t_{\rm old}/c_1|\le t_{\rm old}^2/10$ 得到，此处 $u_{\rm old}=(t-X/Y)/(t-t^{-1}),\ t_{\rm old}=K/Y^2$。由格定义，$|a|\le H_a=lT^4/(250K^3)$，两项的系数比小于 $2t<8$，故 $|b|\le9H_a,\ |c|\le53H_a$，由 (5) 得 $|N|\le20K H_a$。于是
$$
 16K^2|F|\le l,\quad K|W|\le80V,\quad
 K^2\max(|b|,|a+c|,|a-c|)\le EV,\quad K|N|\le EV .
$$
令
$$
 \begin{aligned}
 e_1&=2CtF-[6tN+C(2at+b)(t^2-1)]=2ts+(t^2+1)v\\
 f_1&=C(W-2ntF)=2ntw-d(t^2-1)v.
 \end{aligned}
$$
恰有
$$
 \begin{aligned}
 2t(u-tj)&=de_1-f_1,& 2(j-th)&=-de_1-f_1,\\
 4t^2 Q&=-8dn C^2btF-f_1^2+de_1\,[4t((n-d)C(a+c)+3dN)+de_1].
 \end{aligned}                                                     \tag{6}
$$
用 $|C|\le K,\ |d|,|n|,|n-d|\le8K$ 给出
$$
 \begin{gathered}
 E|de_1|\le104V,\quad |f_1|\le81V,\quad |8dnC^2btF|\le2048V^2,\\
 |4t((n-d)C(a+c)+3dN)|\le640EV,\quad |j|,|h|\le50EV .
 \end{gathered}
$$
例如 $|e_1|\le13l$，$KE l=V$。将 (6) 用于 $D_1=Y(u-tj)+(tY-X)j$ 和 $D_2=Y(j-th)+(tY-X)h$，得
$$
 |Q|\le30000 V^2,\quad |D_i|\le285TV,\quad
 K\max(|j|,|h|)\le TZ/8,\quad T^3|de_1|\le KZ .                   \tag{7}
$$
若 $Z<T$，则 $|Q|<1$，所以 $Q=0$。由 (4) 和公共整除知 $Z\ge C$。若 $Z\ge T$，本来就有 $Z\ge C$。这证明了 (1) 第一层。

## 4. 任意整数三元组和互反四次式

**通用命题。** 暂时忘掉三元组 $(u,j,h)$ 的来源，按 (2) 定义 $R,D_i$，设 $D_1,D_2$ 不同时为零。给定实数 $Z\ge0$，只要求 $|D_i|\le Z$，(7) 最后两界中用
$$
 \omega=t(u+h)-(1+t^2)j
$$
代替 $de_1$。保留 $T\le Y\le2T$ 和 (5) 的两个中心估计。若 $t$ 的本原不可约整式次数 $e\ge3$，首项绝对值至多 $4^e$，所有根的模均在 $(1,4]$，且 $K\le16^e,\ |C|\le K$，则
$$
                           T\le(2048 Z)^e .                         \tag{8}
$$
关键是由两次近似的乘积消掉一阶主项。令 $\beta=j-th$，定义
$$
 G(z)=CR(z^2-1)^2-6z(zD_1-D_2)(D_1-zD_2).
$$
展开或用 (2) 即得
$$
 \begin{aligned}
 G(t)={}&[C(t^2-1)-6tY(tY-X)]\,(t^2-1)R\\
 &-6t[Y\omega(D_1-tD_2)+(tY-X)\beta(tD_1-D_2)] .                  \tag{9}
 \end{aligned}
$$
由 $RY=hD_1-jD_2$ 得 $K|R|\le Z^2/4$。由 $Y\beta=D_2-(tY-X)h$ 得 $T|\beta|\le2Z$。所以
$$
 T^2 |G(t)|\le1000 K Z^2,\qquad |G(z)|\le1000 Z^2\quad(|z|\le4).
$$
第一界可用 $16\cdot17/4+24(2\cdot5+4\cdot5)<1000$，第二界可用 $17^2+24\cdot25<1000$。

**为什么不可能恰好为零。** 在 $z\ne0$ 处，设 $S=z+z^{-1}$，则
$$
 G(z)/z^2=CR(S^2-4)+6D_1D_2 S-6(D_1^2+D_2^2).
$$
不同的根 $z,w$ 若给出相同的 $S$，就有 $zw=1$，违反两者的模都大于一。若某个共轭根使 $G$ 为零，不可约性使全部共轭根均为零点。至少三个不同的 $S$ 迫使二次式恒零，进而 $D_1^2+D_2^2=0$，矛盾。此证法允许 $R=0$，也不需排除 $e=3,4$。以次数四补齐的非零整结式给出
$$
 T^2\le 4^{4e} K(1000 Z^2)^e\le (2048 Z)^{2e},
$$
得到 (8)。

**回到原格。** 因 $\xi^k=B/A$，所有共轭根的模均为 $\xi$，取范数得 $\xi^e$ 有理。故极小多项式为 $z^e-\xi^e$，并由指数的最小性有 $e\mid k$。写 $b_0=k/e$ 和 $\xi^e=B'/A'$ 既约，有 $A=(A')^{b_0},B=(B')^{b_0}$。由 $A\le4^k$ 得 $A'\le4^e$。由 $AB\mid L_{k-1}$ 得 $2^{b_0}\le k-1$，见[次数下界](erdos677-subspace-read.md) §2，故 $e\ge3$。又 $2^b\ge b(b-1)$ 对正整数成立，从 $b=3$ 起归纳即可，因此 $b_0\le e,\ k\le e^2\le4^e$。

若 $Z<T$，由 (6) 和 (2) 有 $\omega=de_1$。现在将 $u,j,h,D_1,D_2,Z$ **同时除以 $C$**。前三个仍是整数，$D_i$ 仍不同时为零，所有线性界随之缩放。由 (8) 得 $Z\ge C T^{1/e}/2048$。若 $Z\ge T$，由 $C\le T^{1-1/e}$ 同样成立。

最后，原格余体积为 $50K^4((2n-d)\xi^2+d)/T^4<5350 K^5/T^4$。[球形体积证明](erdos677-count-read.md)给 $\lambda_1\lambda_2\lambda_3 T^4<10700 K^5$。结合 $K\le 2C$ 得 (1) 的第二界。由原格和对偶格的整数配对，$\lambda_i\nu_{4-i}\ge1$，得到其余结论。

## 5. 正反方向的整除与例外平方

取 $\varepsilon=\pm1$，记
$$
 W_\varepsilon=\gcd(X-\varepsilon Y,3Y^2-C),\quad
 M_\varepsilon=\operatorname{lcm}(Cg,W_\varepsilon),\quad
 D_\varepsilon^*=D_1-\varepsilon D_2.
$$
在 (2) 中同时代入 $x=\varepsilon X,\ y=Y,\ b'=\varepsilon b$，$N,Q,D_1$ 不变，$D_2$ 变为 $\varepsilon D_2$。写
$$
 A_1=C(a+b'+c)-3N,\quad B_1=C(a-b'+c)-3N,\quad w_1=nC(a-c).
$$
于是 $D_\varepsilon^*=d(x+y)A_1-(y-x)w_1$。因 $x\equiv y,\ 3y^2\equiv C\bmod W_\varepsilon$，有 $W_\varepsilon\mid A_1$。所以
$$
 W_\varepsilon\mid D_\varepsilon^*\quad\text{对任意行成立},\qquad
 M_\varepsilon\mid D_\varepsilon^*\quad\text{在 } Q=0\text{ 时成立}.    \tag{10}
$$
由 (4)，若 $Q=0$ 则两个方向中至少一个给出非零整数。结合 (7) 得
$$
 2Z\ge \min(2T,M_+,M_-).
$$

**何时可以将两方向中的较小者改为较大者？** 若 $Q=D_\varepsilon^*=0$，设 $r=(y-x)^2,\ t_0=(x+y)^2$。有
$$
 \begin{aligned}
 2nLN&=-n(t_0 A_1+r B_1)+2(x+y)(y-x)w_1,\\
 Q&=d(2n-d)A_1B_1-w_1^2+3dn(A_1+B_1)N,\qquad (y-x)w_1=d(x+y)A_1 .
 \end{aligned}
$$
消去 $N,w_1$，得到
$$
 P A_1^2-H_1 A_1 rB_1+3n(rB_1)^2=0,\qquad
 \begin{cases}
 P=t_0(3dt_0+3m_0r-4Cd),\\
 H_1=3(n+d)t_0+3m_0r-4C(2n-d).
 \end{cases}
$$
此处 $A_1\ne0$。否则因 $r\ne0$，有 $B_1=w_1=N=0$，行也为零。完成平方，
$$
 (H_1 A_1-6nrB_1)^2=(4CA_1)^2
 [(15XY)^2-30(n\Sigma+\varepsilon dXY)+(2n-d)^2].
$$
一个有理数的平方为整数时该数是整数。因此方括号是某个 $z\in\mathbb Z$ 的平方。令 $b_1=15XY-|z|$，有 $|b_1|\ll K$，因为两平方差除以 $15XY+|z|$ 即可。于是
$$
 30n\Sigma-30(b_1-\varepsilon d)XY+b_1^2-(2n-d)^2=0.                \tag{11}
$$
整二次式 $p(t)=nt^2-(b_1-\varepsilon d)t+n$ 在 $\xi$ 处绝对值 $\ll K^2/T^2$，在全部共轭处 $\ll K$。前者来自 (11) 和 (5)。因 $e\ge3$，结式非零，给出
$$
                         \log T\le (e+1)\log k+O(e).
$$
所以存在绝对常数 $c_0$，在 $\log T>(e+1)\log k+c_0 e$ 时，若 $Q=0$，两个方向必都非零。这时有
$$
 2Z\ge\min(2T,\max(M_+,M_-)).
$$
这里的 $c_0$ 未优化，也未声称每一个 $T\ge k^{24}$ 都已达到这个门槛。

**与整表的对应。** 真碰撞时令 $\tau_i=k+1-2i,\ g_{ij}=\gcd(m+i,n'+j),\ U_{ij}=g_{ij}/\gcd(g_{ij},L_k)$。若 $3\tau_i^2=C$，则在格 $(i,j)$ 满足 $\tau_i=\varepsilon\tau_j$ 时，$2g_{ij}$ 同时整除 $X-\varepsilon Y$ 和 $3Y^2-C$。奇长的中心格还有 $2g_{ii}=g$。各 $U_{ij}$ 两两互素，同一素数在超过 $L_k$ 的层级至多落在一格。记 $\epsilon_k=k\bmod2$，$e_0$ 为正偏移中满足 $3\tau_i^2=C$ 的个数，至多为一。缩放前每一项 $\operatorname{lcm}(g,W_\varepsilon)$ 都含 $\epsilon_k+2e_0$ 个不同格的 $U_{ij}$ 的乘积。由[全表平方和](erdos677-energy.md)得
$$
 \log\operatorname{lcm}(g,W_\varepsilon)
 \ge(\epsilon_k+2e_0)H/k-O(k\sqrt H).
$$
这给出中心和正反特殊格的共同约束。若格子为空或误差过大，优先用 (1)。

## 6. 两条独立行的像

本节先给出不使用渐近条件的估计。记
$$
 p=X/g,\quad q=Y/g,\qquad G_0=\gcd(3X^2-C,3Y^2-C),\quad
 G_1=\gcd(L,\Delta^2),\qquad \eta=\xi-1 .
$$

**核中的最短长度。** 设非零行给出 $D_1=D_2=0$。由 $p,q$ 互素，必有
$$
 (u,j,h)=z(p^2,pq,q^2),\qquad z\in\mathbb Z\setminus\{0\}.
$$
将 (3) 除以 $pq$，得 $L\mid(n-d)z\Delta^2$，因而 $L\mid(n-d)zG_1$，故 $|z|\ge L/((n-d)G_1)$。关键在于这个额外的二次因子。直接计算
$$
 de_1=z(p-\xi q)(\xi p-q).
$$
由[二阶选行 §2](erdos677-bent-rows.md)的下界 $\xi-X/Y\ge(\xi-\xi^{-1})K/(7Y^2)$，有 $|de_1|\ge |z|\eta^2 K/(7g^2)$。另一方面 $|de_1|\le104 K l$。任何非零核行均满足
$$
                   l\ge \frac{L\eta^2}{728(n-d)g^2 G_1}.          \tag{12}
$$

**两行联合。** 对行 $i$ 记像为 $(D_{i1},D_{i2})$。若两行独立但像的行列式为零，先考虑两个像都非零的情况。选择第一行一个非零像坐标，以两行的同一坐标交叉相乘并相减，得到非零核行。由 (7)，其长度至多 $570T^3 l_1l_2$。若有一行本身在核中，用另一行的 $400T^3 l_i\ge C\ge1$，相同的长度上界仍成立。所以
$$
 \boxed{\quad 570T^3 l_1l_2<\frac{L\eta^2}{728(n-d)g^2G_1}
 \quad\Longrightarrow\quad D_{11}D_{22}-D_{12}D_{21}\ne0.\quad}    \tag{13}
$$
当 (13) 成立，令 $M_\pm'=\operatorname{lcm}(g,W_\pm)$，若两行均满足 $Q=0$ 可统一换成 $M_\pm$。由 (10) 对两列取和差可得
$$
 M_+'M_-'\mid 2(D_{11}D_{22}-D_{12}D_{21}),\qquad
 M_+'M_-'\le 4\cdot285^2 T^6l_1l_2 .
$$
与逐行条件不同，即使某一行在某一方向上为零，仍然可以同时用两个模数。整个二维行空间上的映射是单射，适用于该空间中任意多条行。三维全空间必有核，所以不能将这个单射结论无条件扩大到三维。

**为什么高处的真实点满足 (13)。** 假设 $k\to\infty,\ H/(k\log(2k))\to\infty$。有 $\log T=H+O(1)$，$B>A,\ B\le4^k$ 可得 $\eta\ge\exp(-O(k))$。由[一致交数界 §1](erdos677-four-jets.md)，$\max_{i,j}\log g_{ij}=o(H)$。还要检查两个网格外的公因数。写出真实乘积等式
$$
 A X^{\epsilon_k}\prod_{\tau_i>0}(X^2-\tau_i^2)=
 B Y^{\epsilon_k}\prod_{\tau_i>0}(Y^2-\tau_i^2).
$$
奇长时 $g$ 来自中心格，偶长时模 $g$ 直接得到 $g\mid (B-A)\prod_{\tau_i>0}\tau_i^2$。两种情况都有 $\log g=o(H)$。

因 $\gcd(L,\Delta)\mid 2G_0$，有 $G_1\le(2G_0)^2$。若存在 $3\tau_i^2=C$，则
$$
 G_0=3\gcd(X^2-\tau_i^2,Y^2-\tau_i^2)
 \le 3\prod_{\sigma,\rho=\pm1}\gcd(X+\sigma\tau_i,Y+\rho\tau_i).
$$
右边仅四个完整格的两倍公因数参与乘积。否则，在乘积等式的每个二次因子前乘 $3$，模 $G_0$ 得
$$
 G_0\mid(A X^{\epsilon_k}-B Y^{\epsilon_k})
               \prod_{\tau_i>0}(C-3\tau_i^2).
$$
奇长乘以 $3(AX+BY)$ 再取模，偶长直接使用，均得到 $G_0\mid C(B^2-A^2)\prod_{\tau_i>0}(C-3\tau_i^2)$，右边非零且对数绝对值为 $O(k\log(2k))$。因此 $\log G_1=o(H)$。这是[联合 Pell 式 §6](erdos677-pell-joint.md)的配对约分在此处所需的较弱版本。

现在 (12) 的右边为 $T^{2-o(1)}$，而在 $l_1l_2\le T^{-1-\epsilon}$ 时 (13) 左边至多为 $570T^{2-\epsilon}$，故有定理二。特别地，由 $\lambda_1\lambda_2\le(\lambda_1\lambda_2\lambda_3)^{2/3}$，前两极小值之积为 $O(k^{20/3}T^{-8/3})$，确在范围内。

另一条证明可用[曲线束高度 §7](erdos677-anchor-curve.md)式 (16)。取中心坐标的齐次变量 $X,Y,Z_0$，分别用 $(X,Y)$ 和 $(\Delta^2,Z_0^2(3\Sigma-2CZ_0^2))$。两对都互素，换回起点齐次坐标后仍互素，次数为一和四，系数高度 $O(\log k)$。这也给 $\log g,\log G_1=o(H)$，但需要 $H/(k^2\log(2k))\to\infty$。在更低处，按实际偏移拆因子保留了额外信息。

## 7. 从任意短行消去中心，保留同一个判别式

以下说明要将 (1) 中 $1/e$ 换成固定正数，还可以把障碍集中到哪里。对本节取
$$
 Z_0=400T^3 l,\qquad V_0=Z_0/C .
$$
若 $Z_0\ge T/32$ 已有 $l\ge1/(12800T^2)$。下面假设 $Z_0<T/32$。由 §3 有 $Q=0$。为避免反复写分母，本节将 $u,j,h,D_1,D_2$ 全部除以 $C$ 后仍用原字母，$R=uh-j^2$ 相应除以 $C^2$，令 $S=u+h$。由 §2、§4 这些数均为整数，且
$$
 (D_1,D_2)\ne(0,0),\quad |D_i|\le V_0,\quad
 K|R|\le V_0^2/4,\quad |\xi S-(\xi^2+1)j|\le K V_0/T^3 .
$$

**先排除 $R=0$。** 若 $uh=j^2$，有 $(u,j,h)=z(p_0^2,p_0q_0,q_0^2)$，其中 $z,p_0,q_0$ 是整数。$j\ne0$ 时约分 $u/j=p_0/q_0$ 再用互素性，$j=0$ 时取坐标轴即可。令 $b=p_0Y-q_0X$，则 $(D_1,D_2)=zb(p_0,q_0)$，故 $zb\ne0$ 且 $|p_0|,|q_0|,|b|\le V_0$。若 $p_0X-q_0Y=0$，则 $b=(p_0-q_0)(X+Y)$，与 $0<|b|<T$ 矛盾。现在两个整数 $p_0Y-q_0X,\ p_0X-q_0Y$ 均非零。由 $16 K V_0<T$ 和 (5)，两个实数 $Y(p_0-\xi q_0),Y(\xi p_0-q_0)$ 与它们分别相差至多 $2KV_0/T<1/2$。所以
$$
 K V_0\ge T^3|z(p_0-\xi q_0)(\xi p_0-q_0)|\ge T/16,
$$
矛盾。这给出对任意 $k$ 的零行列式长度界。

**精确消元。** 令
$$
 U=2CR+3(D_1^2+D_2^2),\qquad
 \Pi=(4CR+6D_1^2)(4CR+6D_2^2)=(6D_1D_2)^2+8CRU.
$$
$\Pi$ 正是 §4 互反式降为二次式 $CR s^2+6D_1D_2 s-2U$ 后的判别式。这里用到 $Q=0$ 的全部等式。先在未除以 $C$ 的记号下计算
$$
 \begin{aligned}
 2dnSCa&=dh^2+(2n-d)j^2,\qquad 2dnSCc=du^2+(2n-d)j^2,\\
 6dnSN&=-(n-d)(u-h)^2-2(2n-d)R.
 \end{aligned}
$$
三式左右之差分别为 $dQ,dQ,2dQ$。将 $N=aX^2+bXY+cY^2$ 代入，得
$$
 C(n-d)(u-h)^2+2C(2n-d)R+3d(D_1^2+D_2^2)=6(n-d)j(XD_1-YD_2).
$$
乘以 $R$，用 $RX=jD_1-uD_2,\ RY=hD_1-jD_2$，再用 $n-d=5C$。此时方程对三元组齐次，回到已除以 $C$ 的记号，得到
$$
             5C(CR S^2+6D_1D_2 j S-2Uj^2)=-d R U.                  \tag{14}
$$
这一步没有除以 $S,R,j$。特别是 (9) 给出的近似二次关系，在有理输入 $S/j$ 处有精确余项。完成平方得两条共用 $j$ 的方程
$$
 \boxed{\quad 5(2CRS+6D_1D_2 j)^2+4dR^2 U=5\Pi j^2,\qquad
          S^2-4j^2=(u-h)^2+4R .\quad}                              \tag{15}
$$

**检查非退化。** 若 $j=0$，由 $|D_2|=|h|X<T$ 得 $h=0$，与 $R\ne0$ 矛盾。又
$$
 |\xi S-(\xi^2+1)j|\le K V_0/T^3 <1/(16T^2)<(\xi-1)^2|j|.
$$
末步用 $X-Y\ge1$。故 $|S|>2|j|$。若 $U=0$，(14) 给 $|S|/|j|=4|D_1D_2|/(D_1^2+D_2^2)\le2$，矛盾。因此 $U\ne0$。当 $U<0$，$\Pi$ 两因子都为负。当 $U>0$，(15) 第一式的左边为正。因此总有 $\Pi>0$。

**完全平方分支的固定指数。** 若 $\Pi=v_0^2$，则 $|v_0|\ge1$，(15) 中的两平方之差为非零整数乘积。两因子至少一个的绝对值不小于 $|v_0 j|$，另一个至少为一。所以
$$
             5|v_0 j|\le 4d R^2|U|.
$$
由 $X>Y$ 和 $D_2=jY-hX$ 得 $|h|\le |j|+V_0/T\le2|j|$，故 $T|R|\le3|j|V_0$。使用 $|U|\le 7V_0^2,\ d\le3K$，有
$$
         T\le\frac{12d|R U|V_0}{5|v_0|}\le 13 V_0^5 .               \tag{16}
$$
若还满足 $R U>0$，则 $|v_0|\ge\sqrt{8C|RU|}$，因此 $|RU|/|v_0|\le V_0^2/K$，得 $T\le8V_0^3$。可见完全平方的情形不必依赖 $e$ 来取得幂次节省。特别地，$D_1=\pm D_2$ 自动使 $\Pi$ 为平方。这里对行长度的限制和 §5 的绝对高度上限可以同时使用。

**合并结论。** 若一条非零行满足
$$
                    l< \frac{C}{400T^3}(T/13)^{1/5},                \tag{17}
$$
则由 $T\ge k^{24}$ 得 $Z_0<T/32$，所以 $Q=0,\ R\ne0,\ U\ne0$，且 $\Pi$ 为正非平方数。(15) 必须联立成立。若最短行不满足 (17)，在 (1) 中可直接把 $J$ 换为 $\max(J,(T/13)^{1/5})$。这是两种可能性之间的分界，尚未证明每个候选都在后一种情形。

## 8. 同一门槛下的两个不同平方类

(17) 还强迫互反四次式在有理数上不可约，根生成全实双二次域。下面的推导也给出这一点的具体算术含义。仍用 §7 的规范化记号，令
$$
 A_i=4CR+6D_i^2,\quad b_i=6A_i,\quad
 P_i=D_i S-2D_{3-i}j\quad(i=1,2),\qquad w_0=u-h .
$$
两项 $A_i$ 与周期系数 $A$ 无关。由 (14) 和 (15) 可得
$$
 \boxed{\quad
 (6P_i)^2-b_i w_0^2=24R\left(A_i+\frac d{5C}U\right),\qquad
 D_2P_1-D_1P_2=2(D_1^2-D_2^2)j .\quad}                           \tag{18}
$$
左边总是整数，在使用时也可以先将等式乘以 $5C$。两条平方方程的右边绝对值都不超过 $336|R|V_0^2$，因为 $|A_i|,|U|\le7V_0^2$ 且 $0<d<5C$。

**符号与分裂。** 已知 $A_1 A_2=\Pi$ 为正非平方数，故两者同号且 $D_1^2\ne D_2^2$。若某个 $b_i$ 为负，则 (18) 是平方和，给出 $|w_0|\le336|R|V_0^2$。若某个 $b_i$ 为正平方数，则 $A_i>0$ 推出 $U>0$，因为 $2U=A_i+6D_{3-i}^2$。于是其右边非零。分解平方差，两个整数因子中的较大绝对值至少为 $\sqrt{b_i}|w_0|$，也给出同一上界。

**共同分母的下界。** 由 $K|R|\le V_0^2/4$ 知 $V_0\ge1$。不论符号，对两个 $i$ 同时使用 (18) 和 $|b_i|\le42V_0^2$，得到
$$
 36P_i^2\le42V_0^2 w_0^2+336|R|V_0^2,
 \qquad |P_i|\le2V_0|w_0|+4\sqrt{|R|}V_0.
$$
因为 $|D_1^2-D_2^2|\ge |D_1|+|D_2|>0$，(18) 的第二式给出 $|j|\le\max_i |P_i|$。故
$$
 T|R|\le3|j|V_0\le 6V_0^2|w_0|+12\sqrt{|R|}V_0^2 .
$$
在 (17) 下，$T>4032 V_0^4$，因为 $T\ge5^{24}$ 且 $5^{24}\cdot 13^4>4032^5$。由 $|R|\ge1$ 得
$$
                |w_0|\ge\frac{T|R|}{12V_0^2}>336|R|V_0^2 .          \tag{19}
$$
这排除了上一段的负数和正平方两种情况。综上，
$$
                   b_1,b_2>0,\qquad b_1,b_2,b_1 b_2\notin\mathbb Q^{\times 2}.
$$
最后一项用 $b_1b_2=36\Pi$。这也使 $U$ 为正，(18) 两个右边都非零。

因此同时有两个分母相同的有理近似
$$
 \left|\frac{|6P_i|}{|w_0|}-\sqrt{b_i}\right|
 \le\frac{336|R|V_0^2}{\sqrt{b_i}\,w_0^2}\qquad(i=1,2).
$$
根号内的数和误差常数都可以随候选改变。不能把固定目标的非一致逼近定理当作这里的统一排除。

**四次式的域。** 直接展开有
$$
 [6(D_i(z^2+1)-2D_{3-i}z)]^2-b_i(z^2-1)^2=-24G(z).
$$
由于 $D_1^2\ne D_2^2$，有 $G(1)G(-1)\ne0$。任一根 $\alpha$ 给出的 $\mathbb Q(\alpha)$ 都含 $\sqrt{b_1},\sqrt{b_2}$，两者生成次数四的域。又 $CR\ne0$，故 $G$ 恰为四次且不可约，$\mathbb Q(\alpha)=\mathbb Q(\sqrt{b_1},\sqrt{b_2})$。这一结论控制辅助式的根，不能据此宣称 $\xi$ 属于这个域。事实上 §4 已证 $G(\xi)\ne0$。

## 9. 复盘、来源与核验范围

**路线选择。** [上轮的曲线束问题](erdos677-anchor-curve.md)要求两条独立的低高度基式。若直接用两个短对偶向量，从 (1) 看，要付出大于 $TJ/(8\,560\,000\,k^8)$ 的长度乘积。原设想中两者都只有 $k$ 的固定幂大小的情形，已被[第三平方 §6](erdos677-third-square.md)排除。本次给出更大的定量代价，仍未排除取出内容或消元后能降高的构造。于是转向一条原格行，把实际读数 $N$ 同时用于 $Q$ 和两个方向。整除、行列式和结式在 (9) 处会合，(14) 又给出同一二次式的精确整数版本。另一条独立路线只利用高处的真碰撞来约束核，用配对和一致交数将曲线束的适用门槛降低，得到 (13)。

**剩余任务。** 已有严格带候选的恢复和唯一性，又得到了求根前的必要条件 (1)。不能据此判断每一组 $k,A,B,T$ 的带都失败。尤其 (17) 是对一条格行的额外要求，Minkowski 的一般上界仅给 $\lambda_1\ll k^{10/3}T^{-4/3}$，无法强迫 (17)。固定合法周期比时也有[允许空带的极小值障碍 §7](erdos677-cell-projection.md)。下一步可以同时用两个不同的信息源。

* 在 (17) 内，(18) 有相同的 $w_0$ 和受限的两个右端。除了普通的两个平方，还要保留 $RX=jD_1-uD_2,\ RY=hD_1-jD_2$ 与格点整除。可先比较 $w_0$ 的下界和两个实二次域中同时出现的近似。单独分别解平方方程丢掉线性关系和同一个中心。
* 在 (17) 外，已有更强的极小值乘积上界，仍缺足以排除候选的反向界。应优先检查 (13) 中非零行列式在更多实际偏移格上的赋值，尤其在 $H/(k\log k)$ 不大时能否直接用 (12) 的有限公因数代替渐近估计。只用 $X=\pm Y$ 的模数通常达不到 $T^6 l_1l_2$ 的量级。

**复用。** 延用所引各节的显式斜率界、中心展开、格体积、全表能量和配对约分。另检索了本地 Mathlib、参考库及 alphaXiv 中的连续区间最小公倍数、逐次极小值、二次型与丢番图逼近。未从检索结果确认有现成定理能直接处理 (2) 中同一读数和 (18) 的联合约束，不据此主张首创性。直接使用 Mathlib 的 Polynomial.resultant_eq_prod_eval、resultant_map_map、不可约多项式的可分性及根多重集，未引入新的外部理论依赖。

**机器核验。** 以下均为项目自行陈述，链接为源码。

| 模块 | 已核验的步骤 |
|---|---|
| [PrimalAxis](../LeanSmallProblems/Erdos677/PrimalAxis.lean)、[PrimalBend](../LeanSmallProblems/Erdos677/PrimalBend.lean)、[PrimalDivisor](../LeanSmallProblems/Erdos677/PrimalDivisor.lean)、[PrimalKernel](../LeanSmallProblems/Erdos677/PrimalKernel.lean) | (2)–(4)、(6)、公共整除、整数乘积和零值排除 |
| [PrimalEstimate](../LeanSmallProblems/Erdos677/PrimalEstimate.lean)、[PrimalBound](../LeanSmallProblems/Erdos677/PrimalBound.lean)、[PrimalScale](../LeanSmallProblems/Erdos677/PrimalScale.lean)、[PrimalRow](../LeanSmallProblems/Erdos677/PrimalRow.lean) | 由逐行误差假设推出 (7) 的估计、$400T^3l\ge C$，给定体积不等式后推出不带 $J$ 的乘积界 |
| [PrimalTrace](../LeanSmallProblems/Erdos677/PrimalTrace.lean)、[PrimalError](../LeanSmallProblems/Erdos677/PrimalError.lean)、[PrimalOrbit](../LeanSmallProblems/Erdos677/PrimalOrbit.lean) | (9)、互反降次、误差估计、三个不同根排除 |
| [PrimalNorm](../LeanSmallProblems/Erdos677/PrimalNorm.lean)、[PrimalField](../LeanSmallProblems/Erdos677/PrimalField.lean)、[PrimalGain](../LeanSmallProblems/Erdos677/PrimalGain.lean) | 结式下界、同一不可约式上由一根消失推出全体消失的反证、规范化非零轴的存在，以及给定整数三元组、带误差与不可约多项式数据后的 (8)，见 PrimalGain.direction |
| [PrimalWindow](../LeanSmallProblems/Erdos677/PrimalWindow.lean)、[PrimalDisc](../LeanSmallProblems/Erdos677/PrimalDisc.lean) | 两个方向的整除、反号换元、退化时整平方的消元 |
| [PrimalPlane](../LeanSmallProblems/Erdos677/PrimalPlane.lean)、[PrimalFlat](../LeanSmallProblems/Erdos677/PrimalFlat.lean) | 核参数化、公因数和线性组合、零行列式参数化与给定两个整数间隔后的长度界 |
| [PrimalPell](../LeanSmallProblems/Erdos677/PrimalPell.lean)、[PrimalSplit](../LeanSmallProblems/Erdos677/PrimalSplit.lean)、[PrimalTwin](../LeanSmallProblems/Erdos677/PrimalTwin.lean) | 消元、平方恒等式、判别式符号、平方分支的因子下界与给定有限界后的 (16)、(18) 及四次式的两个平方恒等式 |

21 个新模块共 102 条公开定理，均加入 [All](../LeanSmallProblems/Erdos677/All.lean)。目标构建为 LeanSmallProblems.Erdos677.All。Lean MCP 的 lean_diagnostic_messages 检查各新模块与入口，完整返回且诊断项为空。逐条检查公理仅用 propext、Classical.choice、Quot.sound。MCP 退出清理另有 Event loop is closed 消息，发生在结果返回后。总入口仍有[原题](../LeanSmallProblems/Erdos677.lean)第 64 行占位警告，新定理不依赖它。

从实际碰撞到展开与格坐标界、从具体周期到极小多项式全部输入、归一化后的整套拼接、Minkowski 与对偶换算、(11) 后的高度估计、(12)–(13) 的完整长度及渐近论证、§7–8 的分支合并和双二次域结论仍为纸笔证明。
