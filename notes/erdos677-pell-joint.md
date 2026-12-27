# Erdős 677 的共同平方类和两条有理二次曲线

本页把[联立 Pell 方程](erdos677-small-dual.md)与[第三逐次极小值估计](erdos677-curve-step.md)放在一起。下文的整数平方刚性、同类必要条件、两个例外和二次消元有 Lean 证明，代入、分母、解析估计、计数及对原题的应用为纸笔推导。

## 1. 结论和量词

沿用上述两页的整数严格五系数候选，$k\ge5,\ T\ge k^{24},\ T\le Y\le2T,\ 1<X/Y<\xi=(B/A)^{1/k}<4$。$A<B$ 为互素正整数，$AB\mid L_{k-1}$。以 $\lambda_3$ 表示同一高度带上格的第三逐次极小值。任取实数 $P\ge1$ 满足 $\lambda_3\ge 1/P$，取前两条极小行的叉积。令
$$
 \begin{gathered}
 C=k^2-1,\quad n=8(k^2-4),\quad a=Cn,\quad
 b=5CJ+3nK,\quad c=5CJ-3nK,\\
 \delta=4a^2D,\qquad p=b^2+\delta,\quad q=c^2+\delta .
 \end{gathered}
$$
这里 $p,q$ 是两个判别式，均不要求为素数。假设
$$
 DK\ne0,\qquad p,q>0,\qquad pq\text{ 是平方},\qquad
 Y>C_1 k^{89}P^{25/2} .                                           \tag{1}
$$
$C_1$ 可取充分大的绝对常数。则必有 $D>0$。按 $U,V$（见下文）有以下限制。

| 分支 | 必须满足的关系 | 高度上界 |
|---|---|---|
| $p,q$ 都是平方 | $U=V=J=0$ | 真实碰撞满足 $2\log Y\le k\log k+3\log P+O(k)$ |
| 都非平方，$qU=pV$ | $J=0,\ 3L=-4CnD$ | 严格候选满足 $\log Y\le\frac12 k\log k+O(k)$ |
| 都非平方，$qU=-pV$ | $J\ne0,\ 5CJ^2=9nK^2+4C^2nD,\ CL=-3nK^2$ | 严格候选满足 $\log Y\le k\log k+O(k)$ |

后两支还要求同一个有理数 $l=i/s$ 满足具体二次方程和分母限制。它们合起来跨所有 $A:B$、所有带及所有可取的 $P$，总共至多 $k^{3+o(1)}$ 个**真实碰撞**。这里计数去掉了 $P$ 的依赖。由[分母加强](erdos677-conic-denom.md)，$P=1$ 时负号分支的高度系数进一步降至 $4/5$，见 §5。

例如令 $P=Y^\theta,\ 0\le\theta<2/25$ 固定。由[六频下界](erdos677-sums.md)，充分大 $k$ 的真碰撞自动满足 (1) 的高度条件。这时对 $\lambda_3\ge Y^{-\theta}$，表中三支统一给出 $\log Y\le k\log k+O_\theta(k)$。也就是说，若 $\log Y\ge(1+\epsilon) k\log k$，则在 $DK\ne0,\ p,q>0$ 下，充分大 $k$ 必有 $\lambda_3<Y^{-\theta}$ 或 $pq$ 非平方。该结论包括缺第三条短行的情形，且允许一部分有三条短行的候选。它没有排除不同平方类或极小值更小的情形。以下只使用上文的逐次极小值估计，不使用那里的计数结论来推导高度。

## 2. 两个整二次式同时取平方值

设 $A_0$ 为正整数，$B_1,C_1',B_2,C_2'$ 为整数，$B_1^2\ne4A_0 C_1'$。设
$$
 H=2(1+|B_1|+|C_1'|+|B_2|+|C_2'|),\qquad
 F(H)=(H+H^2)^2+4H^3+2H .
$$
若在同一整数 $Z$ 处
$$
 P_j^2=A_0 Z^2+B_j Z+C_j'\quad (j=1,2),\qquad |Z|>F(H),
$$
其中 $P_j$ 都是整数，则 $B_1=B_2,\ C_1'=C_2'$。门槛与共同首项大小无关。

事实上令 $h=|P_2|-|P_1|$。因 $2|P_1|\ge|Z|$，作平方差得 $|h|\le H$。写 $u=B_2-B_1,\ v=C_2'-C_1'-h^2$，有
$$
 (uZ+v)^2=4h^2(A_0 Z^2+B_1 Z+C_1').
$$
两边之差的常数项和一次项绝对值均至多 $F(H)$。先模 $Z$ 再除以 $Z$，两项依次为零，二次项也为零。比较判别式得 $h=0$，进而 $u=v=0$。这个引理是 Runge 方法中取无穷远主部的初等形式。若去掉非零判别式假设，$Z^2$ 与 $(Z+1)^2$ 已给出反例。

## 3. 从八次消元回到一个整数 Z

取[联立 Pell 方程 §1–2](erdos677-small-dual.md)的 $D,K,J,L,R,S$，具体满足
$$
 \begin{aligned}
 2U&=CL-nKJ-bK,\qquad 2V=CL+nKJ+cK,\\
 a(S^2-DX^2)+bSX&=U,\qquad a(R^2-DY^2)+cRY=V,\qquad RY-SX=K.
 \end{aligned}                                                     \tag{2}
$$
有 $V-U=(n+5C)KJ$。由[第三极小值缩放](erdos677-curve-step.md)式 (3)，
$$
 |D|\ll k^4P^2,\quad |K|+|J|\ll k^4P,\quad |L|\ll k^8P^2,\quad
 |b|+|c|\ll k^6P,\quad |U|+|V|\ll k^{10}P^2,\quad p+q\ll k^{12}P^2 .
$$
先处理非平方分支。因 $(2aS+bX)^2-pX^2=4aU$，有 $U\ne0$，同理 $V\ne0$。令
$$
 Z=SX,\quad E=a(S^2+DX^2),\qquad G=a(R^2+DY^2).
$$
将 (2) 配方，得
$$
 E^2=pZ^2-2bUZ+U^2,\qquad
 G^2=q(Z+K)^2-2cV(Z+K)+V^2.                                      \tag{3}
$$
令 $d^2=pq$。比较 $(dE)^2$ 和 $(pG)^2$，共同首项为 $p^2q$，一次及常数系数分别是
$$
 (-2pqbU,\ pqU^2),\qquad(2p^2(qK-cV),\ p^2(qK^2-2cVK+V^2)).
$$
第一式的判别式为 $-16p^2q^2 a^2 DU^2\ne0$。§2 的 $H\ll k^{44}P^6$。由 (2) 有
$1\le|D|\le |S/X|^2+|b/a|\cdot|S/X|+|U|/(aX^2)$，故 $|S/X|\gg (k^2P)^{-1}$。于是 (1) 保证 $|Z|\gg Y^2/(k^2P)>F(H)$，最后一个严格比较通过放大 (1) 的常数实现。因此
$$
 qbU=p(cV-qK),\qquad qU^2=p(qK^2-2cVK+V^2).
$$
消去 $K$ 得 $\delta(q^2U^2-p^2V^2)=0$。取 $\varepsilon\in\{1,-1\}$ 使
$$
 qU=\varepsilon pV,\qquad (\varepsilon c-b)U=pK.                    \tag{4}
$$
正号时 $(c-b)(V-U)=(q-p)K$，代入 $V-U$ 即 $(n-5C)J=0$，而 $n-5C=3(k^2-9)>0$。负号时 $(c+b)(V-U)=(q+p)K$，得到表中的 $D$ 关系，且 $c+b\ne0$。最后将 (4) 代回 $2U$ 即得表中的两个 $L$ 关系。以上分支限制也可以直接用 §2 的显式 $F(H)$ 检验，无需预先确定 (1) 的常数。

## 4. 从重合读数恢复中心二次曲线

置 $u=U/p,\ T_0=Z-bu$。由 (4) 有 $V/q=\varepsilon u$ 以及 $Z+K-cV/q=T_0$，故
$$
 E^2=p(T_0^2+\delta u^2),\qquad G^2=q(T_0^2+\delta u^2).
$$
取有理数 $\eta$ 使 $G=\eta E,\ p\eta^2=q$。当 $E=G=0$ 时任取一号即可。令
$$
 r=(p\eta-bc)/\delta,\quad g=2au,\quad P_0=E/(2aD),\quad T_1=T_0/(2aD).
$$
这里 $g$ 是本节的平移常数。由于 $E=2aDX^2-bZ+U$，有
$$
 x=X^2+g=P_0+bT_1,\quad y=Y^2+\varepsilon g=\eta P_0+cT_1,\quad
 \delta P_0^2=p(\delta T_1^2+g^2).
$$
计算 $p(y-\eta x)^2-(cx-by)^2$，并利用 $(\delta r)^2-\delta^2=p(c-\eta b)^2$，得到
$$
 x^2+y^2-2rxy=(1-r^2)g^2,\qquad
 [Y^2+\varepsilon X^2+g(\varepsilon-r)]^2=2(r+\varepsilon)X^2Y^2 .
$$
无须假设 $c-\eta b\ne0$。取左侧括号除以 $2XY$ 为 $l$。于是
$$
 2l^2=r+\varepsilon,\qquad
 \boxed{Y^2+\varepsilon X^2-2lXY=4au(l^2-\varepsilon)},\qquad
 \delta(r^2-1)+2bcr=b^2+c^2 .                                    \tag{5}
$$
最后一式由 $(\delta r+bc)^2=pq$ 展开。先用 $|\delta|\gg k^8$ 得 $|r|\ll k^4P^2$，又 $|g|\ll k^{14}P^2$，由 $l$ 的定义和 (1) 得 $|l|\ll1$。写 $l=i/s$ 既约，$s>0$。

**正号。** 由 (4)，$4au=-2C/3$，所以
$$
 3s^2(Y^2+X^2)-6isXY=-2C(i^2-s^2),\qquad s\mid2C .
$$
由 $X>Y$ 及 (1) 得 $l>1$。事实上若 $-1\le l\le1$，把左边写成 $3s^2((X-Y)^2+2(1-l)XY)$，即使去掉平方项也不可能在 $l<1$ 时小至右端，$l=1$ 也不可能。若 $l<-1$，两端异号。此时 $c=-b,\ p=q$，$\eta=-1$ 会使 $r=-1,\ l=0$，故 $\eta=1$，从而 $l^2=1+b^2/\delta$，必有 $D>0$。

**负号。** 由 (4)，$4au=-2nK/(5J)$。令 $r=2l^2+1$，将表中的 $D$ 关系代入 (5) 最后一式，得到
$$
 \begin{aligned}
 9n^2K^2(l^2+1)^2 &= 5CJ^2l^2[n(l^2+1)+5C],\\
 4Cn^2D(l^2+1)^2 &= 5J^2[(n-5C)l^2+n].
 \end{aligned}                                                     \tag{6}
$$
所以 $l\ne0,\ D>0$，并有有理数
$$
 b_0=\frac{3nK(i^2+s^2)}{Ji},\qquad b_0^2=5C[n(i^2+s^2)+5Cs^2].
$$
平方为整数，故 $b_0$ 本身为整数。中心等式成为
$$
 15s^2(Y^2-X^2)-30isXY+2b_0i=0.
$$
于是 $s\mid2b_0$，结合 $b_0^2$ 的式子及 $(i,s)=1$ 得 $s^2\mid20Cn$。这里还有一条局部排除条件。若奇素数 $\ell\equiv3\bmod4$ 整除 $C$ 且 $\ell\nmid 5n$，则 $\ell\nmid i^2+s^2$，故 $\nu_\ell(C)$ 必须是偶数。

## 5. 高度与跨周期的总数

两种情况下都有 $s=O(k^2)$。令 $z=X/Y$，
$$
 M=\frac C6(\xi-\xi^{-1}),\qquad z=\xi-M/Y^2+O(k^4/Y^4)
$$
由[二阶选行](erdos677-bent-rows.md)的严格读数成立。

正号时置 $f(t)=t^2-2lt+1$。由 (5) 知 $f(z)=-2C(l^2-1)/(3Y^2)$。故 $l=\alpha+O(k^2/Y^2)$，其中 $\alpha=(\xi+\xi^{-1})/2$。因此
$$
 f(\xi)=\frac{2(\xi-l)M-2C(l^2-1)/3}{Y^2}+O(k^4/Y^4)
       =O(k^4/Y^4).
$$
最后一步用了 $2(\xi-\alpha)M=2C(\alpha^2-1)/3$。精度的提高来自中心修正，单用齐次首项无法得到这一步。负号时取 $f(t)=t^2+2lt-1$。由 $|b_0|\ll k^2s$ 及负号中心等式，$f(z)=O(k^2/Y^2)$，故 $f(\xi)=O(k^2/Y^2)$。

依[周期系数的次数](erdos677-subspace-read.md)，$\xi$ 的本原极小多项式次数 $3\le e\le k$，首项系数至多 $A$，所有共轭根的模为 $\xi<4$。与整多项式 $sf$ 取结式，因次数知结式非零，故对绝对常数 $c_1$，
$$
 1\le A^2(c_1 s)^e |f(\xi)|,\qquad
 \log Y\le
 \begin{cases}
 (e/4)\log s+O(k)&(\varepsilon=1),\\
 (e/2)\log s+O(k)&(\varepsilon=-1).
 \end{cases}                                                       \tag{7}
$$
这证明表中的两个高度界。

计数时 $s$ 只能是 $2C$ 或 $20Cn$ 的约数，只有 $k^{o(1)}$ 种取值。每个 $s$ 有 $O(s)$ 个分子，负号再为 $b_0$ 选符号即可。两个中心式各除以 $s$，所得整二次式 $F$ 的偏移格值均为 $O(k^4)$。取 $F(x,y)F(-x,y)$，在两坐标独立变号下不变，格值 $O(k^8)$。由[曲线合计式 (4)](erdos677-curve-step.md)（取 $H_0=24\log k,\ \Lambda=1$），每条曲线在所有周期上合计只有 $O(k)$ 个真实碰撞。合计即为 $k^{3+o(1)}$。该计数不涉及下一节的有理根分支。

负号分支还可用[原叉积的整性](erdos677-conic-denom.md)得 $s^5\ll Cn|J|$，于是 (7) 进一步给出
$$
 \log Y\le \min\left\{e\log k,\ \tfrac45 e\log k+\tfrac1{10}e\log P\right\}+O(k).
$$
因此 $P=1$ 时表中三支的统一主项系数可降至 $4/5$。

## 6. 两个判别式都是正平方

由 (1) 有 $4a|U|,4a|V|<Y$。把 $(2aS+bX)^2-pX^2=4aU$ 的左侧分解为两个整数因子，差的绝对值至少为 $2X$，故 $U=0$。同理 $V=0$，从而 $J=0,\ b=-c=3nK$。现在
$$
 \sigma=S/X,\qquad \rho=R/Y,\qquad
 \sigma^2+(b/a)\sigma-D=0,\quad \rho^2-(b/a)\rho-D=0 .
$$
$\sigma$ 和 $-\rho$ 是同一方程的根。若 $\sigma=-\rho$，则 $|K|=|\sigma|(X^2+Y^2)$，与 $|\sigma|\gg1/(k^2P)$ 和 (1) 矛盾。因此 $\rho-\sigma=b/a=3K/C,\ \sigma\rho=D$。用 $\rho Y^2-\sigma X^2=K$ 得
$$
 \frac{3X^2-C}{3Y^2-C}=\frac{\rho}{\sigma}=\frac{R_0}{S_0}>1,\qquad
 (R_0,S_0)=1,\quad R_0,S_0\ll k^6P .
$$
这里分母界直接来自二次公式，且 $D>0$。

对真实碰撞，沿用[配对约分](erdos677-small-dual.md) §5，将那里的 $6$ 换成 $3$。记 $\tau_j=k+1-2j,\ G_0=\gcd(3X^2-C,3Y^2-C)$。令 $e_0$ 是满足 $\tau_j>0,\ 3\tau_j^2=C$ 的项数，至多为一，取 $A'=A R_0^{e_0},\ B'=B S_0^{e_0}$。若存在该项，先在配对后的乘积等式中约去它的公因数 $G_0$。令
$$
 \mathcal L=\operatorname{lcm}_{\tau_j>0,\ 3\tau_j^2\ne C}|C-3\tau_j^2|,
 \qquad G'=G_0/\gcd(G_0,\mathcal L).
$$
对其余各对因子 $3X^2-3\tau_j^2$ 和 $3Y^2-3\tau_j^2$ 各除以 $\gcd(G_0,C-3\tau_j^2)$，在模 $G'$ 意义下成为相同的单位。故 $G'\mid A'X^{k\bmod 2}-B'Y^{k\bmod 2}$。奇长时平方再乘 $3$，偶长时直接使用，均得 $G'\mid C(B'^2-A'^2)$。因 $1<R_0/S_0<z^4<\xi^k=B/A$，右端严格正。其中第一处上界由 $R_0/S_0=1+(z^2-1)/(1-C/(3Y^2))$ 得到。由此
$$
 2Y^2<S_0G_0\le S_0\mathcal L C B'^2
 \ll (k^6P)^3(3k^2)^{\lfloor k/2\rfloor} k^2\,16^k .
$$
这证明余下的高度界。

## 7. 对原题的推进和边界

本页从同一位置的两个平方值推出系数刚性，继而用原中心的整数性限制分母。它和[偏移格的最高幂估计](erdos677-weil.md)都从 (2) 出发，前者利用相同平方类，后者可以在不同平方类上使用。两式各自可解，不能代替同一 $Z$ 上的联立条件。相反，若 $pq$ 非平方，两个首项无法分别乘以非零整数的平方变为相等，§2 的证明确实缺少假设。若 $pq=0$，首项为零时也不能使用上述定理。

复盘后保留三条不同路线。第一条是上述同类分支的高度排除，第二条是[跨周期计数](erdos677-curve-step.md)，它给出数量上界但不能排除单点。第三条是[有符号乘积](erdos677-mirror-sign.md)和[真实方向上的构造](erdos677-position.md)，用后者检验哪些局部条件可能不足。只降低各个线性式的最高幂上限会丢失同一素数在两个区间里的位置。对原题，下一步可保留 $E^2,G^2$ 与偏移格整除条件，考察不同平方类能否通过多条辅助式强制第二个独立的同类比较。还要处理 $\lambda_3$ 很小的单点、退化判别式和各上界以内的候选。任何一条剩余路线都未给出普遍矛盾。

**核验范围。** [PellRunge](../LeanSmallProblems/Erdos677/PellRunge.lean) 证明 §2，[PellJoint](../LeanSmallProblems/Erdos677/PellJoint.lean) 证明 (3)、显式门槛下的共同条件及两个例外，[PellConic](../LeanSmallProblems/Erdos677/PellConic.lean) 证明 §4 的有理消元、斜率等式、(6) 和 §5 的一阶抵消恒等式。正负号选择、从原题到这些输入、整除界、渐近估计及计数尚未组成完整的 Lean 证明。复用了本项目已有的 Runge、中心展开、结式与配对约分推导。检索了项目笔记、本地 Lean 参考库及 Mathlib 对应的数论文件，未找到可直接代替本次共同平方引理的形式化定理，不据此作首创性判断。
