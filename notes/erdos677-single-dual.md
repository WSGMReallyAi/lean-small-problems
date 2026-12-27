# Erdős 677 的两条对角线与八次方向的单点高度

本页是纸笔证明。沿用[秩二分支](erdos677-small-dual.md)和[第三极小值缩放](erdos677-curve-step.md)。把 $X-Y$ 和 $X+Y$ 合在一起，在每对相反偏移上只付一次代价。八次消元式限制到对角线以后，还能剥去一个与偏移无关的大因子。对角线上的零点另用局部展开处理。更一般的交数界见[一致交数界](erdos677-four-jets.md)，直接整除的加强见[对角转移](erdos677-diagonal-transfer.md)。

## 1. 结论和假设

设 $k$ 充分大，$\tau_i=k+1-2i$，$P_*(t)=\prod_{i=1}^k(t-\tau_i)$。真实碰撞给出
$$
 X=2m+k+1>Y=2n'+k+1,\qquad
 A P_*(X)=B P_*(Y),\qquad 1\le A<B,\quad AB\mid\operatorname{lcm}(1,\dots,k-1).
$$
只需 $Y>k$ 以及上述乘积等式和系数约束。令 $C=k^2-1,\ n=8(k^2-4)$，置
$$
 \begin{gathered}
 a=Cn,\qquad b=5CJ+3nK,\qquad c=5CJ-3nK,\\
 2U=CL-nKJ-bK,\qquad 2V=CL+nKJ+cK,\\
 p=b^2+4a^2D,\qquad q=c^2+4a^2D .
 \end{gathered}
$$
假设有整数参数和读数满足
$$
 \begin{aligned}
 a(S^2-DX^2)+bSX&=U,\qquad a(R^2-DY^2)+cRY=V,\qquad RY-SX=K,\\
 |K|+|J|&\ll k^4 P,\qquad |D|\ll k^4P^2,\qquad |L|\ll k^8P^2,
 \end{aligned}                                                     \tag{1}
$$
其中 $P\ge1$。在 $T\le Y\le2T,\ T\ge k^{24},\ \lambda_3\ge1/P,\ Y\ge k^{24}P^4$ 的带内，这些估计来自前述格构造。以下处理[一般八次方向](erdos677-third-square.md)，即 $DK\ne0$，$p,q,pq$ 是正非平方数，且没有
$$
 D=-d^2,\quad d\in\mathbb Z_{>0},\quad
 (-b+2\epsilon ad)(-c+2\eta ad)\text{ 为平方},\qquad \epsilon,\eta\in\{\pm1\}.
                                                                    \tag{2}
$$
特别地 $J\ne0$，否则 $p=q$。则
$$
 \boxed{\displaystyle \log Y\le \frac72 k\log k+\frac{k}{2}\log P+O(k+\log P).} \tag{3}
$$
这包括奇数 $k$ 和 $P=1$，改进了该分支[全格估计](erdos677-weil.md)的 $17/3$。用[一般交数界](erdos677-four-jets.md)时无需 (2) 和判别式假设，只须 $DK\ne0$。§§3–4 另给一般八次方向在 $\log P=o(k)$ 时仅用三阶展开的独立证明。

## 2. 限制到两条对角线

采用[格内恢复 §1](erdos677-dual-local.md)中的记号，
$$
 \begin{aligned}
 H&=2aK+cy^2-bx^2,\\
 I&=aK^2+cKy^2+aD(x^4-y^4)+Ux^2-Vy^2,\\
 W&=b[K^2+D(x^4-y^4)]+2UK-K(3L+5J^2)y^2,\\
 \mathcal R(x,y)&=I^2-x^2HW-Dx^4H^2 .
 \end{aligned}
$$
由 (1) 有 $\mathcal R(X,Y)=0$。在 $x^2=y^2=t^2$ 上有
$$
 H=2nK(C-3t^2),\quad I=nK[CK-(3K+J)t^2],\quad
 W=K[(C-3t^2)L-nKJ-5J^2t^2].
$$
于是
$$
 \begin{aligned}
 \mathcal R(t,t)&=nK^2 f(t),\\
 f(t)&=(C-3t^2)^2(nK^2-2Lt^2-4nDt^4)
             +J^2 t^4[n+10(C-3t^2)] .
 \end{aligned}                                                      \tag{4}
$$
这是关于 $t^2$ 的四次整式，首项系数 $-36nD\ne0$，且 $|t|\le k$ 时 $|f(t)|\ll k^{14}P^2$。

写 $M=X^2-Y^2,\ M_0=M/\gcd(M,nK^2),\ g=\gcd(X,Y)$。因为 $\mathcal R$ 对 $x$ 是偶式，$M_0\mid f(Y)$。又由乘积等式和 $P_*(-Y)=(-1)^k P_*(Y)$，有
$$
 X-\epsilon Y\mid (B-\epsilon^k A)P_*(Y) \qquad(\epsilon=\pm1).
$$
两模数的最大公因数整除 $2g$。取最小公倍数，得到
$$
 M_0\mid 2g(B-A)(B-(-1)^k A)P_*(Y).
$$
由于 $g\mid K$，$B\le 4^k$，从而
$$
 \log M\le \log\gcd(M_0,P_*(Y))+O(k+\log P).
$$
当 $k$ 奇时，中央因子只花 $\gcd(M_0,Y)\le g^2$。对每个正偏移 $\tau$，把相反两项合为 $Y^2-\tau^2$，由 (4)
$$
 \gcd(M_0,Y^2-\tau^2)\mid f(\tau).
$$
若 $f(\tau)=0$，则[一般交数界](erdos677-four-jets.md)对 $F=\mathcal R$ 给出每个 $\gcd(X-\sigma\tau,Y-\eta\tau)$ 的对数至多 $O(k+\log P)$，其中 $\sigma,\eta=\pm1$。这里 $F$ 对每坐标都是偶式，次数八，系数至多 $(kP)^{O(1)}$。注意
$$
 \gcd(M_0,Y^2-\tau^2)\mid \gcd(X^2-\tau^2,Y^2-\tau^2)
 \mid \prod_{\sigma,\eta=\pm1}\gcd(X-\sigma\tau,Y-\eta\tau).
$$
这样的正偏移至多四个。故
$$
 \log M\le\lfloor k/2\rfloor(14\log k+2\log P)+O(k+\log P).
$$
最后，由 $1/B\le\log(B/A)\le k(X-Y)/(Y-k)$，在 $Y\ge2k$ 时 $\log M\ge2\log Y-O(k)$。更低处 (3) 显然成立。

## 3. 一般八次方向的对角真零点光滑

以下可假设 $Y\ge k^{24}P^4$，否则 (3) 已成立。若 $\tau>0,\ f(\tau)=0$，则 $H(\tau,\tau)\ne0$，因为 $C=3\tau^2$ 时 $f(\tau)=nJ^2\tau^4\ne0$。取
$$
 F_1=aZ^2+bx^2Z-aDx^4-Ux^2,\qquad
 F_2=a(Z+K)^2+cy^2(Z+K)-aDy^4-Vy^2 .
$$
有 $F_2-F_1=HZ+I$，且 $a\mathcal R=H^2 F_1|_{Z=-I/H}$。在 $(\tau,\tau)$ 取 $Z_0=-I/H,\ S_0=Z_0/\tau,\ R_0=(Z_0+K)/\tau$。两式同时为零，微分给出
$$
 \begin{aligned}
 a\mathcal R_x&=H F_{2Z} F_{1x},& a\mathcal R_y&=-H F_{1Z} F_{2y},\\
 F_{1x}&=-2a\tau(S_0^2+D\tau^2),& F_{2y}&=-2a\tau(R_0^2+D\tau^2),\\
 F_{1Z}&=\tau(2aS_0+b\tau),&F_{2Z}&=\tau(2aR_0+c\tau).
 \end{aligned}
$$
两条 $Z$ 导数之差为 $H\ne0$，若 $F_{1Z}=0$ 则 $F_{1x}=-p\tau^3/(2a)\ne0$，另一条同理。因此奇点只能发生在
$S_0^2=R_0^2=-D\tau^2$。由于 $S_0,R_0$ 有理，必有 $D=-d^2$，其中 $d$ 是正整数。取符号使 $S_0+\epsilon d\tau=R_0+\eta d\tau=0$。置 $\alpha=-b+2\epsilon ad,\ \beta=-c+2\eta ad$，均非零。由 (1) 的平方展开，在实际点上
$$
 a(S+\epsilon dX)^2=U+\alpha SX,\qquad
 a(R+\eta dY)^2=V+\beta(SX+K).
$$
两个右侧作为 $SX$ 的一次式共享根 $Z_0$。而 $|Z_0|\le|U|\ll k^{10}P^2$，$S=0$ 会给 $|U|=a|D|X^2$，故 $|SX|\ge X>|Z_0|$。两式相除说明 $\alpha/\beta$ 为有理平方，推出整数 $\alpha\beta$ 为平方，与 (2) 的排除相悖。

## 4. 三阶展开控制真零点的公因数

这一步假设 $\log P=o(k)$，适用于任意次数有固定上界、系数至多 $(kP)^{O(1)}$ 的整式 $F$，只要求 $F(\tau,\tau)=0$ 且该点光滑。若 $F(\sigma X,\eta Y)=0$，其中 $\sigma,\eta=\pm1$，则
$$
 \log \gcd(\sigma X-\tau,\eta Y-\tau)=O(k).                         \tag{5}
$$

设 $u=\sigma X-\tau,\ v=\eta Y-\tau,\ r=(\eta/\sigma)^k A/B$，则 $0<|r|<1$，$P_*(\tau+v)=rP_*(\tau+u)$。对 $\tau=\tau_i$ 写
$$
 \frac{P_*(\tau+t)}{P_*'(\tau)}
 =t+h t^2+\frac{h^2-s}{2}t^3+\cdots,\qquad
 h=\sum_{j\ne i}\frac1{\tau-\tau_j},\quad s=\sum_{j\ne i}\frac1{(\tau-\tau_j)^2}.
$$
在原点唯一的形式分支 $v=\phi(u)=ru+d_2u^2+d_3u^3+\cdots$ 满足
$$
 d_2=h r(1-r),\qquad d_3=(h^2-s)(r-r^3)/2-2hrd_2.
$$
若 $F(\tau+u,\tau+\phi(u))$ 到三阶均为零，光滑性及一次系数为零给出 $F_y(\tau,\tau)\ne0$。逐次解一次至三次系数可知 $r,d_2,d_3$ 的最简分子分母至多 $(kP)^{O(1)}$，由上两式 $h,s$ 亦然。但
$$
 4s=\sum_{j=1}^{i-1}j^{-2}+\sum_{j=1}^{k-i}j^{-2}.
$$
令 $m_0=\max(i-1,k-i)\ge(k-1)/2$。任一奇素数 $m_0/2<\ell\le m_0$ 在分母中只来自一项或两项 $1/\ell^2$，故 $\nu_\ell(s)=-2$。由素数定理，$s$ 的分母至少为 $\exp(\Omega(k))$，矛盾。

为同时处理小素数和任意幂次，令 $L_0=2\operatorname{lcm}(1,\dots,k)$，则
$$
 \Psi(z)=\frac{P_*(\tau+L_0z)}{L_0P_*'(\tau)}
 =z\prod_{j\ne i}\left(1+\frac{L_0z}{\tau-\tau_j}\right)\in\mathbb Z[z].
$$
由 $\Psi'(0)=1$ 和 $r\Psi(Bt)\in\mathbb Z[t]$，方程 $\Psi(z)=r\Psi(Bt)$ 有唯一形式解 $z=\psi(t)=\phi(L_0Bt)/L_0\in t\mathbb Z[[t]]$。于是
$$
 F(\tau+L_0Bt,\tau+L_0\psi(t))=c_* t^j+\cdots,\qquad
 1\le j\le3,\quad c_*\in\mathbb Z\setminus\{0\}.
$$
只需前三阶系数，故由上面的整系数乘积及逐次求解有 $\log|c_*|=O(k+\log P)$。若 $\ell^e\Vert\gcd(u,v)$ 且 $e>\nu_\ell(L_0B)$，则实际 $t=u/(L_0B),\ z=v/L_0$ 都在 $\ell\mathbb Z_\ell$ 中。此时级数收敛且 $z=\psi(t)$，因为 $\Psi(z)-\Psi(\psi(t))$ 提出 $z-\psi(t)$ 后余因子是单位。实际点上整级数为零，除以 $t^j$ 得 $\nu_\ell(c_*)\ge\nu_\ell(t)\ge e-\nu_\ell(L_0B)$。故 $\gcd(u,v)\mid L_0B|c_*|$，证明 (5)。取 $F=\mathcal R$，由 §3 即得 §2 所需的真零点估计。

## 5. 不截断第三极小值

在带内取 $P_0=1/\lambda_3$，即使 $P_0<1$ 也保持这个数。[缩放估计 §1](erdos677-curve-step.md)对 $D,K,J,L$ 的齐次上界在 $P_0\le Y$ 时仍成立。若 $DK\ne0$，由 $1\le|D|\ll k^4P_0^2$ 得 $P_0\gg k^{-2}$。所以 (4) 在正偏移上的非零值可用 $O(k^{14}P_0^2)$，其他所有损耗用 $P=\max(1,P_0)$ 即可。由 §2 对每一带得到
$$
 \log Y \le \frac72 k\log k-\frac{k}{2}\log\lambda_3+
 O(k+\max(0,-\log\lambda_3)).
$$
若 $P_0>Y$，此界显然成立。特别是此分支的实际碰撞满足
$$
 \lambda_3\ll k^7 Y^{-2/(k+O(1))}.
$$
这里分母可取 $k+c$，$c$ 是充分大的绝对常数。对奇数 $k$，相比[严格五系数候选的界](erdos677-curve-step.md) $\lambda_3\ll k^6Y^{-1/k}$，在 $\log Y\ge(1+\epsilon)k\log k$ 处已有改进。
