# Erdős 677 的最大单位块可以通过任意预设轮数的恢复

本页为纸笔证明。接[共同分母与恢复](erdos677-unified.md)和[中心幂展开](erdos677-central-powers.md)。要区分三件事。通过某个固定模数的低位同余最弱。提高精度到模数大于候选上界，再要求实际恢复值与候选一致，条件更强。最后，若固定同一组输入并通过无界精度，则得到精确多项式等式。

下文给出第二层的真实区间族。长度、周期系数、尺度上限、实际尺度和最大单位块可以先固定。此后任意指定有限轮数，能让所有相关约数都恢复同一尺度，并在下一轮失效。**中心方向随所需精度改变。** 这些例子不通过双侧实数界，因此不能证明在双侧读数之后仍有这种现象。

## 1. 固定数据与结论

任取奇数 $k\ge5$，写 $s=(k-1)/2$，$\tau_i=k+1-2i$，$1\le i\le s$，以及
$$
 L_*=\operatorname{lcm}_i\tau_i,\quad c_i=L_*/\tau_i,\quad
 \Phi(Z)=\prod_i(1-c_i^2Z),\quad H=\sum_i c_i^2.
$$
令 $P$ 为不超过 $k$ 的最大二幂，$W=L_*/P$ 为奇数。任取有限非空的素数集 $\mathcal E$，每个 $\ell\in\mathcal E$ 满足 $\ell>k$。选整数 $a_\ell$ 使 $2a_\ell>h_\ell=\nu_\ell(H)$。令
$$
 \begin{aligned}
 \sigma_\ell&=2a_\ell+h_\ell,& w_\ell&=2a_\ell-h_\ell,\\
 E&=\prod_{\ell\in\mathcal E}\ell^{a_\ell},&
 V&=\prod_{\ell\in\mathcal E}\ell^{\sigma_\ell},&
 B_0&=\prod_{\ell\in\mathcal E}\ell^{w_\ell},\\
 g&=PE,& G&=L_*E,& x&=(G/g)^2=W^2 .
 \end{aligned}
$$

**定理。** 给定任意整数 $j\ge0$，可构造任意高的真实区间 $m\ge n+k$，使双倍中心为 $pg,qg$，方向 $p/q$ 既约，$1<p/q<\xi=2^{1/k}$，并满足以下条件。

1. 真实周期系数为 $A:B=1:2$，实际的 $\texttt{spanCap}$ 为 $G$，$\texttt{squareCeiling}$ 为 $G^2$。
2. 对每个可用 $D$，设 $S_D,R_D$ 为[联合模数与根](erdos677-joint-pin.md)，则
   $$
     S_D=B_0D^2,\qquad b_D=S_D/\gcd(S_D,x)=B_0\,2^{2\nu_2(D)}.
   $$
   $x$ 满足对应的完整分解。最大可用数 $D_\star$ 的单位块为 $b_\star=4B_0$。
3. 令 $F=\texttt{scaledPoly}(k,1,2,p,q,G)$。对所有可用 $D$、所有 $M>1$ 且 $M\mid b_D$、所有 $0\le i\le j$，有
   $$
   \operatorname{liftRead}(F,(M,R_D),i)=x\bmod M^{2^i}.
   $$
   一旦 $x<M^{2^i}$，就读出整数 $x$ 本身。特别地，可以先选 $j$ 使 $2^{2^j}>G^2$，让全部读数越过实际的恢复门槛。此时最大块 $M=b_\star$ 的第 $j+1$ 步却不等于 $x$。

## 2. 两种局部提升

置 $Z=(g/L_*)^2=E^2/W^2$，写
$$
 f(y)=y\Phi(y^2 Z),\qquad \mathcal P(X)=
 2q\prod_i(q^2G^2-\tau_i^2X)-p\prod_i(p^2G^2-\tau_i^2X).
$$
则 $F=\mathcal P/\operatorname{cont}(\mathcal P)$，逐项提出 $-\tau_i^2x$ 得
$$
 \mathcal P(x)=(-1)^s x^s\prod_i\tau_i^2\,[2 f(q)-f(p)].              \tag{1}
$$

**大素数处固定分母，反解分子。** 对 $\ell\in\mathcal E$，$Z$ 的赋值为 $2a_\ell$，所以 $f(y)\equiv y\bmod\ell$，任意两个不同输入的差商都是单位。方程 $f(\rho)=2f(1)$ 在 $\mathbb Z_\ell$ 内有唯一根 $\rho\equiv2\bmod\ell$，逐位求解即可。又
$$
 f(2)-2f(1)=-6HZ+Z^2\cdot(\ell\text{ 进整数}).
$$
由于 $\ell>k\ge5$ 且 $h_\ell<2a_\ell$，其赋值正好为 $\sigma_\ell$。故 $\nu_\ell(2-\rho)=\sigma_\ell$。令
$$
 N_\ell=\sigma_\ell+w_\ell 2^j.
$$
要求
$$
 q\equiv1,\qquad p\equiv \rho+\ell^{N_\ell}\pmod{\ell^{N_\ell+1}}.       \tag{2}
$$
差商为单位给出 $\nu_\ell(2f(q)-f(p))=N_\ell$，同时 $\nu_\ell(2q-p)=\sigma_\ell$。式 (1) 的外因子均为单位。$\mathcal P$ 的最高次系数为 $(-1)^s(2q-p)\prod_i\tau_i^2$，赋值为 $\sigma_\ell$。次高系数有因子 $G^2 H/L_*^2$（另乘 $\prod_i\tau_i^2$ 及带符号的权重差），赋值至少为 $\sigma_\ell$。更低各项含至少 $G^4$，赋值至少为 $4a_\ell>\sigma_\ell$。因此
$$
 \nu_\ell(\operatorname{cont}(\mathcal P))=\sigma_\ell,\qquad
 \boxed{\nu_\ell(F(x))=w_\ell 2^j.}                                 \tag{3}
$$

**二进制处固定分子，反解分母。** 恰有一个 $c_i$ 为奇数，对应 $\tau_i=P$。故 $f(1)$ 中该因子是 $1-E^2$，其余因子都是奇单位。由 $E$ 为奇数，$f(1)/2\in4\mathbb Z_2$。在偶数类上 $f'(y)\equiv1\bmod2$，故 $f(y)=f(1)/2$ 有唯一偶根 $y_0$。取 $N_2=2\cdot 2^j$，要求
$$
 p\equiv1,\qquad q\equiv y_0\pmod{2^{N_2}}.                            \tag{4}
$$
此时 $2f(q)-f(p)\equiv0\bmod 2^{N_2}$。由于每个 $\tau_i$ 的二进制指数至多为 $\nu_2(G)$，每对因子均可在 $\mathbb Z_2[X]$ 中提出 $\tau_i^2$。最高次系数中 $2q-p$ 为奇数，故内容的二进制指数恰为 $\sum_i2\nu_2(\tau_i)$。由 $x$ 为奇数及 (1) 得 $\nu_2(F(x))\ge N_2$。

## 3. 同时实现，并固定所有素数上的尺度上限

令 $L_{\rm odd}$ 为 $\operatorname{lcm}(1,\ldots,k-1)$ 的奇部。除 (2)、(4) 外，再要求
$$
 p\equiv q\equiv1\pmod{L_{\rm odd}}.
$$
设 $\Delta=2q-p$。上述条件先确定了 $q,\Delta$ 模
$$
 T=2^{N_2} L_{\rm odd}\prod_{\ell\in\mathcal E}\ell^{N_\ell+1}
$$
的剩余类。希望 $\Delta=Vd$，其中 $d$ 是大素数。这等价于指定 $d$ 模 $T/V$ 的一个类。该类为单位，因为 $\Delta$ 在 $2L_{\rm odd}$ 的所有素因子处是单位，在每个 $\ell$ 处的赋值恰为 $\sigma_\ell$。由 [Dirichlet 等差数列素数定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html)，有任意大的素数 $d$ 可选，取 $d>T+k$。

取符合条件的 $q$ 使 $T\le\Delta/(2-\xi)-q\le3T$ 且 $d\nmid q$。区间中至少有两个相邻的同余类代表，差 $T$，至多一个被 $d$ 整除。置 $p=2q-\Delta$。因 $q$ 在每个 $\ell\in\mathcal E$ 处都是单位，$\gcd(p,q)=\gcd(\Delta,q)=1$。固定精度让 $d$ 增大，有
$$
 1<p/q<\xi,\qquad \xi-p/q\asymp_{k,T}1/q .
$$
中心反解 $m=(pg-k-1)/2,\ n=(qg-k-1)/2$ 给出任意大的非负起点和间距。

**真实周期。** 对所有不超过 $k-1$ 的奇素数幂，两起点之差 $(p-q)g/2$ 均为其倍数。对二幂，低于 $P$ 的各层也都整除间距。写 $k=P+r$，$r$ 为奇数且 $1\le r<P$。由 $q$ 偶 $p$ 奇，
$$
 n\bmod P=(P-r-1)/2,\qquad m\bmod P=(2P-r-1)/2 .
$$
前者小于 $P-r$，后者至少为 $P-r$。故 $P$ 层右段多一个命中。其余不小于 $k$ 的层没有重复命中。由 [Period.layers](../LeanSmallProblems/Erdos677/Period.lean) 得真实系数恰为 $1:2$。

**尺度和方向。** 因 $\gcd(\Delta,q)=1$，$\gcd(\Delta,p(p^2-q^2))$ 只能有素因子 $2,3$，均不整除 $Vd$。所以[素数指数笔记](erdos677-prime-profile.md)的 $J=\Delta=Vd$。$p\pm q$ 皆奇，$AB=2$，故[共同上限](erdos677-joint-pin.md)中的 $C'=L_*$。素数 $d$ 在 $J$ 中只出现一次，不增加上限。每个 $\ell\in\mathcal E$ 的指数满足 $\sigma_\ell>2h_\ell$，给出的额外指数恰为 $a_\ell$。由此 $\texttt{spanCap}=G$，$g\mid G$，且 $x=W^2$。

当 $d$ 充分大，$q^2(\xi^2-(p/q)^2)\to\infty$，故 $3p^2-(k^2-1)<\xi^2(3q^2-(k^2-1))$。由 [RaySearch.first_le_iff](../LeanSmallProblems/Erdos677/RaySearch.lean) 得首次越界整数恰为 $1$。再用 $p-q\ge2k$ 得 $\texttt{squareCeiling}=G^2$。但 $g>1$，当 $q$ 充分大时 $3q^2(g^2-1)>2(k-1)(k-2)$，违反[双侧平方界](erdos677-linked-scales.md)。因此不应把后面的恢复成功解读为双侧界内的反例。

## 4. 最大块和各个约数的实际读数

在[联合模数记号](erdos677-joint-pin.md)中 $N=E^2$，$K=J/E^2$，$L_*/\gcd(G,L_*)=1$。故 $N/\gcd(K,N)=B_0$，$S_D=B_0D^2$。可用 $D$ 无平方因子，且 $D\mid c_1c_2$，所以它的奇部整除 $W$。由于恰一个 $c_i$ 为奇数，$K$ 奇，$2$ 本身可用。因此
$$
 \gcd(S_D,x)=(D/2^{\nu_2(D)})^2,\qquad b_D=B_0\,2^{2\nu_2(D)},\qquad b_\star=4B_0.
$$

由 (3)、(4)，$F(x)$ 被 $b_\star^{2^j}$ 整除。对每个可用 $D$，由 [RayTailScale.scaled_linearTail](../LeanSmallProblems/Erdos677/RayTailScale.lean)，$F(X)\equiv uX^a(X-R_D)\bmod S_D$，其中 $u$ 为单位。这条定理不要求碰撞。由于 $x$ 在 $b_D$ 上可逆，故 $x\equiv R_D\bmod b_D$。与上式的公因数合起来即得[完整分解](../LeanSmallProblems/Erdos677/RaySplit.lean)，且 $F'(R_D)$ 在 $b_D$ 上为单位。

这些输入还满足常数项整除 $x\mid F(0)$。事实上对任意奇素数 $r\mid W$，由 $2q-p$ 在 $r$ 处可逆，内容的 $r$ 指数至多为最高次系数的指数 $\sum_i2\nu_r(\tau_i)$。因 $\tau_s=2$，此和至多为 $2(s-1)\nu_r(G)$。原始常数项含 $G^{2s}$，所以 $\nu_r(F(0))\ge2\nu_r(G)=2\nu_r(W)$。

任取 $M>1$ 整除 $b_D$，由[整数提升](../LeanSmallProblems/Erdos677/RayLiftStep.lean)，从 $R_D\bmod M$ 每一步均把模数平方。具体地，导数在该类内处处为单位，故当前代表元若已是当前模数下的根，贝祖更新就给出平方模数下的唯一提升类。由 $M^{2^j}\mid F(x)$，逐步得到 $i\le j$ 时 $x$ 落在每一次的提升类里。这证明了第 1 节的恢复公式。对 $M=b_\star$，式 (3) 还说明 $M^{2^{j+1}}\nmid F(x)$。下一步的读数是该模数下的根，不可能等于 $x$。

同一组输入若通过任意高精度，则非零整数 $F(x)$ 不可能被无界的模数整除。本构造每次都先给定精度，再选择方向，且明确违反双侧上界。因此仅靠由固定长度和尺度数据预先指定的有限次单位块恢复、真实周期和单侧大小条件，不能统一推出矛盾。若精度还可依赖方向的完整数值，此结论不适用。包含精确检验 $F(x)=0$ 的 $\texttt{scaleTest}$ 在这些例子上一律失败。原猜想仍未解决。
