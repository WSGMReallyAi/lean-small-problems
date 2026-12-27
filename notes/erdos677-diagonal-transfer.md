# Erdős 677 的完整对角模数和统一单点界

本页合并[单点八次方向](erdos677-single-dual.md)、[一致交数](erdos677-four-jets.md)和[第三极小值](erdos677-curve-step.md)。代数恒等式、整除及有限乘积步骤见 [DualDiagonal](../LeanSmallProblems/Erdos677/DualDiagonal.lean)。其余是纸笔证明。

## 1. 两种消元为何给出同一个四次式

令 $C=k^2-1,\ n=8(k^2-4)$，这里 $n$ 是系数，左段起点写成 $n'$。在整数坐标中记
$$
 \begin{aligned}
 D&=uQ-v^2,\quad K=uY^2-2vXY+QX^2,\quad J=C(u-Q)-3(uY^2-QX^2),\\
 R&=uY-vX,\quad S=vY-QX,\\
 L&=5J(RY+SX)+n(R^2+S^2-D(X^2+Y^2)).
 \end{aligned}
$$
置 $\Delta=X^2-Y^2$。定义
$$
 \Phi(T)=(C-3T)^2(nK^2-2LT-4nDT^2)+J^2T^2(n+10(C-3T)).
$$
**恒等整除**
$$
 \boxed{\Delta\mid\Phi(Y^2)}.                                         \tag{1}
$$
置 $T=Y^2,\ w=C-3T$，在模 $\Delta$ 下有
$$
 \begin{aligned}
 J&\equiv(u-Q)w,\quad K\equiv(u+Q)T-2vXY,\\
 L&\equiv5J(u-Q)T+n((u+Q)K-4DT),\\
 2T(u+Q)K-K^2&\equiv T^2((u-Q)^2+4D).
 \end{aligned}
$$
将最后一式乘 $nw^2$，代入前两行即得 (1)。这里没有约去任何可能与模数不互素的整数。

另一方面，取 $a=Cn,\ b=5CJ+3nK,\ c=5CJ-3nK$，$2U=CL-nKJ-bK,\ 2V=CL+nKJ+cK$。[八次消元式](erdos677-small-dual.md)满足
$$
 \mathcal R(X,Y)=0,\qquad \mathcal R(t,t)=nK^2\Phi(t^2).
$$
两种方法同用 $X^2=Y^2$ 后的二次关系。只给出 $\mathcal R(X,Y)=0$ 时，能直接消去的模数是 $\Delta/\gcd(\Delta,nK^2)$。保留 $u,v,Q$ 的表示后可得完整模数。反过来，(1) 在 $\Phi(\tau^2)=0$ 时没有大小信息，八次式仍可在原乘积曲线上提供一个非零的局部系数。

## 2. 任意符号和判别式，$K\ne0$

取实际碰撞 $m\ge n'+k,\ n'\ge0$，$X=2m+k+1,\ Y=2n'+k+1$，相应的 $A,B,\xi$ 和严格候选所在带 $k^{24}\le T_0\le Y\le2T_0$ 如[缩放估计](erdos677-curve-step.md) §1。置 $P_0=1/\lambda_3,\ P=\max(1,P_0)$，先设 $P_0\le Y$。使用该节给出的对偶整数，有
$$
 |D|\ll k^4P_0^2,\quad |K|+|J|\ll k^4P_0,\quad |L|\ll k^8P_0^2.
$$
若 $K\ne0$，必有 $P_0\gg k^{-4}$。因 $\Phi(0)=nC^2K^2\ne0$，$\mathcal R$ 非零，即使 $D=0$ 也成立。对 $\tau_i=k+1-2i$，
$$
 |\Phi(\tau_i^2)|\ll k^{14}P_0^2 .
$$
两条对角线上所有满足 $\tau_i^2=\tau_j^2=t$ 的格，互素因子 $U_{ij}$ 的乘积整除 $\Phi(t)$。这是 (1) 加上逐格 $X\equiv\tau_i,\ Y\equiv\tau_j$ 以及互素性。每个非零轨道只付一个格值。正偏移中至多四个使 $\Phi(\tau^2)=0$，合计至多十六格。在这些格上将
$$
 F(x,y)=\mathcal R(2x+k+1,2y+k+1)
$$
代入[一致交数界](erdos677-four-jets.md)式 (1)–(2)。它的次数至多八，系数为 $(kP)^{O(1)}$，故所有例外格合计只付 $O(k+\log P)$ 的对数代价。

为写清下界，令 $W_+,W_-$ 分别是 $j=i$、$j=k+1-i$ 上 $U_{ij}$ 的乘积，$L_k=\operatorname{lcm}(1,\ldots,k)$。由[窗口约消](erdos677-diagonal.md)式 (4) 的零偏移及其反向版本，
$$
 X-Y\le 2(B-A)L_k W_+,\qquad X+Y\le 2(B-(-1)^k A)L_k W_- .
$$
事实上对 $d=m-n'$ 或 $m+n'+k+1$，令 $G=\gcd(d,M(n',k))$。把乘积等式乘 $(M(n',k)/G)^k$ 后逐项约去左段各项，得到 $d/G\mid B-(\pm1)^k A$，而 $G$ 是对应对角线上完整公因数的最小公倍数。由[互素分解](erdos677-packets.md)知 $G\le L_k W_\pm$。奇数 $k$ 的中心重复一次，其完整公因数的平方整除 $K$，可计入 $O(\log(kP))$。因此
$$
 \log\Delta\le \lfloor k/2\rfloor(14\log k+2\log P_0)+O(k+\log P).
$$
从 $1/B\le\log(B/A)\le k(X-Y)/(Y-k)$ 得 $\log\Delta\ge2\log Y-O(k)$，遂有
$$
 \boxed{\log Y\le \tfrac72 k\log k+\tfrac{k}{2}\log P_0+O(k+\log P).}    \tag{2}
$$
只需 $k$ 足够大以应用固定次数八的交数界。此结论对单点成立，不假设存在第二个解。

## 3. $K=0$ 的二次式及全支结论

由 $QK=S^2+DY^2$ 得 $l=S/Y$ 是平方为 $-D$ 的有理数，故为整数。若 $l=0$，则 $R=S=0$，$v=QX/Y,\ u=Q(X/Y)^2$，从而 $Q$ 至少是 $X/Y$ 既约分母的平方。[切线下界](erdos677-bent-rows.md) §4 的计算给 $|\eta|>k^2/(672T_0^2)$，与 $|\eta|\le500P_0 k^6/T_0^4$、$P_0\le Y\le2T_0$ 矛盾。故
$$
 1\le |l|\ll k^2P_0,\qquad R=lX,\quad S=lY .
$$
取 $f(Z)=nl(Z^2+1)+5JZ$，则直接代入得 $2lY^2 f(X/Y)=L$，从而
$$
 |f(\xi)|\ll (k^8P_0^2+k^6P_0)/Y^2\ll k^8P_0^2/Y^2 .
$$
用到 $|\xi-X/Y|\ll k^2/Y^2$ 及 $P_0\gg k^{-2}$。沿用[严格候选的非低次性](erdos677-small-dual.md) §6，$\deg_{\mathbb Q}\xi\ge3$，故 $f(\xi)\ne0$。$\xi$ 的本原极小多项式整除 $AZ^k-B$，次数至多 $k$，首项系数至多 $A$，各根模均小于四。取结式得到
$$
 1\le A^2 (C_4 k^4P_0)^{k-1} C_4 k^8P_0^2/Y^2
$$
（$C_4$ 取到括号至少为一）。故 $\log Y\le2k\log k+(k/2)\log P_0+O(k+\log P)$，也满足 (2)。

若 $P_0>Y$，(2) 自动成立。合并各支，对于充分大的 $k$ 上每个实际碰撞的每个上述带，都有绝对常数 $c_5>0$ 使
$$
 \boxed{\lambda_3\ll \min\{k^6Y^{-\gcd(k,2)/k},\ k^7Y^{-2/(k+c_5)}\}.}  \tag{3}
$$
当 $P_0<1$ 时直接用 (2) 除以 $k/2$，否则把 $O(\log P)$ 吸收到 $\log P_0$ 的系数。第一个上界来自[原第三极小值定理](erdos677-curve-step.md)。第二个上界对奇数 $k$ 在 $\log Y\ge(1+\epsilon)k\log k$ 的区域给出改进，偶数 $k$ 仍取第一个。

**剩余问题。** (3) 只迫使高处有第三条很短的独立行。还需要对三条短行可能共同给出的整数读数证明矛盾，或独立给出比 (3) 大的下界。由[零行列式排除](erdos677-single-rat.md)另知 $Y\gg k^8P$ 且隐常数足够大时 $D\ne0$。以上结果均未证明所有带为空。
