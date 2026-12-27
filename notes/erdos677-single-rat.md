# Erdős 677 的零行列式排除与有理中心比的最高幂损耗

本页为纸笔证明。[DualDegenerate](../LeanSmallProblems/Erdos677/DualDegenerate.lean) 核验了第一节的差恒等式和两个大小条件下的整数矛盾。第一节只用严格候选，直接排除对偶行列式 $D=0$。第二节将两个正平方判别式的分母界降低。第三节加入真实周期和偏移上的最高素数幂，给出每个长度的可计算高度修正项。第四节证明，对自然密度为一的长度，两个正平方分支的 $k\log k$ 高度系数从 $1/2$ 降至 $1/4$。

## 1. 不需要构造退化的 Pell 曲线

采用[极小值缩放 §1、§3](erdos677-curve-step.md)的严格五系数候选、整数叉积 $(u,v,Q)$ 和 $P\ge1$。取 $k\ge5,\ T\ge k^{24},\ T\le Y\le2T,\ 1<X/Y<\xi=(B/A)^{1/k}<4,\ \lambda_3\ge1/P$。记
$$
 \begin{gathered}
 C=k^2-1,\quad n=8(k^2-4),\quad a=Cn,\qquad
 D=uQ-v^2,\quad K=uY^2-2vXY+QX^2,\quad J=C(u-Q)-3(uY^2-QX^2),\\
 S=vY-QX,\quad R=uY-vX,\quad b=5CJ+3nK,\quad c=5CJ-3nK,\\
 U=a(S^2-DX^2)+bSX,\qquad V=a(R^2-DY^2)+cRY.
 \end{gathered}
$$

**结论。** 有绝对常数 $C_0$，满足
$$
 \boxed{Y>C_0 k^8P\quad\Longrightarrow\quad D\ne0.}                 \tag{1}
$$
特别地，对任意固定 $0\le\omega<1$，充分大的 $k$ 上所有实际碰撞的 $\lambda_3\ge Y^{-\omega}$ 的带都满足 $D\ne0$。这里用[六频下界](erdos677-sums.md)使 $Y^{1-\omega}$ 超过所需的固定幂。

**证明。** 直接展开
$$
 RY-SX=K,\quad S^2+DY^2=QK,\quad R^2+DX^2=uK,\qquad
 \boxed{V-U=(n+5C)KJ.}                                             \tag{2}
$$
最后一式也可由 $R^2-S^2+D(X^2-Y^2)=(u-Q)K$ 及 $RY+SX=uY^2-QX^2$ 相减得到。由[缩放估计](erdos677-curve-step.md)式 (3)、(5) 及其前后的大小界，
$$
 Q>0,\quad M=C(\xi-\xi^{-1})/6\in(0,k^2),\qquad
 S=QM/Y+O(k^4P/Y),\qquad |K|+|J|\ll k^4P .
$$
这些界仅要求 $P\le Y$，由选取 $C_0$ 保证。

设 $D=0$。若 $K=0$，则 $S=R=0$。设 $X/Y=p_0/q_0$ 既约，则 $v=Qp_0/q_0,\ u=Qp_0^2/q_0^2$ 强迫 $q_0^2\mid Q$。这里可直接复用[二阶选行 §4](erdos677-bent-rows.md)的切线下界，推导该下界不要求 $\lambda_3>1$。具体地，写 $\Delta=\xi-X/Y,\ w=\xi-\xi^{-1},\ L_0=P_1-2\xi P_2$。由[对偶估计 §1](erdos677-dual-bend.md)的系数定义，
$$
 -L_0/P_2=\frac{10C\xi^2}{(n+5C)\xi^2+n-5C}\,w
   \ge\frac{5C}n w>w/12.
$$
而 $Q\Delta^2=L_0\theta+\eta,\ \theta=-Q\Delta/P_2$。所引切线估计中 $wk^2/(28T^2)\le\Delta<w/24$，且 $w>\xi-1>1/q_0$，于是
$|\eta|>Q\Delta w/24>k^2/(672T^2)$。缩放上界为 $|\eta|\le500Pk^6/T^4$，与 (1) 的高度假设矛盾。

余下 $K\ne0$。由 $S^2=QK$ 有 $K>0,\ |S|\ge1$，故上式中 $S$ 的误差小于 $1/2$ 时必有 $S>0$，并且
$$
 S\le 2QM/Y=2S^2M/(KY),\qquad R>S\ge KY/(2M)>KY/(2k^2).
$$
这里 $R>S$ 用 $RY=K+SX$。先说明较弱门槛的短证明。此时 $U=S(aS+bX)$ 和 $V=R(aR+cY)$ 分别是 $S,R$ 的整数倍。由 $|U|+|V|\ll k^{10}P^2$，若 $Y\gg k^{12}P^2$ 且隐含常数充分大，两者均只能为零。由 (2) 得 $J=0$，于是 $b=3nK>0$，与 $aS+bX=0$ 矛盾。

**把 $P^2$ 改成 $P$。** 对 (1) 的门槛，改看两个较小的整数
$$
 I_1=aS+bX,\qquad I_2=aR+cY .
$$
先证 $I_1-I_2=0$。记 $z=X/Y,\ t=Q/Y^2,\ \beta=(\xi^2+1)/(\xi^2-1)$。由刚才的 $S$ 下界及 $S^2=QK$ 有
$$
 32P\ge t\ge K/(4M^2),\quad M\gg P^{-1/2},\quad
 z-1\asymp\xi-1\asymp M/k^2.
$$
最后一步使用 $0<\xi-z\ll k^2/Y^2$ 及 (1) 的高度条件。取[对偶估计 §2](erdos677-dual-bend.md)中式 (4) 的 $H=(P_1-2\xi P_2)\theta Y^2$，其中 $P_1,P_2\ll k^2$，$|\theta|\ll k^2P/Y^2,\ |\eta|\ll k^6P/Y^4$。由 $0=D=tH+Q\eta-P_2^2\theta^2$，
$$
 |H|\ll k^6P/Y^2+k^{12}P^2/Y^4\ll k^6P/Y^2.
$$
故同一组误差公式给
$$
 \begin{aligned}
 K&=tM^2+O(k^6P/Y^2),\qquad
 J=-\frac{3n}{5C}\beta tM^2+O(\beta k^6P/Y^2),\\
 (S-R)/Y&=-tM(z-1)+O(k^4P/Y^2).
 \end{aligned}
$$
第一行使用缩放后 $K,J$ 的主部误差均为 $O(k^6P/Y^2)$，第二行用[极小值缩放](erdos677-curve-step.md)式 (3)。在下式中保留 $J$ 旁的因子 $z-1$，于是 $\beta(z-1)\ll1$。再用 $\beta M^2\ll k^4$ 和 $|z-\xi|\ll k^2/Y^2$ 得
$$
 \begin{aligned}
 (I_1-I_2)/Y
 &=a(S-R)/Y+5CJ(z-1)+3nK(z+1)\\
 &=t[-aM(\xi-1)+3nM^2(\xi+1-\beta(\xi-1))]+O(k^8P/Y^2)\\
 &=O(k^8P/Y^2).
 \end{aligned}
$$
末步因为 $\xi+1-\beta(\xi-1)=2\xi/(\xi+1)$。放大 $C_0$ 即得两整数相等，记为 $I$。这时 (2) 成为
$$
 (R-S)I=(n+5C)KJ,\qquad
 R-S\ge S(z-1)\gg KY/k^2.
$$
因此 $|I|\ll k^8P/Y<1$，再次得到 $U=V=0$ 的矛盾。

原[退化配对式 §5](erdos677-small-dual.md)保留了 $U=V=0$ 的两个斜率。这里补用了 $V-U$ 有因子 $KJ$。同一差在[联立平方 §6](erdos677-pell-joint.md)已用于非退化分支。两支的区别在于 $D=0$ 时 $U$ 有因子 $S$，且 $K>0$，所以 $J=0$ 后剩余因子具有严格正号。

## 2. 非退化有理比的分母平方

以下保留第一节开头的假设，取 $K\ne0$，并要求 $b^2+4a^2D,\ c^2+4a^2D$ 都是正平方。对这一分支，[联立平方 §6](erdos677-pell-joint.md)的推理仅需
$$
 Y>C_2 k^{14}P^2
$$
且 $C_2$ 为充分大的绝对常数。事实上，(1) 给 $D\ne0$，且 $4a(|U|+|V|)\ll k^{14}P^2$。于是 $(2aS+bX)^2-(b^2+4a^2D)X^2=4aU$ 左边的两个整数因子相差至少 $2X$，必有 $U=0$，同理 $V=0$。再由 (2) 知 $J=0$。此时 $S,R\ne0$，由 $S=QM/Y+O(k^4P/Y),\ R=QMX/Y^2+O(k^4P/Y)$ 知均为正。故 $\sigma=S/X$ 和 $-\rho=-R/Y$ 是 $aZ^2+3nKZ-aD$ 的两个不同根。用 $RY-SX=K$ 即得
$$
 \begin{gathered}
 D>0,\quad \sigma=S/X,\quad \rho=R/Y,\quad
 \rho\sigma=D,\quad \rho-\sigma=3K/C,\\
 \frac{3X^2-C}{3Y^2-C}=\frac\rho\sigma=\frac{R_0}{S_0}>1,\quad
 (R_0,S_0)=1,\quad R_0,S_0>0.
 \end{gathered}
$$
写 $(\rho,\sigma)=(d/f)(R_0,S_0)$，$f>0,\ (d,f)=1$。则
$$
 \boxed{f^2\mid C,\qquad R_0,S_0\ll k^3P.}                         \tag{3}
$$
事实上 $D\in\mathbb Z$ 给 $f^2\mid R_0S_0$。按素数支撑分成 $f=f_1f_2$，其中 $f_1^2\mid R_0,\ f_2^2\mid S_0$。由 $S=\sigma X,\ R=\rho Y$ 整数知 $f_1\mid X,\ f_2\mid Y$。又 $R_0\mid 3X^2-C,\ S_0\mid 3Y^2-C$，即得 $f_1^2,f_2^2\mid C$。最后 $R_0/S_0=O(1)$，且 $\sqrt{R_0S_0}=f\sqrt D/|d|\ll k^3P$。

由于 $f^2\mid(k-1)(k+1)$，对任意固定 $0<\epsilon<1$，除 $O_\epsilon(N^{1-\epsilon/2})$ 个 $N\le k<2N$ 外，(3) 可加强为 $R_0,S_0\ll k^{2+\epsilon}P$。确实，$(k-1,k+1)\mid2$，故两数各自最大平方因子的平方根之积至少为 $f/2$。若 $f>k^\epsilon$，有一个平方根 $j\gg N^{\epsilon/2}$，对 $j\le\sqrt{2N}$ 求和 $O(N/j^2+1)$ 即得。

## 3. 用真实周期系数和重复的素数幂修正高度

保留 §2 的 $K\ne0$、两个正平方和 $Y>C_2 k^{14}P^2$ 条件，现在要求实际碰撞，记 $h=\lfloor k/2\rfloor$，$\tau_j=k+1-2j$，$1\le j\le h$。定义
$$
 \mathcal L=\operatorname{lcm}_{j:\,C\ne3\tau_j^2}|C-3\tau_j^2|,\quad
 \chi_\ell(k)=\left(\frac{3(k^2-1)}\ell\right),\quad
 E(k)=\sum_{\substack{5\le\ell\le k\\\ell\ \mathrm{prime}}}
           \chi_\ell(k)\frac{\log\ell}{\ell}.
$$
由[联立平方 §6](erdos677-pell-joint.md)的配对整除，记 $e_0$ 为 $C=3\tau_j^2$ 的正偏移个数，则 $e_0\le1$ 且
$$
 2Y^2 < S_0\mathcal L\,C (B S_0^{e_0})^2.
$$
这里用到两段乘积之比正好为 $B/A$，以及 $AB\mid L_{k-1}$。由 (3) 和 $B\le 4^k$，
$$
 2\log Y\le \log\mathcal L+(1+2e_0)\log P+O(k).
$$
对每个 $5\le\ell\le k$ 的素数，$3t^2=C\pmod\ell$ 有 $1+\chi_\ell(k)$ 个解，包含 $\ell\mid C$ 时的单根。偏移公差为 $-2$，故至少有 $(1+\chi_\ell(k))\lfloor h/\ell\rfloor-1$ 个非零项含有 $\ell$。从全乘积换成最小公倍数，即使只计第一层，扣掉的对数也至少为这些项的数目减一再乘 $\log\ell$。因此由 Chebyshev 估计和 Mertens 素数和式，
$$
 \begin{aligned}
 \log\mathcal L
 &\le h\log(3k^2)-h\sum_{\substack{5\le\ell\le k\\\ell\ \mathrm{prime}}}
 (1+\chi_\ell(k))\frac{\log\ell}{\ell}+O(k)\\
 &\le \tfrac12 k\log k-\tfrac12 kE(k)+O(k).
 \end{aligned}
$$
于是逐长度有
$$
 \boxed{\log Y\le \tfrac14 k\log k-\tfrac14 kE(k)
       +(\tfrac12+e_0)\log P+O(k).}                              \tag{4}
$$
若 $3C$ 是平方，则 $E(k)=\log k+O(\log\log k)$。确实，除整除 $3C$ 的素数外符号均为 $1$，这些例外中 $\ell\le\log k$ 的总权由 Mertens 和式控制，其余总权至多 $\log(3C)/\log k$。由 (4) 已有 $\log Y\ll k\log\log k+\log P$。实际上此时 $C=3t^2$，$\mathcal L\mid 3 L_{2k}^2$，因为每个非零项是 $3|t-\tau_j|(t+\tau_j)$，故 $\log Y\ll k+\log P$。

## 4. 长度平均

固定 $0<\delta<1/2$，取 $N\le k<2N$，截取 $N^\delta<\ell\le N^{1-\delta}$ 的和为 $E_*(k)$。有
$$
 \sum_{N\le k<2N}|E_*(k)|^2\ll N^{1-\delta}\log^2N.              \tag{5}
$$
给出所需的经典 Weil 界的用法。记 $e_\ell(u)=\exp(2\pi i u/\ell)$。在 $\mathbb F_\ell$ 上 $y^2=x^2-1$ 由 $x=(t+t^{-1})/2,\ y=(t-t^{-1})/2,\ t\ne0$ 双射参数化。故 $\sum_x\chi_\ell(x)=-(3/\ell)$，括号为 Legendre 符号。对非零频率 $a$，
$$
 \left|\sum_x \chi_\ell(x)e_\ell(ax)\right|
 =\left|\sum_{t\ne0}e_\ell(a(t+t^{-1})/2)\right|\le2\sqrt\ell
$$
用经典 Kloosterman 和的 Weil 界（A. Weil, *On some exponential sums*, 1948）。故不同素数 $p,q$ 对应的乘积函数在模 $pq$ 上的零频系数绝对值为 $1$，其余未归一化系数至多 $4\sqrt{pq}$，由中国剩余定理即得。傅里叶反演与区间几何和界给
$$
 \left|\sum_{N\le k<2N}\chi_p(k)\chi_q(k)\right|
 \ll N/(pq)+\sqrt{pq}\log(pq).
$$
具体地，非零频率 $j$ 的几何和至多 $pq/\min(j,pq-j)$，归一化后求和为 $O(\log(pq))$。展开平方，对角项至多 $N\sum_{p>N^\delta}(\log p)^2/p^2\ll N^{1-\delta}\log^2 N$。非对角项至多常数倍的
$$
 N\left(\sum_{p>N^\delta}\frac{\log p}{p^2}\right)^2
 +\log N\left(\sum_{p\le N^{1-\delta}}\frac{\log p}{\sqrt p}\right)^2,
$$
由 Chebyshev 估计即得 (5)。

区间外截去的两端合计绝对值至多 $2\delta\log N+O(1)$。除至多 $O_\delta(N^{1-\delta})$ 个长度外，(5) 给 $|E_*(k)|\le\delta\log N$。因此对任意固定 $0<\epsilon<1/2$ 取 $\delta=\epsilon$，除 $O_\epsilon(N^{1-\epsilon})$ 个长度外，同时对所有周期、所有高度带及所有适用的 $P$ 有
$$
 \boxed{\log Y\le (1/4+\epsilon) k\log k+(1/2+e_0)\log P.}
$$
也可在 (5) 中取 $\delta=1/\sqrt{\log N}$，上面的估计对这个选择一致，故有自然密度一的长度集合上首项系数为 $1/4+o(1)$。这是对长度的平均，不能据此排除每个长度的有理曲线分支。零行列式的排除 (1) 则没有例外长度。
