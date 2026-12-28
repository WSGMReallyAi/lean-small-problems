# 共同整数能容纳多少个位置

2026-12-28。接[有限素数检验的分界](erdos677-fold.md)、[长度谱](erdos677-spectrum.md)和[位置质量](erdos677-localpay.md)。研究目标是[原始 677](https://www.erdosproblems.com/677)。以下不假定它成立。**尚未排空所有反例。** 新结果分别说明一份共同的素数幂表能限制什么，精确的共享因子仍允许什么，以及在哪一步必须用到共享因子的大小。

设 $k\ge1$，$a\ge0$，记
$$
 I_a=(a,a+k],\quad P(a,k)=\prod_{i=1}^k(a+i),\quad
 M_a=M(a,k)=\operatorname{lcm} I_a,\quad
 f_a=P(a,k)/M_a,\quad L_k=M(0,k).
$$
对 $a<b$，写 $A=M_a,\ B=M_b,\ G=\gcd(A,B)$。真碰撞还须 $b\ge a+k$ 且 $A=B=G$。以下特别区分三种信息。

| 情形 | 本次结论 |
| --- | --- |
| 两段只在给定的有限素数上与 $G$ 的指数一致 | §2 精确刻画全部可用的最高阶差分值，任意给定位置下界都能达到 |
| 连未指定的素数也要求 $\gcd(A,B)=G$，并在 $p\mid G$ 上两段指数都恰好相同 | §3 可同时实现任意可数序列的合法值。§4 固定跨段公因数表。§5 在同一张表内还可从两侧逼近相等 |
| 要求 $A=B=G$ | §6–7 给出所有高度上的等价判据。要求共享量足够大，并要求两个平方表达式之差落在指定区间。仍缺二者不可兼得的证明 |

§1–4、§6–7 的 Lean 覆盖范围在各节标明。§5 为纸笔证明，不参与 Lean 依赖。代码采用零起下标，§1–3 的阶数 $r=k-1$，§6–7 切去 $t$ 项后重新取 $r=k-t$。

## 1. 交错差分的值恰是最大公因数

令
$$
 T_r(a)=(r+1)\binom{a+r+1}{r+1}=\frac{P(a,r+1)}{r!}.
$$
本库 [Cross.scale、at_member](../LeanSmallProblems/Erdos677/Gcd.lean) 已使用这个归一化，最小公倍数与二项式系数之比另见 [BlockRatio](../LeanSmallProblems/Erdos677/BlockRatio.lean)。新用法是让所有位置共用一个分子 $N$。当 $M(a,r+1)\mid N$ 时，有
$$
 \boxed{\quad
 \frac{N}{T_r(a)}
 =\sum_{i=0}^{r}(-1)^i\binom ri\frac{N}{a+i+1}
 =\gcd_{0\le i\le r}\left(\binom ri\frac{N}{a+i+1}\right).
 \quad} \tag{1}
$$
第一个等号由 $1/T_r(a)-1/T_r(a+1)=1/T_{r+1}(a)$ 归纳。公因数整除交错和。反过来切开乘积有
$$
 T_r(a)\binom ri=(a+i+1)\binom{a+i}{i}\binom{a+r+1}{r-i},
$$
所以交错和又整除每个无符号项。对任意整数倍数测试 $W\ge0$，
$$
 T_r(a)\mid W\quad\Longleftrightarrow\quad
 \forall i\le r,\quad a+i+1\mid W\binom ri . \tag{2}
$$
Lean 见 [PascalPeak.step、entry](../LeanSmallProblems/Erdos677/PascalPeak.lean) 和 [PascalSum.expand、gcd_eq、test](../LeanSmallProblems/Erdos677/PascalSum.lean)。

**多个测试同时使用。** 取任意有限组连续子窗口，令 $x$ 遍历被覆盖的整数。在每个含 $x$ 的测试中取该位置对应的二项式系数，令 $g_x$ 是这些系数的最大公因数。记 $M$ 为全部 $x$ 的最小公倍数，$T$ 为各测试分母 $T_r$ 的最小公倍数。由 (2) 交换两个全称量词，
$$
 T=\operatorname{lcm}_x\frac{x}{\gcd(x,g_x)},\qquad
 \frac MT=\gcd_x \frac Mx g_x\quad\Bigm|\quad \operatorname{lcm}_x g_x. \tag{3}
$$
第二个等号也可直接把 (1) 取最大公因数。漏测位置另算，不能当作 $g_x=1$。

这个上限对固定形状的任意共同平移是最优的。写 $x=a+i$，$C=\operatorname{lcm}_i g_i$，跨度为 $w$。对每个 $p\mid C$ 选使 $v_p(g_i)=v_p(C)$ 的位置 $i$，再令 $a+i$ 被 $p^{v_p(C)+u}$ 整除，其中 $p^u>w$。其他位置的指数都小于 $u$，所以 (3) 右端最大公因数中每一项都被 $p^{v_p(C)}$ 整除。中国剩余定理让这些要求同时成立，且可把 $a$ 任意提高。因此所有平移都无损当且仅当每个 $g_i=1$。这一多测试推论及最优性为纸笔推导，不保证达到上限的平移还满足两段同值。

## 2. 固定 $G$ 后的准确取值范围

设 $r=k-1$，定义
$$
 H_a=\frac{M_a}{T_r(a)}=\frac{(k-1)!}{f_a},\qquad
 B_k=\frac{L_k}{k}.
$$
由 $f_a\mid(k-1)!$ 和 $M_a\mid L_k\binom{a+k}k$ 得 $H_a\in\mathbb N_{>0},\ H_a\mid B_k$。$H_a$ 可以在没有给定 $G$ 时计算。只有在 $M_a=G$ 时它才等于 $G/T_r(a)$。同值的全部起点按从小到大排列时，$H_a$ 严格递减，因为 $T_r$ 严格递增。这个容量约束连相互重叠的窗口也管。

令 $G>0,\ L_k\mid G$。在素数 $p$ 处记
$$
 e=v_p(G),\quad E=\lfloor\log_p k\rfloor,\quad
 w=p^{e+1}-k,\quad J=\min(E,\lfloor\log_p w\rfloor),
 \qquad u_p=\#\{1\le j\le J:p^j\nmid k\}.
$$
这里 $e\ge E,\ w\ge1$，$u_p=\max(0,J-v_p(k))$。取
$$
 \mathcal H_k(G)=
 \{h\in\mathbb N_{>0}: h\mid B_k,\quad v_p(B_k)-v_p(h)\le u_p
                 \text{ 对所有 }p\mid B_k\}. \tag{4}
$$
集合中的 $h$ 取正因数。若把 $D=\prod_{p\mid B_k}p^{u_p}$，则 $\mathcal H_k(G)=\{B_k/d:d\mid D\}$，其大小为 $\prod_{p\mid B_k}(u_p+1)$。这里用到 $v_p(B_k)=E-v_p(k)$。

**两个不同的结论。**

* 真实实现满足 $\#\{a:M_a=G\}\le|\mathcal H_k(G)|$。若右边为一，则全部起点中至多一个实现。Lean 对任意有限起点集给出该不等式。
* 固定任意有限素数集 $\Sigma\supseteq\{p:p\mid B_k\}$。只要求 $\forall p\in\Sigma,\ v_p(M_a)=v_p(G)$ 时，$H_a$ 的像**恰好**为 (4)。每个允许的 $h$ 至少占据一个完整同余类，所有 $h$ 可用相同步长 $\prod_{p\in\Sigma}p^{v_p(G)+1}$。步长这么长的每段起点中都能取到每个 $h$。这不意味着每个 $h$ 都有真实实现。

**证明。** 令 $q=p^j$。由损耗的逐层计数，
$$
 v_p(B_k)-v_p(H_a)=v_p(f_a)-v_p(f_0)
 =\sum_{1\le j\le E}{\bf1}_{a\bmod q+k\bmod q\ \ge q}. \tag{5}
$$
若 $v_p(M_a)=e$，则 $x=a\bmod p^{e+1}<w$，否则会命中禁止幂。当 $w<q\le p^E$ 时，$k\bmod q=q-w$，而 $x\bmod q<w$，该层不会进位。$q\mid k$ 也不进位。这就给出 (4) 的上界。

反过来，在 $0\le x<p^J$ 中，进位数从零到 $u_p$ 无缺口。归纳加入第 $j$ 层时，阈值是 $q-(k\bmod q)$。若阈值不小于 $p^{j-1}$，所有旧代表可原样保留。若较小，则给每个旧代表加 $p^{j-1}$，旧层不变，新层全加一。未覆盖的一端用 $0$ 或 $p^j-1$ 填上。该证明包括 $p=2$。

对选定的 $x$ 取 $b=p^e-p^E+x$。有 $b<p^e\le b+k<p^{e+1}$。最后一个严格不等式在 $e=E$ 时来自 $x<w$，在 $e>E$ 时来自 $b,k<p^e$。因此 $b$ 恰命中目标最高层，且保留 $x$ 的低位。对每个素数同时指定这些类即可。

见 [PascalRoom.fill、top_balance](../LeanSmallProblems/Erdos677/PascalRoom.lean)、[PascalLimit.upper、realize](../LeanSmallProblems/Erdos677/PascalLimit.lean)、[PascalPack.packing、box、exact_range](../LeanSmallProblems/Erdos677/PascalPack.lean)。乘积形式的基数由 (4) 直接推得，Lean 使用因数集的筛选形式。

## 3. 所有素数一起看，精确共享仍能无限重复

**定理（Lean）。** 给定 $G>0,\ L_k\mid G$，任意有限素数集 $\Sigma$、任意序列 $h_i\in\mathcal H_k(G)$ 和任意起点下界序列 $N_i$。存在 $a_i\ge N_i$，使
$$
 \begin{aligned}
 &a_i+k\le a_{i+1},\qquad H_{a_i}=h_i,\qquad M_{a_i}>G,\\
 &v_p(M_{a_i})=v_p(G)\quad(p\in\Sigma\text{ 或 }p\mid G),\\
 &\gcd(M_{a_i},M_{a_j})=G\qquad(i\ne j).
 \end{aligned} \tag{6}
$$
这里的最大公因数等式没有素数范围限制。等价地，$M_{a_i}=G u_i$，所有 $u_i>1$，它们与 $G$ 互素且两两互素。允许 $h_i$ 重复，也可先将整个有限集合 (4) 按严格递减顺序取一遍。

证明时令 $W$ 从 $G$ 开始，每添加一段就乘上该段的最小公倍数。下一步将 $W$ 的所有素因子加入 §2 的检验集。在旧段独有的素数上，要求新段的指数为零。于是 $\gcd(M_{\rm new},W)=G$，与任一旧段的最大公因数也恰好为 $G$。把下一起点选到 $G$ 以上即可强制严格大于 $G$。见 [PascalShare.attach、stream](../LeanSmallProblems/Erdos677/PascalShare.lean)。

这一步扩展了[固定平移的有限检验](erdos677-fold.md)，也改变了量词。这里同时实现任意多段并控制整个共享部分，间距由构造选取。旧定理可预先固定间距。一条定理不能代替另一条。特别地，(6) 只使 $G\mid M_{a_i}$，对真实因数段还必须有 $M_{a_i}\mid G$。不能拿 (6) 当成原题反例，也不能据此否定直接使用后一方向的方法。

**这个容量何时足以压到一个值？** 对全部 $k\ge4$ 和每个 $L_k\mid G$ 的正整数 $G$，都有 $|\mathcal H_k(G)|\ge2$。由伯特兰定理选 $k/2<p<k$。可以对 $\lfloor k/2\rfloor$ 调用定理，偶数端点 $k\ge4$ 不可能是所得素数。于是 $p\ge3,\ p\nmid k$，且
$$
 p^{v_p(G)+1}-k\ge p^2-k\ge p.
$$
所以第一层未被截掉。$B_k$ 和 $B_k/p$ 都允许，严格按这个顺序出现也没有问题。更一般地，可将 $B_k$ 除以该开区间内任意子集的素数之积，仍满足 (4)。故单靠这份计数绝不可能在未知的大长度上给出容量一。

[PascalTwo.never_single、ordered_pair](../LeanSmallProblems/Erdos677/PascalTwo.lean) 复用 Mathlib 的伯特兰定理，核验了对每个 $k\ge4$、每个这样的 $G$ 都有两个允许值，且在任意高处存在不交、严格降序、满足 (6) 的一对。任意子集的加强是 (4) 的纸笔推论。这里的模拟甚至适用于已知 677 成立的 $k=4$，能区分检验不足和原题真假。

## 4. 保留整张表究竟固定了什么

记 $C_{ij}(a,b)=\gcd(a+i,b+j)$，$1\le i,j\le k$。由 [MatrixLaw.rectangle](../LeanSmallProblems/Erdos677/Matrix.lean)，全表最小公倍数为 $G=\gcd(M_a,M_b)$。两个有序起点对 $(a,b),(n,m)$ 的全表相同当且仅当
$$
 \gcd(M_n,M_m)=G,\qquad n\equiv a,\quad m\equiv b\pmod G. \tag{7}
$$
必要性由逐格整除两处的位移得出。反过来，每一旧格值整除 $G$，因此也整除新格值，交换两对起点即可。**已知一张确切的表，真碰撞的起点对至多一个**，因为真碰撞时 $a+k,b+k\le G$，直接取 (7) 的最小非负代表即可。最小代表是否仍保持原表，以及两段是否确实实现 $G$，仍需验证。

沿固定正整数方向 $(u,v)$，若 $v(a+k)<ub$，则 $\delta_{ij}=u(b+j)-v(a+i)>0$。令 $T$ 是任意指定正模数与全部 $\delta_{ij}$ 的公共倍数。对所有 $l\ge0$，取
$$
 n=a+uTl,\qquad m=b+vTl .
$$
新旧两格的最大公因数都整除同一个 $\delta_{ij}$，且两个输入都按它同余，故全表不变。见 [PascalCells.profile、ray](../LeanSmallProblems/Erdos677/PascalCells.lean)。若另要求 $u<v$，两段始终保持分离。指定模数可包括 $L_k$ 以保留 $H_a,H_b$。

## 5. 固定整张表以后，实数高度还可逼得多近

**纸笔定理，尚未在 Lean 核验。** 固定任意实际样本 $a_0,b_0$，要求 $H_{a_0}=h>h'=H_{b_0}$。给定任何额外正模数 $D_0$。记
$$
 R(x)=\big((k-1)!\,M_x\big)^{1/k},\qquad
 \lambda=(h/h')^{1/k},\qquad \mu=(k+1)/2 .
$$
指定正负号中的任意一个，都有无穷多对不交窗口 $n,m$，满足

* $(n,m)\equiv(a_0,b_0)\pmod {D_0}$，保留两个 $H$ 和整张矩阵 $C_{ij}$；
* $R(m)-R(n)$ 具有指定符号，且
$$
 0<|R(m)-R(n)|\ll
 \frac{1}{n}\left(\frac{\log n}{\log\log n}\right)^2. \tag{8}
$$

隐常数可依赖固定样本、模数和长度。由 §3 可先对每个 $k\ge4$ 选定任意正倍数 $G$（$L_k\mid G$）和两个不同的允许值，给出这样的样本。指定有限素数处的指数也可以全部保留。这里连全表都严格相同，不能由根号尺度上的固定正间隔推出矛盾。仍未触及误差仅为 $C/n$ 的全部检验，更未触及精确相等。

**证明。** 首先 $\lambda$ 无理。否则写成既约 $P/Q>1$，有 $P^k\mid h\mid L_k$。取 $p\mid P$，则 $p^k\mid L_k$，但 $p^k\ge2^k>k$。同时，若 $H_x$ 固定，则
$$
 R(x)=H_x^{1/k}P(x,k)^{1/k}
 =H_x^{1/k}\big(x+\mu+O_k(x^{-1})\big).
$$
最后一步将 $P(x,k)$ 的前两项与 $(x+\mu)^k$ 比较，再用幂差分解。

选足够大的固定整数 $B_0\ge32k^2$。取 $D$ 为 $D_0,L_k$ 的公倍数，并令它含 $p\le B_0$ 和 $p\mid G$ 的所有素数。对每个 $p\mid D$，把 $v_p(D)$ 提高到严格大于样本两段中每一项的 $p$ 指数。这样在指定的两个剩余类内，$p\mid D$ 的所有格值均已固定，两个 $H$ 则由 [Period.periodic](../LeanSmallProblems/Erdos677/Period.lean) 固定。对 $p\nmid D$ 只须禁止新共享。

取无穷多既约逼近 $P/Q$ 满足 $|\lambda-P/Q|<Q^{-2}$，这是初等的狄利克雷逼近定理。也可直接将 $0,\lambda,\ldots,N\lambda$ 的小数部分放入 $N$ 个等长格，作差约分，利用无理性保证约分后的分母无界。设
$$
 T=\left\lceil16k^2\frac{\log Q}{\log\log Q}\right\rceil,\qquad c=(\lambda-1)\mu .
$$
只看充分大的 $Q$。指定符号 $\sigma\in\{-1,1\}$，在
$$
 d\equiv Qb_0-Pa_0\pmod D,\qquad
 6DT\le \sigma(d-Qc)\le8DT
$$
中取该剩余类里连续的 $T$ 个值。在每条直线 $Qm-Pn=d$ 上要求 $n\equiv a_0,m\equiv b_0\pmod D$。代入后因 $\gcd(P,Q)=1$ 有整数解，解的步长是 $(DQ,DP)$。从首个 $n\ge DQT$ 的解开始各取 $T$ 项，故 $DQT\le n<2DQT$。有
$$
 m-\lambda n-c=(P/Q-\lambda)n+(d-Qc)/Q.
$$
第一项绝对值至多 $2DT/Q$，第二项具有指定符号且绝对值在 $6DT/Q$ 和 $8DT/Q$ 之间。因此 $m/n\to\lambda>1$，最终不交，且根号展开中的 $O_k(1/n)$ 不会改变符号。由于 $n\asymp QT$，已经得到 (8) 的尺度。

下面从这 $T^2$ 个点删去有额外共享素数的点。固定一格 $(i,j)$，若 $p\nmid D$ 同时整除 $n+i,m+j$，则
$$
                 p\mid d+Qj-Pi.
$$
至多 $k^2$ 条直线使某个右端为零，先整条删去，代价至多 $k^2T$。在其余直线上，对固定 $p$ 和固定格，沿线步数至多落在模 $p$ 的一个类中，因为 $D$ 是单位，且 $P,Q$ 至少一个是单位。

* 对 $B_0<p\le T$，合格的 $d$ 至多有 $T/p+1$ 个，每条线上至多再损失 $T/p+1$ 个点。总数至多 $4k^2T^2\sum_{j>B_0}j^{-2}\le T^2/8$。
* 对 $p>T$，每个非零的 $d+Qj-Pi$ 绝对值至多为固定常数乘 $Q$，其大于 $T$ 的不同素因子数至多 $\log(O(Q))/\log T\le 2\log Q/\log\log Q$。每个至多删掉线上一个点。全部直线和格子的损失至多 $T^2/8$。

仍有点留下。所有 $p\nmid D$ 都不会在任何格子中新出现。结合小素数的保护便得全表不变。这个证明不需要对沿线的任意素数事件作独立性假设，也不要求 $\lambda$ 的部分商有界。

**限制。** 在这一族中 $G$ 固定，$M_n/G$ 与 $M_m/G$ 一起无界。$|M_n-M_m|$ 的量级可达 $n^{k-2}(\log n/\log\log n)^2$，所以 (8) 不表示两个整数只相差一个很小的绝对常数。该构造也未在改变样本时给出关于 $G$ 的一致常数。

**与真正相等所需精度比较。** 固定 $k,h,h'$，置 $X=n+\mu,\ Y=m+\mu,\ c_k=(k^2-1)/24$。对中心偏移 $i-\mu$ 成对展开，有
$$
 P(n,k)^{1/k}=X-c_k/X+O_k(X^{-3}).
$$
这里用到了 $\sum_i(i-\mu)^2=k(k^2-1)/12$，所有奇次幂和为零。若真有 $M_n=M_m$，就必须有
$$
 Y-\lambda X=-c_k(\lambda-\lambda^{-1})/X+O_{k,h,h'}(X^{-3}).
$$
参见[既有中心矩展开](erdos677-moment-window.md)。上面的构造能取相同符号，且对任意固定 $\varepsilon>0$ 达到 $o(X^{-1+\varepsilon})$。不过本构造选择的偏移乘以 $X$ 后大小趋于无穷，无法检验这个特定系数。此处严格区分任意接近指数一和达到指数一并命中系数。

## 6. 用公共因子作为离散步长

前面的问题是，准许 $M_a,M_b$ 都含有 $G$ 时，各自仍可乘上无界的独有因子。下面给出一个能消去独有因子的充分条件，并证明真碰撞必满足相应检验。

任意 $k=r+t,\ r\ge0,\ t\ge1,\ a<b$，定义
$$
 s=P(a+r,t),\quad z=P(b+r,t),\qquad
 Y_a=\frac{P(a,r)(s+1)}{f_a},\quad
 Y_b=\frac{P(b,r)(z+1)}{f_b}.
$$
这些有理数由前缀积、尾段积和周期损耗算出。$0<s<z$，且
$$
 Y_a=A+\frac{P(a,r)}{f_a}=A(1+1/s),\qquad
 Y_b=B+\frac{P(b,r)}{f_b}=B(1+1/z).
$$

**单向判据。** 令 $D=M(a,r)$，空前缀取一，则
$$
 \boxed{\quad A=B\quad\Longleftrightarrow\quad
       D\mid B,\qquad 0<Y_a-Y_b<D .\quad} \tag{9}
$$
事实上 $D\mid A$，且 $f(a,r)\mid f_a$，所以 $0<Y_a-A\le D$。若 $A=B$，早段的相对修正严格较大，差严格介于零与 $D$ 之间。若 $A<B$ 且 $D\mid B$，则 $A+D\le B$，故 $Y_a<Y_b$。若 $A>B$ 且 $D\mid B$，则 $A-B\ge D$ 且 $A/s>B/z$，故 $Y_a-Y_b>D$。全程没有起点高度限制，甚至只需 $a<b$。

**为何特别看四项。** 当 $t=4$ 时，
$$
 s+1=\left((a+r+1)(a+r+4)+1\right)^2 .
$$
另一边同理。于是 (9) 是早段长度 $k-4$ 的前缀单向整除晚段，外加两个带权整数平方之差落在开区间的检验。权重为前缀积除以周期损耗。可先清分母，完全不用浮点数。见 [PascalClose.criterion、square_test](../LeanSmallProblems/Erdos677/PascalClose.lean)。

这里要避免误读。只删去任意多项而把原尾积加一，并没有自动简化计算。四项的价值在于能直接写成二次式的平方。且 $D\mid B$ 单独不够，开区间也还须证明为空。反复删除没有得到较短长度的等长碰撞，不能以此归纳。

## 7. 不指定任何前缀整除的跨位置判据

继续记 $G=\operatorname{lcm}_{i,j} C_{ij}=\gcd(A,B)$，并设
$$
 W=\frac{P(a,r)}{f_a}\frac{z-s}{z+1},
 \qquad Z=\frac{z}{z+1}(Y_a-Y_b).
$$
则有一个精确的离散关系
$$
 Z-W=A-B\in G\mathbb Z.
$$
由于 $0<W<A$，得到
$$
 \boxed{\quad A=B\quad\Longleftrightarrow\quad W<G\ \text{且}\ 0<Z<G .\quad} \tag{10}
$$
必要性用 $G=A$，充分性只用 $G$ 为公共因子。前一个严格界是共享量的下界，后一个要求有符号的修正差落进同一宽度内。两者一起才把同余升级为相等。前缀整除可保证 $G\ge D\ge P(a,r)/f_a>W$，但 (10) 允许只用全表的公共部分。

在 Lean 中取 $F=f_a f_b,\ U=f_bP(a,r),\ V=f_aP(b,r)$。统一乘 $(z+1)F$，三个量 $W,Z,G$ 分别变为
$$
 U(z-s),\quad z\big(U(s+1)-V(z+1)\big),\quad
 K=(z+1)F\operatorname{lcm}_{i,j}C_{ij}.
$$
[PascalBridge.residue、certify、whole](../LeanSmallProblems/Erdos677/PascalBridge.lean) 先证明清分母恒等式，再以严格不等式表示带符号的差，避免自然数截断。

**与 §5 的分界。** 固定 $k>4$，取 $t=4$。在 §5 的序列上 $m/n\to\lambda>1$，$f_n$ 固定，故
$$
 W\sim \frac{1-\lambda^{-4}}{f_n}\, n^{k-4}.
$$
表的共同部分 $G$ 一直不变，这条序列最终必定在 $W<G$ 处失败。因而上述反构造没有排除联合使用共享量和高度的路线。对于 $t=4$，$\lambda$ 趋近一或长度变化时不能直接使用这一固定参数的渐近式。

**剩余的闭合问题。** 对所有 $b\ge a+k$，要从其他信息推出 $G\le W$ 或 $Z\le0$ 或 $G\le Z$。这与 677 等价，不能用 (10) 自己充当排除证明。尤其只在 $Z-W$ 上再作同余比较没有新信息。可以把下一条独立尝试具体限定为下述问题。

> 取 $r=k-4$，固定两个前缀和周期损耗。早段前缀的全部最高幂必须在晚段出现。能否从这些命中的具体位置证明，两项带权平方的差在正时至少为 $M(a,r)$？只须处理 $b\ge a+k$。首先检查拟用估计能否区分 (7) 中同一表的最小代表和其全部较高平移。

这个问题保留了前缀必须被真实覆盖的要求。用 §3 的模拟数据删去这个要求，会允许根本不在 $G$ 的因数段内的起点。当前没有证明该平方间隔，亦没有从该条件无条件产生更小反例的定理。

## 8. 复用、验证及范围

* 已有技术包括 [Farhi–Kane 的连续积损耗与精确周期](https://arxiv.org/abs/0808.1507)、本库的 [Period](../LeanSmallProblems/Erdos677/Period.lean)、[ShiftPeak](../LeanSmallProblems/Erdos677/ShiftPeak.lean)、[MatrixLaw](../LeanSmallProblems/Erdos677/Matrix.lean) 和 [Cross](../LeanSmallProblems/Erdos677/Gcd.lean)。本次把损耗的逐层公式用于指定最高幂后的进位取值，重用了两段任意子矩形的最小公倍数恒等式。伯特兰定理调用 Mathlib 的 `Nat.exists_prime_lt_and_le_two_mul`。
* 另查了 [本库文献核验](erdos677-literature.md)、[已有多段投影](erdos677-translates.md) 和 alphaXiv 对等最小公倍数、二项式行最小公倍数、倒数差分的检索结果。没有据此引入未经核对的论文结论，检索不构成原创性声明。§5 只使用正文给出的初等论证和固定阶幂的展开。
* Codex（GPT-6）补充十个 Pascal 模块，陈述按本页推导编写。`lake build LeanSmallProblems.Erdos677.All` 通过。72 条公开结论逐条核对公理，仅使用标准公理的子集。Lean MCP 的 `lean_diagnostic_messages` 检查十个新文件及聚合文件，均返回完整结果且无诊断。退出时 Python 异步子进程清理打印 `Event loop is closed`，发生在完整回执之后。原题文件第 64 行仍保留原缺口。未运行数值枚举，未作独立人工或第二模型复核。
