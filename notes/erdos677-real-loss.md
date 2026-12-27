# Erdős 677 的真实周期损耗与严格候选的方向

**对象。** 取两段实际起点 $m\ge n+k,\ n\ge0$，写
$$
 X=2m+k+1,\quad Y=2n+k+1,\quad d=m-n,\quad
 P_a=\prod_{i=1}^k(a+i),\quad M_a=\operatorname{lcm}_{1\le i\le k}(a+i),\quad
 \ell_a=P_a/M_a,\qquad A:B=\ell_n:\ell_m,\quad (A,B)=1.
$$
除最后一节明确改换系数外，始终使用这一对起点的真实损耗。下文研究 $k\to\infty$，假定 $X\le4Y$。这是纸笔证明。

**主要结论。** 设 $L=\log k$，$F=L^{3/2}/\sqrt{\log L}$。

* 对任意固定 $R>0$，存在 $c_R>0$，使 $k^{24}\le Y\le\exp(c_R F)$ 时有 $|\log(B/A)|\ll_R k/L^R$。两端对数之差小，但 $\log A,\log B$ 各自都至少为 $(1/256-o(1))k$，至多为 $(\log(4/\pi)+o(1))k$。
* 对任意固定 $P\ge24$，当 $k^{24}\le Y\le k^P$ 时有更强的 $|\log(B/A)|\ll_P k^{1-\delta_P}$，其中可取 $\delta_P=2^{-\lceil8(P+3)\rceil-12}$。
* 加上 $1<X/Y<\xi=(B/A)^{1/k}$（严格读数的一项前提），上述两种范围分别强迫 $d/m\ll_R L^{-R}$ 和 $d/m\ll_P k^{-\delta_P}$。因而对任意固定 $P$，充分大长度下，若 $Y\ge k^{24}$ 且 $d/m\ge k^{-\delta_P/2}$，严格候选的高度就必须超过 $k^P$。这一步无需完整碰撞。
* 最后一节确定[冻结部分周期](erdos677-frozen.md)的渐近临界比例。对 $X/Y\to\sqrt2$ 的例子，改换损耗而通过严格读数需要改动约 $18.45\%$ 的素数。无论事先指定哪些素数，固定低于约 $49.13\%$ 的比例仍允许联合构造。两数对应不同量词。

[六频筛](erdos677-sums.md)已在相应高度范围排除真实碰撞。这里考察只保留真实损耗和严格读数时还能推出什么，并未提高六频筛对原题已证明的无条件高度下界。

## 1. 用全部层的两个端点估计实际损耗

每个素数幂 $p^j$ 在窗口中命中 $r$ 次，对 $\nu_p(\ell_a)$ 的贡献为 $\max(r-1,0)$。当 $p^j<k$ 时至少命中一次，其他幂至多命中一次。因此精确地
$$
 \log\ell_a=\sum_{p^j<k}\left(\frac{k}{p^j}-1+
               \{a/p^j\}-\{(a+k)/p^j\}\right)\log p .             \tag{1}
$$
两段常数项完全相消。$j\ge2$ 时全部小数部分的贡献至多 $O(\sqrt k\log k)$，因每个 $p\le\sqrt k$ 上的总权至多 $\log k$。所以只需对 $a=m,n,m+k,n+k$ 分别估计
$$
 W(a)=\sum_{p<k}\bigl(\{a/p\}-1/2\bigr)\log p.
$$
这里所有 $a$ 均满足 $k^2\le a\le 5Y$。

**超多项式范围。** 可设 $R\ge1$。去掉 $p<k/L^{R+3}$ 后按倍长段 $N<p\le N'\le2N$ 分块。对 $1\le b\le L^{R+2}$，令 $Q=ba$。由[六频筛 §3](erdos677-sums.md)引用的 [Suzuki 引理 7](https://arxiv.org/pdf/1811.02556v2#page=14)，取该引理的参数为 $R+14$，有
$$
 \left|\sum_{N<p\le N'} e(Q/p)\right|
 \ll_R \bigl(N(\log Q)^{-R-14}+N^{3/2}Q^{-1/2}\bigr)(\log Q)^5
 \ll_R N L^{-R-8},                                                \tag{2}
$$
其中 $e(t)=\exp(2\pi i t)$。确实 $\log N\sim L$，$2L\le\log Q\le 2c_R F$（对充分大的 $k$）。先取 $c_R$ 足够小便满足引理的对数条件，且 $Q\ge k^2$ 使第二项由 $O(N L^{15/2}/\sqrt k)$ 控制。对端点作分部求和可加入权 $\log p$，损失至多 $O(L)$。求和各块并用带非负权的 Erdős–Turán 不等式，在截断频率 $\lfloor L^{R+2}\rfloor$ 下，任一半开区间的加权分布与均匀分布的总量误差为 $O_R(k L^{-R})$。带权形式也可先对有理权复制各点再取极限。积分这些区间的示性函数即得 $W(a)\ll_R k L^{-R}$。这就证明了第一个对数差上界。

## 2. 固定幂范围的幂次节省

下面给出与 (2) 不同的估计，以便在 $Y\le k^P$ 时有幂次节省。使用经典 van der Corput 二阶导数估计和 A 过程，参见 Graham 与 Kolesnik 的《Van der Corput’s Method of Exponential Sums》第 2 章。仅需的两个标准形式是，区间长度至多 $N$、$|f''|\asymp\lambda>0$ 时和的绝对值 $\ll N\sqrt\lambda+1/\sqrt\lambda$，以及将区间外补为零后
$$
 \left|\sum e(f(v))\right|^2
 \ll \frac{N^2}{H}+\frac{N}{H}\sum_{1\le h\le H}
       \left|\sum e(f(v+h)-f(v))\right|\quad(1\le H\le N).
$$
后者由平移 $H$ 次、Cauchy 不等式和展开平方得到。前者的切段证明也见[倒数筛 §3](erdos677-reciprocal-sieve.md)。

### 2.1 整数倒数和

置 $J=\lceil 8(P+3)\rceil,\ \rho=2^{-J-4}$。若 $I\subset[N,2N]$ 为任意区间，$N^{1/8}\le |Q|/N\le N^{6(P+3)}$，则
$$
 \left|\sum_{v\in I\cap\mathbb Z}e(Q/v)\right|\ll_P N^{1-\rho}.      \tag{3}
$$
为证此式，对 $j$ 次正步长差分的相位记
$$
 G_j=\frac{|Q|}N\prod_{i=1}^j\frac{h_i}N,\qquad
 1\le h_i\le\lfloor N^{1/4}\rfloor.
$$
实际求和区间要求所有平移点都在初始区间内。差分的积分公式表明其相位二阶导数绝对值处处 $\asymp_j G_j/N^2$，因 $1/x$ 的 $(j+2)$ 阶导数不变号。只要 $N^{1/8}\le G_j\le N^{3/2}$，二阶估计给出 $O_j(\sqrt{G_j}+N/\sqrt{G_j})=O_j(N^{1-1/16})$。若 $G_j>N^{3/2}$ 则作一次 $H=\lfloor N^{1/4}\rfloor$ 的差分，下一层的参数大于 $N^{1/2}$ 且至多为 $G_jN^{-3/4}$。每条路径至多作 $J$ 次差分，每次返回最多把节省指数减半，故得 (3)。

### 2.2 素数及其对数权

对 $k^{9/10}\le Z\le k,\ Z<Z'\le2Z$ 及 $k^2\le Q\le k^{P+2}$，证明
$$
 \sum_{Z<l\le Z'}\Lambda(l)e(Q/l)\ll_P Z k^{-\rho/32}.             \tag{4}
$$
以 $U=V=k^{1/5}$ 将 Möbius 函数 $\mu$ 和 von Mangoldt 函数 $\Lambda$ 在相应阈值截断。由 $\log=\Lambda*1,\ \mu*1=\mathbf 1_{\{1\}}$，有卷积恒等式
$$
 \Lambda=\mu_{\le U}*\log-\mu_{\le U}*\Lambda_{\le V}*1+
          \Lambda_{\le V}+\mu_{>U}*\Lambda_{>V}*1 .
$$
第三项在本区间为零。前两项合并外变量为 $r\le k^{2/5}$，各外系数绝对值至多 $1+\log r$，内和长度尺度 $N=Z/r\ge k^{1/2}$，参数为 $Q/(rN)=Q/Z$。因此 (3) 适用。内和的对数权可用分部求和加入，合计 $\ll_P Z k^{-\rho/2}(\log k)^3$。

末项分为 $r\asymp M,\ l\asymp N$ 的倍长块，$M,N\ge k^{1/5}/2,\ MN\asymp Z$，其中 $l$ 合并了后两个卷积变量，系数绝对值至多 $\sum_{v\mid l}\Lambda(v)=\log l$。对 $r$ 用 Cauchy 不等式，展开 $l,l'$ 的平方。对角线贡献至多 $O(M^2 N(\log k)^2)$。异项的 $r$ 区间为两段交集，倒数相位的参数满足
$$
 M^{1/8}\le\frac{Q|l-l'|}{Mll'}\asymp
             \frac{Q|l-l'|}{ZN}\le M^{6(P+3)}
$$
对充分大 $k$ 成立。下界用 $N\ll k^{4/5}$，上界用 $Q\le k^{P+2},\ M\ge k^{1/5}/2$。故由 (3)，每块贡献至多
$$
 O_P\bigl(MN\log k\,(N^{-1/2}+M^{-\rho/2})\bigr).
$$
合并 $O((\log k)^2)$ 个块并吸收对数即得 (4)。

去掉高次素数幂共花费 $O(\sqrt k\log k)$，去掉 $p\le k^{9/10}$ 花费 $O(k^{9/10}\log k)$。对剩余素数求和 (4)，取 $Q=ba$，$1\le b\le\lfloor k^{\rho/128}\rfloor$。Erdős–Turán 不等式给出 $W(a)\ll_P k^{1-\rho/256}$。由 (1) 得第二个对数差上界，$\delta_P=\rho/256$。

**回到方向。** 两种范围都只需 $1<X/Y<\xi$ 即有
$$
 0<\log(X/Y)<k^{-1}\log(B/A),\qquad d/m\le2\log(X/Y).
$$
第二式由 $2d=X-Y,\ X\le4m$ 及 $\log(X/Y)\ge(X-Y)/X$ 得到。特别地，[三阶系数](erdos677-conic-gap.md) $c_3$ 在这些真实候选上趋于 $96/175$。因此[候选数 §4](erdos677-count-read.md)的插值证明在此范围内对充分大的 $k$ 就排除了同一超平面上的四个严格候选，无须先用结式把高度提至 $k^{72k}$。

## 3. 分子分母有多大

仍在 §1 的超多项式高度范围。令
$$
 \mathcal U=\{p:\sqrt k<p<k,\ p\text{ 为素数},\ p\nmid k\},\quad
 e_p=\nu_p(\ell_m)-\nu_p(\ell_n),\quad N_k=k/\log k.
$$
在此集合 $e_p\in\{-1,0,1\}$。令 $I_k=\#\{p\in\mathcal U:e_p=-1\}/N_k$。由素数定理，$\#\mathcal U=(1+o(1))N_k$。任一子集的对数总量除以 $k$ 与其基数除以 $N_k$ 之差为 $o(1)$，一致于所有子集。因为 $p<k/\log k$ 的点数为 $o(N_k)$，其余点的 $\log p/\log k$ 一致趋于 $1$。被排除的素数在约分系数上的总权也为 $o(k)$，其中每个素数的绝对贡献至多 $\log k$。故 §1 给出
$$
 \frac{\log A}k=I_k+o(1),\quad
 \frac{\log B}k=I_k+o(1),\quad
 \frac{\#\{p\in\mathcal U:e_p=1\}}{N_k}=I_k+o(1).                \tag{5}
$$

### 3.1 方向发生有理共振时的联合分布

记 $t=p/k$，$\|z\|$ 为到最近整数的距离。定义周期为 $1$ 的函数
$$
 f_t(x)=\mathbf 1_{\{\{x\}\ge1-\{1/t\}\}},\qquad 0<t\le1.
$$
由整除计数 $e_p=f_t(m/p)-f_t(n/p)$。为了给出 $I_k$ 的极限，沿任意长度子列再取子列使 $m/n$ 收敛。分两种情形。

* 极限无理，或极限为既约 $a/b\ge1$ 且 $|bm-an|/k\to\infty$。此时 $t,\{m/p\},\{n/p\}$ 的极限为三个独立的均匀变量，故
$$
 I_k\longrightarrow I_\infty=\int_0^1\{1/t\}(1-\{1/t\})\,dt
                    =2-\log(2\pi).                              \tag{6}
$$
* 极限为既约 $a/b\ge1$ 且 $(bm-an)/k\to\lambda\in\mathbb R$。此时极限为
$$
 \big(t,\{a u+\lambda/(bt)\},\{b u\}\big),
$$
其中 $t,u$ 是独立均匀变量。因而
$$
 I_k\longrightarrow I_{a,b}(\lambda)
 =\int_0^1\int_0^1
       \big(f_t(bu)-f_t(au+\lambda/(bt))\big)_+\,du\,dt .          \tag{7}
$$

为证这两条规律，先把 $t$ 限在任一固定 $[\alpha,\beta]\subset(0,1]$。对任意固定整数频率 $(i,j)\ne(0,0)$，若 $Q=|im+jn|$ 满足 $Q/k\to\infty$，则
$$
 \sum_{\alpha k<p\le\beta k}e\big((im+jn)/p\big)=o(N_k).
$$
这是[六频筛 §3](erdos677-sums.md)的同一估计。$Q\ge kL^{24}$ 用 Suzuki 引理 7，取参数 $8$，必要时把 §1 的 $c_R$ 缩小到同时适用的常数。其余频率由素数定理余项分部求和，和式除以 $N_k$ 后为 $O_{\alpha,\beta}(k/Q)+o(1)$。每个固定频率都可使用同一个 $c_R$，因为乘固定常数只把 $\log Q$ 增加 $O_{i,j}(1)$。素数定理也给出零频率的极限。

第一种情形所有非零频率都满足此条件。第二种仅剩 $(i,j)=v(b,-a)$，其相位一致趋于 $v\lambda/t$，正好与 (7) 的分布相符。由 Weyl 判据及对 $t$ 划分小段得到所述联合分布。各边界处除去有限个 $t$ 后，示性函数的跳跃只落在零测集。最后让 $\alpha$ 趋于零，舍弃部分由素数定理控制。式 (6) 的积分以 $x=1/t$ 代换后，在 $[l,l+1]$ 上的贡献为 $(2l+1)\log(1+1/l)-2$，求和后用 Stirling 公式即得。

### 3.2 统一的正下界和近对角公式

两种极限中，给定 $t$ 的两个边缘变量均匀。因此单向分歧概率至多 $\min(\{1/t\},1-\{1/t\})$，给出
$$
 I_k\le\int_0^1\|1/t\|\,dt+o(1)=\log(4/\pi)+o(1).
$$
积分用 $x=1/t$ 后分部积分，得到 $\sum_{l\ge1}\log((l+1/2)^2/(l(l+1)))$，由 Wallis 乘积求值。

下界分两步。当 $a>b$ 时，对固定 $t$，式 (7) 中括号内两个函数之差的第 $b$ 个 Fourier 系数的绝对值为 $|\sin(\pi\{1/t\})|/\pi$，因为第二个函数只含 $a$ 的倍数频率。该差平均为零，故正部的积分至少为上述模长的一半。只取 $5/4\le1/t\le7/4$ 已得到大于 $1/256$ 的下界。

当 $a=b=1$ 时 $\lambda=\lim d/k\ge1$。圆周上长度为 $u$ 的区间平移 $v$ 后，只属于原区间的部分长度为 $\min(u,1-u,\|v\|)$，故
$$
 I_{1,1}(\lambda)=\int_0^1\min(\|1/t\|,\|\lambda/t\|)\,dt.
$$
在 $5/4\le x=1/t\le7/4$ 中，$\|\lambda x\|<1/16$ 的部分长度至多 $1/16+1/(8\lambda)$。事实上换元 $y=\lambda x$ 后，每个完整单位长度占用 $1/8$，余下不足单位长度的区间至多占用 $1/8$。因此至少 $5/16$ 的长度满足两个距离均不小于 $1/16$，再用 $x^{-2}\ge1/4$ 得下界 $5/1024>1/256$。

结合 (6) 和子列论证，对全部这些实际区间一致有
$$
 \boxed{\quad 1/256-o(1)\le I_k\le\log(4/\pi)+o(1).\quad}         \tag{8}
$$
特别地 $B$ 有一次素因子，故 $AT^k-B$ 在该素数处满足 Eisenstein 判据，$\xi$ 的次数恰为 $k$。当 $X/Y\to1$（这包括上文的全部真实周期严格候选）时，更精确地
$$
 \boxed{ I_k=\int_0^1\min(\|1/t\|,\|d/(kt)\|)\,dt+o(1). }          \tag{9}
$$
这里 $d/k$ 可以随 $k$ 改变。在有界收敛子列上用支配收敛。若 $d/k\to\infty$，积分中 $\{d/(kt)\}$ 与 $t$ 渐近独立均匀，按固定非零频率在任一 $[\alpha,1]$ 上分部积分即可。对均匀 $v$ 有 $\int_0^1\min(\|x\|,\|v\|)\,dv=\{x\}(1-\{x\})$，便回到 (6)。

## 4. 至少要改多少个素数，至多能任意冻结多少个

本节限定 $k^{24}\le Y\le k^P$，固定 $P\ge24$。沿任一子列设
$$
 \log(X/Y)\to\theta\in(0,1),\qquad I_k\to I.
$$
允许换用另一对起点的周期比 $B'/A'$，仍在原中心 $X,Y$ 上作严格五系数检验。沿用[冻结证明](erdos677-frozen.md)的约定，先将 $p\le\sqrt k$ 和 $kXY(X^2-Y^2)$ 的小于 $k$ 的素因子全部冻结，这只占 $o(N_k)$ 个。冻结意味着固定原两起点对应的完整周期剩余类。其他可用素数均可独立选择指数差 $-1,0,1$。

令 $\Phi_I(t)=\max(t/2,t-I)$。则有两条临界比例。

1. 在能让原中心满足 $1<X/Y<\xi'=(B'/A')^{1/k}$ 和 $\mathcal C_*$ 的选择中，改变指数差的最少素数个数为
$$
                 (\Phi_I(\theta)+o(1))N_k .
$$
2. 若任意预先冻结至多 $(\Phi_I(1-\theta)-\varepsilon)N_k$ 个素数，仍可找到满足上述检验的比值。反之允许冻结 $(\Phi_I(1-\theta)+\varepsilon)N_k$ 个时，已有一种冻结办法使检验不可能。这里 $\varepsilon>0$ 任意固定，比例超出 $[0,1]$ 时按实际集合截断。

**证明。** 由 §1，实际 $\log(B/A)=o(k)$。由配对展开，$\log(P_m/P_n)=k\log(X/Y)+O(k^3/Y^2)$。要通过首项方向就必须把对数比至少提高 $(\theta-o(1))k$。原指数差为 $-1,0,1$ 的各素数分别有 $2,1,0$ 个向上调整单位，每单位值为 $\log p$。由 (5) 及子集对数权的一致估计，在至多 $(s+o(1))N_k$ 个素数上能得到的最大增量除以 $k$ 为
$$
 Z_I(s)+o(1),\qquad Z_I(s)=\min(2s,s+I,1).
$$
这由先取负项、再取零项得到。全部可用素数的总增量除以 $k$ 趋于 $1$。$Z_I$ 在达到 $1$ 前的反函数即 $\Phi_I$。

若只准改变特定的一组素数，或把其补集全部冻结，只要可用增量超过 $\theta k$ 一个固定正比例，就满足[冻结证明式 (1)](erdos677-frozen.md)。具体而言，把可调素数全部置为 $1$ 或 $-1$ 给出可调对数范围的上、下端点。上端点比目标高出所需余量，下端点不高于原比值，因此也与目标相差至少 $(\theta-o(1))k$。该文的定理给出 CRT 实现及严格读数。因而第一条可由取最佳的调整集合达到，第二条则由最坏冻结后剩余的 $1-Z_I(s)$ 得到。若可用增量不足一个固定正比例，连首项方向也达不到。令余量趋于零，即得两条结论。

特别地，若 $X/Y\to\sqrt2$，则 (6) 给出 $I=2-\log(2\pi)$，两条比例分别为
$$
 \log\sqrt2-I,\qquad 1-\log\sqrt2-I .
$$
**范围。** 这里仅确定改变系数或部分冻结时的分界。对全部素数都在原起点取真实数据的情形，§1–3 给出了方向和支撑约束，仍没有证明其余接近对角线的严格候选必为空，也未构造这样的候选。
