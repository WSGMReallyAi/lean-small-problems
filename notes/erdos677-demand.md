# Erdős 677　逐行最优值、位移矩与第一次高层命中

2026-12-29。接[上一轮共同间距与逐行拼接](erdos677-quota.md)。用户提出比较多条路线保留的信息、在深入前检验闭合性。Codex 完成本轮推导与形式化。**没有证明原始猜想，也没有排除此前未覆盖的整个反例分支。**

本轮先解两个方法问题，再回到真实区间。

1. 一次漏掉一个素因子，是否保证最后会暴露出较小的冲突？[同一对区间的纸笔构造](erdos677-demand-model.md)表明没有此保证。任意多个不同素数可组成一个必须全部联查的需求。奇数长度的中心情形还能在同一张表上同时满足行列容量。
2. 位移能否承载任意位置权重？只准用位移作加法校正，权重必为等差数列。保留每个素数第一次越过低层的位置后，任意处处非零的整数权重都给出精确判据。但在每个素数上，它们都只将同一个指数差乘以非零数。
3. 选偏离中心四分之一的权重，原题可化为一个连续量与一个算术量的相等问题。连续量严格为负且随起点严格增加。算术量在真实非碰撞模型里两种符号都能出现，不能仅凭符号闭合。见第 5、6 节。

## 1　同一位置只能选择一次时的目标函数

设 $k\ge1$，$d\ge k$，起点为非负整数。早段第 $i$ 项为 $x+i$，晚段第 $j$ 项为 $x+d+j$，$1\le i,j\le k$。写
$$
 L=\operatorname{lcm}(1,\ldots,k),\quad
 M_x=\operatorname{lcm}_{i}(x+i),\quad P(x)=\prod_i(x+i),\quad \ell_x=P(x)/M_x,
 \qquad H_i=M_{d-i}.
$$
给定起点集合 $T$，定义
$$
 b_i(s)=(s+i,H_i),\qquad
 \mathcal F_T(m)\iff \exists s_1,\ldots,s_k\in T,\quad m\mid\prod_i b_i(s_i).
$$
$A>0$。令
$$
 J_T(A)=\max\{m:m\mid A,\ \mathcal F_T(m)\}
       =\max_{s_i\in T}\left(A,\prod_i b_i(s_i)\right).
$$
空集的最大值约定为 0。这里括号表示最大公因数。取 $b_i$ 不损失信息，每个位置允许的值就是这些数的因子。可行需求向下封闭。即使 $T$ 无限，$A$ 的因子仍有限。

若 $T=\{s:T_0(s),\ A\le P(s)<2A,\ M_{s+d}<2M_s\}$，则
$$
 J_T(A)=A\iff\exists x,\quad T_0(x),\quad P(x)=A,\quad M_x=M_{x+d}.       \tag{1}
$$
这就是上一轮 [QuotaChoice.fixed](../LeanSmallProblems/Erdos677/QuotaChoice.lean) 的最优化形式。特别地 $A=P(t)$ 时唯一可能是 $x=t$。见 [DemandOpt.select_iff、exact_iff](../LeanSmallProblems/Erdos677/DemandOpt.lean) 和 [DemandProfile.total](../LeanSmallProblems/Erdos677/DemandProfile.lean)。

**带宽公式。** 不再要求上述 $T$ 的具体形式。只假设 $t\in T$，$A=P(t)$，且 $A\le P(s)\le A+B$ 对所有 $s\in T$ 成立。令
$$
 E=\frac{M_t}{(M_t,M_{t+d})},\qquad J_0=\prod_i b_i(t)=\frac{A}{E}.
$$
最后的等式来自 $b_i(t)=(t+i,M_{t+d})$ 和单向缺失总积公式，见 [DemandMix.real、budget](../LeanSmallProblems/Erdos677/DemandMix.lean)。若 $m\mid A$ 且 $m>B$，则
$$
 \mathcal F_T(m)\iff m\mid J_0,\qquad
 J_0\le J_T(A)\le\max(J_0,B).
$$
证明是混合乘积 $\prod_i(s_i+i)$ 落在 $[A,A+B]$，又被 $m$ 整除，于是只能等于 $A$。各 $s_i\ge t$，故全部等于 $t$。特别地 $B\le J_0$ 时精确得到 $J_T(A)=J_0$。见 [DemandNarrow](../LeanSmallProblems/Erdos677/DemandNarrow.lean)。若真实碰撞存在，$E=1$，再缩小带宽仍留下 $J_T(A)=A$。这条路线自身没有严格递降。

## 2　把全部需求压缩到删去一重的情形

定义 $h_i=(t+i,L)$，$D_i=(t+i)/h_i$，$C=\prod_i h_i$，$Q=\prod_i D_i$。则 $A=CQ$，$LQ=M_t$，$C=L\ell_t$，后两式用 [QuotaAxis.total](../LeanSmallProblems/Erdos677/QuotaAxis.lean)。$C,Q$ 可以共有素因子。

设 $T$ 只含 $s\equiv t\bmod L$ 的起点。每个 $b_i(s)$ 都含 $h_i$，所以任何一次选择之积都是 $Cw$。假设 $A$ 不可行，而每个素数 $p\mid Q$ 都使 $A/p$ 可行。那么对所有 $m\mid A$，
$$
        \mathcal F_T(m)\iff \exists\text{ 素数 }p\mid Q,\ m\mid A/p,
        \qquad J_T(A)=A/\operatorname{minFac}(Q)\quad(Q>1).             \tag{2}
$$
证明确实不需要互素性。若 $Cw$ 覆盖 $m$，则 $m\mid C(Q,w)$。因为 $Q\nmid w$，存在素数 $p\mid Q$ 使 $(Q,w)\mid Q/p$。反向由向下封闭。若 $(C,Q)=1$，判据还等价于 $Q\nmid m$。见 [DemandPeak](../LeanSmallProblems/Erdos677/DemandPeak.lean)。

怎样在真实窗口里同时满足 (2) 的所有前提？若 $T$ 包含 $[t,t+b)$ 中的所有同相位起点，且 $a_i\mid H_i,\ (L,a_i)=1,\ L a_i\le b$，中国剩余定理给出 $s_i\in T$ 使 $a_i\mid s_i+i$。于是 $C\prod_i a_i$ 可行。对每个 $p\mid Q$ 分别做到 $\prod a_i=Q/p$ 即可。[DemandRoute](../LeanSmallProblems/Erdos677/DemandRoute.lean) 和 [DemandProfile.profile、optimum](../LeanSmallProblems/Erdos677/DemandProfile.lean) 在 Lean 中完成了从这些分配假设到 (2) 的桥接。

[纸笔构造第 1 至 6 节](erdos677-demand-model.md)证明这些分配能在同一组参数上实现。对任意 $0<\epsilon<1$、所有充分大的 $k$、任意 $2\le c\le k-1$，取 $d=t+c$。可令 $t$ 任意大，$Q$ 的素因子个数和最小素因子都任意大，见证同处任意预先缩小的固定相对宽度带，且 $1<M_{s+d}/M_s<1+\epsilon$。若放开相位，(1) 的带内所有 $Cv$、$v\mid Q$ 的判定仍然精确，(2) 对一般 $m$ 的结论不能直接搬过去。

## 3　为什么同时看列会出现一个新量

对正表 $U$，给第 $i$ 行与第 $i$ 列相同权重 $w_i\in[0,D]$，若每行每列积均至多 $X$，则
$$
 \left|\sum_{i,j}(w_j-w_i)\log U_{ij}\right|
 \le D\left(k\log X-\log\prod_{i,j}U_{ij}\right).                       \tag{3}
$$
这是两组对数余量的加权和之差。证明已用 [DemandMoment](../LeanSmallProblems/Erdos677/DemandMoment.lean) 核验。取 $w_i=i-1$ 时左侧只用各斜线的总积即可计算。对于上面的 $d=t+c$，非中心平移要满足双侧容量就须删去至少一个随 $t$ 按幂增长的因子。中心平移则可在同一表上只删一重。见[附文第 5、6 节](erdos677-demand-model.md)。

**所有这样的线性读数。** 假设只准按位移校正，并且对每个 $1\le i,j\le k$ 都有
$$
                  S_j-R_i=T_{k+j-i}.
$$
比较主对角线与相邻斜线得 $R_{i+1}-R_i=S_{i+1}-S_i=T_{k+1}-T_k$。故两列权重都为同斜率的等差数列，所有校正只有常数项和位移的一次项，反向也成立。若只知 $d\bmod q$，$k\le q\le2k-2$，校正又必须满足 $T_1=T_{1+q}$，则斜率只能为零。见 [DemandAffine](../LeanSmallProblems/Erdos677/DemandAffine.lean)。限制在于要求整张方格上的每一对都满足同一等式。若允许知道实际命中的行，下一节给出不同的结论。

## 4　回到任意真实区间，位移读数能恢复什么

写 $y=x+d$，$f_q(s)=q-(s\bmod q)$ 是 $s$ 后首次命中的位置。素数幂 $q$ 在长度 $k$ 内命中当且仅当 $q\mid M_s$，见 [EscapeClock.arrival](../LeanSmallProblems/Erdos677/EscapeClock.lean)。

**逐层读法。** 对 $q\ge2k-1$，在 $1-k\le a\le k-1$ 中找 $q\mid d+a$ 的位移。至多一个，找不到时约定 $a=0$。若两段在该层都命中，则必有 $f_q(y)=f_q(x)+a$。晚段命中给 $k-1+f_q(y)$，早段命中给 $k-1+f_q(x)+a$，未命中给零。对 $q<2k-1$ 改用命中给 1。即使预测位置跑出区间，早段命中所得值仍至少为 1。

对素数 $p$，将 $q=p^e$ 的晚段读数减早段读数后求和，记 $s_p$，令 $z_p=v_p(M_y)-v_p(M_x)$。共同命中的层严格相消。剩下的层因嵌套都在同一侧，每层绝对贡献在 $[1,3k-2]$ 内。所以
$$
 \operatorname{sgn}s_p=\operatorname{sgn}z_p,\qquad
 |z_p|\le |s_p|\le(3k-2)|z_p|.
$$
把两边各自的非负读数作指数，按素数取积得 $A_*,B_*$。于是 $A_*\mid B_*\iff M_x\mid M_y$，反向也等价。见 [DemandShift](../LeanSmallProblems/Erdos677/DemandShift.lean)、[DemandRead.scale](../LeanSmallProblems/Erdos677/DemandRead.lean)、[DemandExact.faithful、exact_iff](../LeanSmallProblems/Erdos677/DemandExact.lean)。Lean 直接采用 $p,e\le y+k$ 的充分截断，不要求实际执行遍历。

**一次定位。** 因子与 $L$ 共用素数时也可只取
$$
 E_p=\lfloor\log_p k\rfloor,\qquad q_p=p^{E_p+1},\qquad
 i_p=f_{q_p}(x),\quad j_p=f_{q_p}(y).
$$
$q_p>k$，若 $i_p\le k$，早段所有更高的命中只能在第 $i_p$ 项。因此
$$
 \alpha_p=\begin{cases} v_p(x+i_p)-E_p&i_p\le k,\\0&i_p>k\end{cases}
          =v_p(M_x)-E_p .
$$
晚段同理得 $\beta_p$。这里两段最小公倍数都含 $L$，低层已经相同，无须额外假设。取早段的预测位置 $j_p^*$ 如下。

* 若 $q_p\ge2k-1$，按上述位移取 $j_p^*=i_p+a$。允许它在区间外。若没有位移，仍取约定的 $a=0$。
* 若 $k<q_p<2k-1$，对 $i_p\le k$ 取 $j_p^*=f_{q_p}(d-i_p)$。此时有早段的行号可解开两个位移的歧义。

$\alpha_p=0$ 时早段预测的值不参与下式。若 $\alpha_p,\beta_p>0$，必有 $j_p^*=j_p$。于是对**任意** $w:\mathbb Z\to\mathbb Z$，有恒等式
$$
 w(j_p)\beta_p-w(j_p^*)\alpha_p
    =w(\xi_p)(\beta_p-\alpha_p),\qquad
 \xi_p=\begin{cases}j_p^*&\alpha_p>0,\\ j_p&\alpha_p=0.\end{cases}       \tag{4}
$$
对处处非零的 $w$，全体左端为零恰好就是碰撞。见 [DemandLock.peak_at、factor、complete、centered](../LeanSmallProblems/Erdos677/DemandLock.lean)。一般版本允许每个 $p$ 另取任意满足 $p^{E_p+1}\ge k$ 的截断，此时还需核对两侧截到 $E_p$ 的指数相同。

式 (4) 给出了方法的能力边界。加入行号后可以用非线性权重，但在每个素数上，所有新读数仍是同一个整数差的倍数。只利用“换权后也等于零”不能得到独立矛盾。一个权重恰在 $\xi_p$ 为零时，它可以漏掉该素数，故下面选一个不在整数上取零的权重。

## 5　把精确读数与连续性分开

设 $h_i(s)=(s+i,L)$，$F_i=\log(1+d/(x+i))$。对整数权重 $w$ 定义
$$
 \begin{aligned}
 \Phi_w &=\sum_{i=1}^k w(i)F_i,\\
 T_w &=\sum_{i=1}^k w(i)\log\frac{h_i(y)}{h_i(x)}
       +\sum_{\alpha_p>0}\big[w(j_p^*)-w(i_p)\big]\alpha_p\log p .
 \end{aligned}
$$
计算 $T_w$ 用早段因子、间距和两段低层相位，无须分解晚段高层。将两侧各项的对数拆成低层和高层得到
$$
       \Phi_w-T_w
          =\sum_p w(\xi_p)(\beta_p-\alpha_p)\log p.                   \tag{5}
$$
由唯一分解，右侧为零当且仅当每个整数系数为零。因此任意处处非零的整数权重都有
$$
                       \Phi_w=T_w\iff M_x=M_y .
$$
从 (4) 到实对数等式 (5) 的汇总为纸笔推导。没有用对数的数值近似。不同 $w$ 的零点判据等价，但只看符号或粗略区间时其强弱可以不同。

取 $\mu=(k+1)/2,\ \gamma=\mu+1/4$，$w(i)=4(i-\gamma)$。此权重为奇整数。$F_i$ 正且严格递减，故 $\Phi_w<0$，包括 $k=1$，见 [DemandDrift.strict](../LeanSmallProblems/Erdos677/DemandDrift.lean)。更精确地，令 $V=k(k^2-1)/12$，则
$$
 \frac{4Vd}{(x+k)(y+k)}+kF_k\ \le\ -\Phi_w\
 \le\ \frac{4Vd}{(x+1)(y+1)}+kF_1 .                                 \tag{6}
$$
证明用
$$
 -\Phi_w=\sum_i F_i+\frac4k\sum_{i<j}(j-i)(F_i-F_j),\qquad
 F_i-F_j=\int_i^j\frac{d\,ds}{(x+s)(y+s)} .
$$
再用 $\sum_{i<j}(j-i)^2=kV$。这也证明固定 $k,d$ 时，$\Phi_w$ 随实数 $x\ge0$ 严格增加到零。**固定算术右端**时，连续方程至多一个根。$T_w$ 随 $x$ 的素因数改变，不能把它当成全高度上的常值。

## 6　两种直接检验及其边界

**同一窄比值模型，算术端的两种符号。** 附文取 $x=t,d=t+c$。所有早段高层素数都大于 $2k$，来自 $D_u$ 的位移必为 $u-c$。所以
$$
 T_w=4\sum_{u=1}^k (u-c)\log D_u+O_k(1)
    =4k(\mu-c)\log t+O_k(1).
$$
取 $c<\mu$ 时由符号即可排除，取 $c>\mu$ 时符号与连续端一致，仍因量级不同而排除。两者都允许删任意一重后的完整逐行分配。此处不能声称所有预测都落在段内。

**即使全部早段因子原位兑现，所有单调权重的符号也可同时正确。** 取任意 $k$ 使 $k+1$ 为合数。按每个 $p\le k$ 令 $x\equiv0\bmod p^{E_p+1}$。则 $h_i(x)=i$，$D_i=(x+i)/i$ 只含大于 $k$ 的素因子。还可用中国剩余定理给各 $D_i$ 指定任意多个互异的大素因子，$x$ 任意大。因 $(Q,L)=1$，再取任意大的
$$
                         d\equiv0\bmod Q,\qquad d\equiv1\bmod L.
$$
全部早段高层在晚段原位兑现，$j_p^*=i_p$，$M_x\mid M_y$。取 $d>M_x$ 保证严格不等。此时 $T_w=\sum_i w(i)g_i$，其中
$$
       g_i=\log((i+1)/i)\ (i<k),\qquad
       g_k=\log((k+1,L)/k).
$$
$g$ 严格递减且 $\sum_i g_i=\log((k+1,L))>0$。故对所有非递减且 $\sum_i w(i)<0$ 的权重，$T_w<0$ 与 $\Phi_w<0$ 同时成立。对非常数、总和为零的非递减权重也成立。证明将加权和减去均值项，余下为 $\frac1k\sum_{i<j}(w_i-w_j)(g_i-g_j)\le0$，有一对权重不同即严格。若 $k+1$ 不是素数幂，甚至 $g_i=\log((i+1)/i)$ 对每个位置成立。

后一族通过所有上述单调符号检验及早段整除，但 $M_y\ge 2M_x$。前一族满足窄比值，却未通过完整的早段覆盖。两者不能合并。这部分为纸笔构造。

## 7　对原题的闭合性复盘

* 在 $M_y<2M_x$ 的带内，完整早段覆盖 $M_x\mid M_y$ 立即给出相等。带外按大小排除。必须证明带内总有早段因子不能兑现。仅缩小起点带宽无法强迫这一点。逐一检验所有真因子也没有从可行到全量可行的普遍拼接定理。
* (3) 同时用到行列容量，确实能排除偏心分配。中心构造否定了这套容量界能自动发现一个小冲突的想法。用位移校正的所有线性读数已经分类。保留行号以后，(4) 又解释了为何换许多方向并不自动增加独立约束。
* 对任意 $k,x,d$ 的下一步可以直接研究 (5) 的两端不相等。特别值得检验的是在所有首次命中均能落入晚段时，同一位置的**完整指数**和 $d+j-i$ 的实际倍数能否让 $T_w$ 避开 (6) 或精确根。先要检查这一主张在窄比值、全部首次命中和真实相位同时成立时是否有独立依据。若只由 (4) 重写指数差，则退回原题。分开通过上述各项检查的例子已经给出，没有证明它们能联合通过。
* 固定一组数据的有限读取可以停止。无论 (1)、(5) 还是固定右端的唯一根，都没有证明对全体长度和高度的排除过程会停止。附文用到的素数定理只用于构造非碰撞模型，不提供原题的外部终止定理。

## 8　验证与复用范围

* 新增 13 个 `Demand*.lean` 模块，共 75 条引理或定理。[All.lean](../LeanSmallProblems/Erdos677/All.lean) 已导入。Lean LSP MCP 经 `lmcp -` 调用 `lean_diagnostic_messages`，13 个模块及汇总文件均返回完整空诊断。客户端在返回结果后的清理阶段报告 `Event loop is closed`。逐条检查 `#print axioms`，使用的公理均在 `propext`、`Classical.choice`、`Quot.sound` 以内。另行执行 `lake build LeanSmallProblems.Erdos677.All` 通过。原题文件第 64 行的 `sorry` 保留，没有用于新增证明。
* 纸笔部分包括附文的素数选择、两种分配构造及其渐近估计，本篇 (5)、(6) 和第 6 节的构造。依赖外部经典结果的地方是附文使用素数定理，实际使用的形式是固定比例区间的素数渐近计数。没有进行数值枚举或外部独立复核。
* 用 `leanref` 核对 [formal-conjectures 的原题](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean) 和本地 open-math-agents 参考库中的 `lcmInterval` 等命中，并在 Mathlib 源码核对 `Real.log_prod`、素因数分解与最小公倍数接口。复用本项目的 `EscapeClock.arrival`、`Signal.base_dvd`、`QuotaChoice.fixed`、`MirrorCost.across`、`MirrorTotal.directed` 等。此次本地检索未找到可直接替代本轮分配构造的形式化证明，没有据此作优先权判断。
* 同步更正[上一轮附文第 9 节](erdos677-quota-model.md)的未选素数同余，原式在 $2^{E_2}<k$ 时不能排除高一层的 2 次幂。改用零相位并扣除 $R_0\mid k+1$ 的损耗贡献后，结论保持。
