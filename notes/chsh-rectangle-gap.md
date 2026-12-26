# 删去一行至少损失多少最优 TV

**结论**　对至少三个伙伴输入、至少一个输入允许三个答案的每份有限菜单，只用二元旁观答案，可让保留最优距离所需的全部行在小扰动下仍然必要。下界对隐藏串数是逆多项式，无需有理性。

## 01　定量定理

采用[矩形构造](https://github.com/WSGMReallyAi/lean-small-problems/blob/26fe4c38f31840bad58025683c7518463d2be867/notes/chsh-all-menu.md)第 4–12 页的记号。Alice 固定，无旧测试，允许共享随机性。伙伴有 $n\ge3$ 个输入，各 $d_j\ge2$，至少一个 $d_j\ge3$。取答案最多的两个输入为 $Y,T$，答案数依次为 $d,b$，令 $Z=\prod d_j$，$r=n-2$。

有同一局域表 $Q$ 及同一无信号方向 $U$。取
$$0<\delta\le\rho=\frac1{24Z^3 n(n+1)},\qquad P_\delta=Q+\delta U.$$
这是有限维量子表，且对每个非空真子表 $J$ 同时有
$$\boxed{
 D(P_\delta)=\delta,\qquad
 D(P_\delta|_J)\le(1-\xi)\delta,\qquad
 \xi=\frac1{2^{28} n^2 r^2 Z^3}.}$$
其中 $D$ 是到 Bell 局域集的最小最坏情境 TV。量子实现见[直接构造第 7 页](https://github.com/WSGMReallyAi/lean-small-problems/blob/9606e320df249d0401fe45c33237bf36384396a3/notes/chsh-bell-ball.md)。本稿证明第二个不等式。可以把 $r$ 换成 $n$ 得到较短的下界。

**定量截断。** 因此要求至少保留任意固定比例 $\theta>1-\xi$ 时，最小统一行数仍为 $Z$。上界用单纯形上的 Helly 定理。这个结论适用于每行答案上限 $B\ge2$，其中 $\xi$ 依赖伙伴菜单。还未给出所有 $\theta$ 的最优值。

## 02　从 TV 亏损到计分亏损

令 $\Omega$ 为隐藏串集。取真子表的最优证书 $(w,G)$，将删行处补零。记 $C$ 为其局域上界，$0\le G_{xjab}\le w_{xj}$，$\sum w_{xj}=1$。用 $\varepsilon$ 表示相对损失，故
$$\delta(1-\varepsilon)=\langle G,P_\delta\rangle-C,\qquad
 \delta\varepsilon=(C-\langle G,Q\rangle)+\delta(1-\langle G,U\rangle).$$
两项非负。以下用相同的计分事件、活动列和平局集指矩形构造的原规格。令 $G^0$ 在活动列按原事件给 $w_{xj}$，其余格全为零。记
$$e_x=\sum_{\text{活动 }j}\sum_{a,b}|G_{xjab}-G^0_{xjab}|+
 \sum_{\text{不活动 }j}w_{xj}.$$

取 $a_*=\max_i a_i$，$\tau=1/(16a_*^2)$。活动格 $|U_{xjab}|$ 和不活动情境的 $1-\operatorname{TV}(U_{xj})$ 均至少 $\alpha=\tau/(2d)$。具体把矩形稿第 11 页中 $c_t$ 超过下限的余量均分。普通列非零集合内两格分别至少 $\tau$ 与 $\tau/a_*$，集合外剩余量超过 $1/(2a_*)$。零集合在字母 0 的两格绝对值均至少 $\tau$。两端最小分配至少 $\tau/(2d)$。校正行普通活动列至少 $1/(2a_i)-h_i\tau$，其余活动列至少 $1/(2d)$。不活动列至少余下 $\tau$。

因此 $1-\langle G,U\rangle\ge\alpha\sum e_x$。由于选了最大的两列，$a_*\le b$，$a_*^2d\le Z$，所以
$$\sum_x e_x\le32Z\varepsilon.$$

## 03　把同行各列恢复成一个倍数

对串 $\beta$ 和行 $x$，令 $f_{x\beta}$ 为按 $G$ 的逐行最高分减去该行在原指定答案上的平均分。令 $m_{x\beta}$ 为该平均分。$Q$ 均匀抽串，逐行均匀抽取原指定答案，故
$$0\le C-\sum_xm_{x\beta},\qquad
 \sum_{\beta,x}f_{x\beta}\le\sum_\beta(C-\sum_xm_{x\beta})\le Z\delta\varepsilon.$$
在任一原平局处，两个答案按 $G$ 的分差绝对值恰为 $2f_{x\beta}$。改为 $G^0$ 后分差至多
$$l_x=e_x+2\sum_\beta f_{x\beta},\qquad
 \sum_xl_x\le34Z\varepsilon.$$
不活动列的两答案分差至多列权，因而其权只算一次。

将矩形行的两端列权取平均作为 $\lambda_x$。两端恰中一个的平局给出两权相差至多 $l_x$。只偏离一个普通列且两端都命中的平局给出该普通列权与 $2\lambda_x$ 相差至多 $l_x$。校正行同样取两活动列权的均值。如此恢复规格，非负性和删行处的零都保留。

记 $N_\lambda$ 为恢复后的总情境权。令 $H_\lambda(\beta)$ 为恢复后按规格的逐行最高分之和的一半。原指定答案在恢复后都是赢家。逐行与 $m_{x\beta}$ 比较，误差至多 $e_x+n l_x$。因此取
$$\Delta=68nZ\varepsilon,$$
得到 $|1-N_\lambda|\le n\sum l_x\le\Delta$，且
$$|2H_\lambda(\beta)-C|\le\sum_x(e_x+n l_x)+Z\delta\varepsilon\le\Delta.$$
故 $H_\lambda$ 在任意两串上相差至多 $\Delta$。

## 04　普通坐标与两类重叠

以下所有量均取自恢复后的 $\lambda$。记覆盖量为 $P(u,z,y)$，与概率表 $P_\delta$ 分开。沿用矩形稿第 7 页的 $L_i,W_z,E_y,X_{it},V_s$，置
$$A_{it}(y)=2X_{it}(y)-L_i,\quad
 G_y=E_y-\sum_i\sum_{t\in H_i} A_{it}(y).$$
对比普通串和零串，再在零串上对比 $z=s$ 与 $0$，有
$$\left|P(u,z,y)-\sum_{i:u_i\ne0}A_{i,u_i}(y)\right|\le\Delta,\quad
 |V_s(y)-(W_s-W_0)/4|\le\Delta/2.$$
最后比较零串、$z=0$ 时的两个字母，每个 $V_s$ 的变化至多 $\Delta$，所以 $|G_y-G_o|\le2b\Delta$。

**重叠一。** 对 $i<r$，记第一项覆盖 $U_0=Y\setminus\{o\}$ 的行倍数为 $A_i$，另一行为 $A'_i$。在 $e_i(t),z=0$ 处直接读出 $A_{it}(y)$ 与相应行倍数相差至多 $\Delta$。在 $e_i(1),z=1$ 处，字母 $1,o$ 共用一行，故 $|A_i-A'_i|\le4\Delta$，所有 $|A_{it}(y)-A_i|\le5\Delta$。

**重叠二。** 记末项补集行在 $y$ 的总覆盖为 $B_y$。则 $|A_{rt}(y)-B_y|\le\Delta$。第三项的两行在 $1,2$ 处扣去 $A_i$ 后，各与 $B_1,B_2$ 相差至多 $3\Delta$。它们在 $o$ 处的和与 $A_i+B_o$ 相差至多 $7\Delta$。取 $A=B_1+B_2-B_o$，得到
$$|A_i-A|\le13\Delta,\qquad |A_{it}(y)-A|\le18\Delta\quad(i<r).$$
没有这些 $i$ 时仍以同一式定义 $A$，不假设 $A$ 为正。

## 05　用计数恢复末列

记 $p=h_r$，$H=\sum_{i<r}h_i$，$M'=\prod_{i<r}(1+h_i)$，$M=(1+p)M'$，$K=bpM'-2p+1$。将覆盖量替换为按非零坐标累加 $A,\ldots,A,B_y$ 的函数，逐格误差至多 $(18r+1)\Delta$。

对普通串和 $z$ 求和，再扣除重复次数。每个 $i<r$ 的第一对行重复项为
$$(h_i-1)\bigl(A_i\mathbf1_{y\ne o}+A'_i\mathbf1_{y=o}\bigr)
    +p h_i A_i\mathbf1_{y\ne o}.$$
末项重复为 $(p-1)B_y$，其余只在字母上合并。把 $A_i,A'_i$ 换为 $A$，误差至多 $(17H+13pH)\Delta$。$G_y$ 中还要扣除的单坐标项与 $HA+pB_y$ 相差至多 $(18H+p)\Delta$。

故 $G_y$ 与 $KB_y-pHA\mathbf1_{y\ne o}$ 的差在扣除同一个常数后，绝对值至多
$$[bM(18r+1)+35H+13pH+p]\Delta.$$
利用 $|G_y-G_o|\le2b\Delta$ 及 $H,pH,p,b\le bM$ 可知，$y\ne o$ 时
$$|K(B_y-B_o)-pHA|\le 2bM(18r+51)\Delta.$$

有 $K\ge2pH+1$。又 $K\ge bpM'/3$，因为 $bM'\ge3$ 时直接成立，$bM'=2$ 时由 $a_r\le b$ 得 $p=1$。所以 $bM/K\le6$。令 $\theta=pH/K$，$B_y^*=1-\theta$ 对 $y\ne o$，$B_o^*=1-2\theta$。由 $A=B_1+B_2-B_o$ 解回，误差最多放大三倍。于是
$$|B_y-A B_y^*|\le36(18r+51)\Delta\le\Lambda\Delta,\qquad \Lambda=2500r.$$

## 06　缺少矩形行，或者缺少普通校正行

令 $L=3\Lambda$，$A_+=\max(A,0)$。给原精确解加上星号，取其尺度为 1。本页与下一页证明，只要缺少一行，
$$\boxed{A_+\le8ZL\Delta.}$$
只需考虑 $A>0$。注意 $K(d-1)\le bpM'd\le Z$，且 $B_o^*\ge1/K$。

**矩形行。** 每个矩形行的倍数与 $A\lambda_x^*$ 相差至多 $L\Delta$。逐项看，第一对行及第二项合并行所需误差系数至多 17，第三项两行至多 $3+\Lambda$。补集行的逆公式为 $\sum B_y/(d-1)-B_l$，误差系数至多 $(d/(d-1)+1)\Lambda$。保留的单点行按目标覆盖量减去提前贡献的 $A_i$。误差系数至多 $18r+1+\Lambda+13$。这些数均不超过 $L$。

所有 $\lambda_x^*$ 至少 $1/[K(d-1)]$。补集行中最小的倍数为 $B_o^*/(d-1)$，其余矩形行至少 $1/K$。若有一个矩形行倍数为零，便有 $A\le ZL\Delta$。

**普通校正行。** 记 $\mathcal R(F)_l=\tfrac12(\sum_y F_y/(d-2)-F_l)$。它的最大范数算子界为 $(d/(d-2)+1)/2\le2$。行倍数为 $4\mathcal R(X_{it})_l$。因 $L_i\ge0$，去掉 $X_{it}$ 中的常数 $L_i/2$ 只会降低倍数。余下 $A_{it}/2$ 与常数 $A/2$ 或向量 $AB^*/2$ 相差至多 $(1+\Lambda)\Delta/2$。两种基准倍数都至少 $A/[K(d-2)]$，因为有 $d-1$ 个最大值，最小值至少 $A/(2K)$。若该行缺失，$A\le4Z(1+\Lambda)\Delta$。

## 07　缺少端点校正行

若 $4\mathcal R(V_s)_l=0$，由第 4 页的第二个误差界与 $\|\mathcal R\|_\infty\le2$，得到
$$W_s-W_0\le4(d-2)\Delta.$$

对每个 $z$ 令 $R_z=\sum_{u,y}P(u,z,y)$，$T_z=R_z-W_z$。$T_z$ 正是每行按覆盖点数减一再乘其倍数的和。第 4 页的加法近似不依赖 $z$，所以 $|R_s-R_0|\le 2Md\Delta$。这里不先替换成精确正方向，可少累积一层误差。

在 $s\ne0$，只有 $s=1$ 的第二项会节省，故
$$T_s\le(r-1)(A+15\Delta).$$
在 $z=0$，第一项的 $U_0$ 行和末项补集行每个至少节省 $d-2$ 倍的行倍数。其余行节省非负。补集倍数之和为 $\sum_yB_y/(d-1)$，至少 $A/2-2\Lambda\Delta$，因为 $1-\theta\ge1/2$。因此
$$T_0\ge(d-2)\bigl((r-1)(A-13\Delta)+A/2-2\Lambda\Delta\bigr).$$

代入 $W_s-W_0=R_s-R_0+T_0-T_s$。由 $d\ge3$，可略去非负项 $(d-3)(r-1)A$，得到
$$A\le [8+56(r-1)+4\Lambda+12M]\Delta\le8ZL\Delta.$$
这里也包含 $d=3$ 且 $r=1$ 的情形，严格控制来自补集行的总量。

## 08　把覆盖量换回归一化

取 $U_0'=9rZL\Delta$。第 4–6 页给出每个 $A_{it}(y)\le U_0'$，以及
$$P(u,z,y)\le rA_++(18r+1+\Lambda)\Delta\le U_0'.$$
矩形行倍数非负且每行至少覆盖一点，故总倍数至多 $ZU_0'$。要求 $u_i=0$ 的行总倍数 $L_i\le ZU_0'/a_i$，因为只能覆盖这些点。各 $W_z$ 的和也至多 $ZU_0'$。

- 固定 $i,t$ 的校正行倍数之和是 $4\sum_y X_{it}(y)/(d-2)\le6(U_0'+L_i)$。按 $h_i$ 加权求和，得至多 $12rZU_0'$，用到 $h_i/a_i\le1$。
- 固定 $s$ 的校正行倍数之和是 $4\sum_y V_s(y)/(d-2)\le3(W_s+2\Delta)$。合计至多 $9ZU_0'$。
- 每个矩形行列权和不超过 $2n$，每个校正行列权和为 2。因此 $N_\lambda\le32nZU_0'$。

最后由第 3 页
$$1\le\Delta+32nZU_0'\le289nrZ^2L\Delta.$$
带入 $L=7500r$ 与 $\Delta=68nZ\varepsilon$。因为 $289\cdot7500\cdot68<2^{28}$，所以 $\varepsilon\ge\xi$，定理成立。所有误差都是在同一份删行证书上估计的。

## 09　在一整个开集上仍然需要所有行

令 $\delta=\rho/2$。在无信号仿射空间内，取 $P'$ 满足
$$\max_{x,j}\operatorname{TV}(P'_{xj},P_{\delta,xj})\le \delta\xi/4.$$
它仍在量子内球中，因为 $\delta(1+\xi/4)\le\rho$。对任一固定子表，距离函数在这个范数下是 1-Lipschitz。分别应用于全表和真子表，可得
$$D(P')-D(P'|_J)\ge \delta\xi-2\cdot\delta\xi/4=\delta\xi/2.$$
因此同一张表可以对每个真子表同时保有正间隙。选取 $\delta=\rho$ 时，中心量子表本身的绝对删行损失至少
$$\frac1{24\cdot2^{28}\, n^3(n+1)r^2 Z^6}.$$

**限制。** 该常数仅给可达的下界，不声称最佳。逆多项式是相对隐藏串数 $Z$ 而言。随着输入数增长，$Z$ 本身可以指数增长。这里没有声称所有非局域表都有严格删行损失。复制一行就能使相应删行损失为零。

**核验范围。** [矩形消元与计数](https://github.com/WSGMReallyAi/lean-small-problems/blob/339dc91d13c38b53d2341ae205f09996066ad630/scripts/chsh/rectangle.txt)核验了第 4 页的消元与误差、给定重复条件的计数归约、逆算子及比例稳定性。[量子内球的线性校正](https://github.com/WSGMReallyAi/lean-small-problems/blob/9606e320df249d0401fe45c33237bf36384396a3/scripts/chsh/bell-balance.txt)核验了有限矩阵控制和质量预算。完整结论仍依赖纸笔证明，尤其是从计分规格读出具体的重叠、平局和符号。
