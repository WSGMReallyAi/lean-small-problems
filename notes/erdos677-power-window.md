# Erdős 677　同一对窗口在任意精度下能提供什么

2026-12-30。接[归一化导数平方与不交条件](erdos677-transfer-boundary.md)。原题仍未解决。本轮测试的是一个具体闭合设想。若两段不交且最小公倍数相同，高层一致量 $S$ 能不能随着精度、方向数或格上接触阶的增长，强制得到一个非零整数小于它的正因子？

最有希望继续检验的是[临界层配对与双侧平方](erdos677-critical-pairs.md)。其中 §6 直接在同一个整数处同时使用两份平方，把原先最高 $k(k-1)$ 次的外部估计降到至多 $2k-2$ 次。若只关心这条方法能否排空反例，可先读[方向余量](erdos677-direction-closure.md)和下文 §4。

**判断。** 固定读数的升阶过程有明确停止规律。它只在读数严格为零的格上永久增长，归一到每阶后不能超过第一阶。直接产生的整数差从第二阶起已过大。改变方向时，若只求跨方向的公因数，允许系数任意大就可以精确取等。若改用每个方向自己的大小，长度增长时除至多一个方向外全部留有统一正余量。这些结论针对不同操作，不构成原题反例，也没有否定使用有符号抵消或同时限制系数的可能性。

## 1　用两个整数和读取任意一层

令 $k\ge1,\ x,y\ge0$ 为整数。下文写
$$
 P(t)=\prod_{i=1}^k(t+i),\quad M_x=\operatorname{lcm}_i(x+i),\quad
 L_k=\operatorname{lcm}(1,\ldots,k),\quad f_x=P(x)/M_x .
$$
先不要求同值、不交或有大小顺序。用
$$
 r_i=\frac{M_x}{x+i},\qquad c_i=(-1)^{i-1}\binom{k-1}{i-1},\quad
 \tau_x=\frac{(k-1)!}{f_x},\qquad
 w_i=\frac{\prod_{j\ne i}(x+j)}{P'(-i)} .
$$
$\tau_x$ 是[最高阶差分](../LeanSmallProblems/Erdos677/PascalPeak.lean)的整数。$w_i$ 是整点插值系数，其绝对值为
$\binom{x+i-1}{i-1}\binom{x+k} {k-i}$。令
$$
 C_i^x=\frac{r_i}{w_i}=\frac{\tau_x}{c_i}=\frac{P'(-i)}{f_x}
       =\frac{a_i^x}{b_i^x}.
$$
最后一式以 $\gcd(\tau_x,|c_i|)$ 约分，保留分母的符号。第二窗口同记。

取任意正整数 $m$，令
$$
 T_{x,m}=\sum_i r_i^m,\qquad V_{x,m}=\sum_i w_i r_i^{m-1},
 \qquad J_{x,m}=T_{x,m}/V_{x,m}.
$$
尽管 $w_i$ 有符号，$V_{x,m}$ 恒正。实数恒等式
$$
 \prod_i (1-r_i z)^{-1}=\sum_i\frac{w_i}{1-r_i z}
$$
在通分后只需代入 $z=1/r_i$，因为 $\prod_{j\ne i}r_i/(r_i-r_j)=w_i$。故 $V_{x,m}$ 是 $r$ 的 $m-1$ 次完全齐次对称多项式 $h_{m-1}$。特别 $V_{x,1}=1$，$J_{x,1}=R_x=\sum_i r_i$。在实处当 $m\to\infty$，最大项 $r_1$ 给出 $J_{x,m}\to\tau_x$。

**格上的定理。** 任取
$$
 q\mid \frac{x+i}{\gcd(x+i,L_{k-1})},\qquad L_0=1.
$$
则 $a_i^x,b_i^x,T_{x,m},V_{x,m}$ 都与 $q$ 互素，且
$$
 \boxed{b_i^x T_{x,m}\equiv a_i^x V_{x,m}\pmod {q^m}.}              \tag{1}
$$
实际上，若 $p^t\Vert q$，$p$ 在 $x+i$ 中的赋值至少为 $t+v_p L_{k-1}$。其余项的赋值均等于相应位置差的赋值，至多 $v_p L_{k-1}$。故 $r_i,w_i$ 在该素数处都是单位，对 $j\ne i$ 有 $q\mid r_j,w_j$。对 $w_j$ 的无损整除证明见 [ReadLocal](../LeanSmallProblems/Erdos677/ReadLocal.lean)。于是两个和模 $q^m$ 只剩本位项，利用 $b_i^x r_i=a_i^x w_i$ 即得。未约分的 $\tau_x,c_i$ 可能同时带有小素因子，不能直接把它们当成模 $q$ 单位。

插值整除还有直接证明。写 $w_j=\prod_{\ell\ne j}(x+\ell)/P'(-j)$。对任一 $p^a\le k-1$，下标集合中与 $i$ 同余的个数减一，和与 $j$ 同余的个数减一，至多相差一。若 $j\equiv i$，该层分子分母命中数相等。若不同余，分子命中数为与 $i$ 同余的全部个数，分母为与 $j$ 同余的个数减一，所以分子不少。超过 $k-1$ 的层上，仅本位项仍贡献至少 $t$ 层。这正是 (1) 对小素数也成立的原因。


## 2　任意删格与任意精度的联合公式

取
$$
 g_{ij}=\gcd(x+i,y+j),\qquad q_{ij}=g_{ij}/\gcd(g_{ij},L_k).
$$
同一素数在超过 $k$ 的幂层只可能命中每段的一个位置，所以这些 $q_{ij}$ 两两互素，均能在两侧使用 (1)。令 $\mathcal A\subseteq[k]^2$ 任意，$Q_{\mathcal A}=\prod_{\mathcal A}q_{ij}$。在全表有 $Q=\gcd(M_x,M_y)/L_k$。特别是同值时 $Q=M/L_k$。

对任意整数 $u,v$，简写本阶的 $T_x,V_x,T_y,V_y$，置
$$
 D_m=uT_x V_y-vT_y V_x,\quad
 c_{ij}(u,v)=|u a_i^x b_j^y-v a_j^y b_i^x|,\quad
 S_m=\gcd(Q_{\mathcal A}^m,D_m).
$$
局部将 $D_m$ 乘以单位 $b_i^x b_j^y$ 再消去 $V_xV_y$，得
$$
 \boxed{S_m=\prod_{(i,j)\in\mathcal A}\gcd(q_{ij}^m,c_{ij}(u,v)).}     \tag{2}
$$
同值时以 $P(y)/P(x)=B/A$ 既约表示，有
$$
 c_{ij}(u,v)=0\iff uB P'(-i)=vA P'(-j).
$$
当 $u\ne0$ 时恰是曲线 $A P(Y)-B P(X)=0$ 在格 $(-i,-j)$ 上的切线斜率为 $v/u$。因此对一个固定方向，长期新增量有明确几何意义。

**停止与增长。** 设 $S_0=1$。总有
$$
 S_m\mid S_1^m,\qquad
 \frac{S_{m+1}}{S_m}\mid \frac{S_m}{S_{m-1}} .
$$
当
$$
 m\ge\max\big(\{1\}\cup\{\lfloor\log_2 c_{ij}\rfloor:
                       (i,j)\in\mathcal A,\ c_{ij}>0\}\big)
$$
时有
$$
 \boxed{\frac{S_{m+1}}{S_m}
        =\prod_{\mathcal A,\ c_{ij}=0}q_{ij}.}                       \tag{3}
$$
逐个 $p\mid q_{ij}$ 看，(2) 贡献 $\min(mt,e)$，其中 $t=v_p q_{ij}>0,\ e=v_p c_{ij}$。增量递减，若 $e$ 有限则在 $mt\ge e$ 时停止。精确的公共起始阶是所有有限 $e$ 对应的 $\lceil e/t\rceil$ 的最大值，再与 $1$ 取大。没有非零读数时空最大值记零。若固定 $k,u,v$，还可由 $|a_i^x|,|b_i^x|\le L_k$ 等取 $c_{ij}\le(|u|+|v|)L_k^2$，阈值独立于两起点。这里 $\tau_x\mid L_k/k$，每个二项式因子整除 $L_k$ 可由逐层阶乘公式看出。

**多项式与无限族。** 取任意 $F\in\mathbb Z[X,Y]$，对两变量分别齐次化到次数 $d,e$，记为 $F^*(A,B,C,D)=B^dD^e F(A/B,C/D)$。在 (2) 中将 $D_m$ 换为 $F^*(T_x,V_x,T_y,V_y)$，将 $c_{ij}$ 换为 $|F^*(a_i^x,b_i^x,a_j^y,b_j^y)|$，整条公式及 (3) 仍成立。这只用 (1) 和分母可逆，亦适用于任意有限多个窗口的共同格包，要求各包两两互素且对每个窗口都满足 (1) 的模数条件。有理系数须预先固定清分母方式，不能随精度任意改变。

对任意非空、甚至无限的固定多项式族，取它们同一阶读数和 $Q_{\mathcal A}^m$ 的公共最大公因数。对应格上只要将 $c_{ij}$ 换成全族该格读数的最大公因数，全零时记零。每个格的整数理想有有限生成子族，合并有限张表中的这些子族，已经同时决定全部阶。这里不需要极限交换。若每一阶重新选多项式或方向，固定 $c_{ij}$ 的结论不适用。若随长度或方向族改变，也没有宣称上述有限子族有统一大小。

**与旧方法的关系。** [逐阶首项代价](../LeanSmallProblems/Erdos677/LeadPrice.lean)中同样出现截断最大公因数的望远镜积。[原方向传递](../LeanSmallProblems/Erdos677/TransferResidue.lean)在第一阶保留的是同一个最高位置上的单位比。这里新增加的是从真实的两个窗口、完全不选素数或位置，直接构造同时达到任意精度的两个整数和，并把每一阶读到的值固定为同一张约分切线表。多个同次方向积的带权和也能直接传递，见 [SlopeTransfer](../LeanSmallProblems/Erdos677/SlopeTransfer.lean)。这没有从 $MS_1\mid W$ 推出 $M^m S_m\mid W$。实际可推的是 $M^mS_m\mid W^m$，且已由第一阶蕴含。


## 3　实处反向检验，升阶会不会产生小的非零整数

设 $0\le x,\ y\ge x+k,\ M_x=M_y=M$，取 $u=v=1$。对每个 $k\ge4$ 及所有 $m\ge2$ 有
$$
 \boxed{\quad D_m=T_{x,m}V_{y,m}-T_{y,m}V_{x,m}>M^m\ge Q^m.\quad}     \tag{4}
$$
这是原始交叉乘积的结论。证明只需用同一个 $M$ 在两处计算 $r_i$ 并满足 $M\ge(y+1)^k/(k-1)!$。

让 $z$ 连续变化，保持 $M$ 固定。令 $r_i=M/(z+i)$，$t_j=\sum r_i^j$，$h_j$ 如 §1。对正数的幂和，Cauchy–Schwarz 给 $t_{j+1}/t_j$ 递增或持平。对完全齐次生成函数分别按 $z$ 与形式变量求导，得
$$
 -M h_d'(z)=\sum_{j=1}^d t_{j+1} h_{d-j},
 \qquad d h_d=\sum_{j=1}^d t_j h_{d-j}.
$$
所以
$$
 -M(\log J_{z,m})'
 =m\,t_{m+1}/t_m-\frac{\sum_{j=1}^{m-1}t_{j+1} h_{m-1-j}}{h_{m-1}}
 \ge t_{m+1}/t_m\ge M/(z+k).
$$
积分得到 $J_{x,m}/J_{y,m}\ge(y+k)/(x+k)$，从而
$$
 \frac{D_m}{M^m}
 \ge \frac{y-x}{x+k}
       \frac{k^2 M^{m-1}}{(y+k)^m(x+k)^{m-1}} .
$$
这里 $m\ge2$ 保证 $h_{m-1}$ 至少含有 $k$ 个纯幂。因 $x+k\le y,\ y+k\le2(y+1)$，右侧每升一阶乘以
$$
 \frac{M}{(y+k)(x+k)}
 \ge\frac{(y+1)^{k-2}}{2(k-1)!}>1.
$$
初始 $m=2$ 时右侧至少为
$$
 \frac{k^3 (y+1)^{k-4}}{4(k-1)!}>1.
$$
两个严格不等式都可用 $(k-1)!\le 2k^{k-3}$ 及 $k\ge4$ 验证。于是 (4) 在整个范围成立。

**单独约分也有费用。** 第二阶 $V_{x,2}=R_x$。若 $G_x=\gcd(T_{x,2},R_x)$，则
$$
 G_x\mid L_k\,|\operatorname{Res}(P',P'')|.
$$
因为 $f_x R_x=P'(x)$，$f_x(R_x^2-T_{x,2})=MP''(x)$，且 $G_x\mid R_x^2-T_{x,2}=2\sum_{i<j} r_i r_j$，有 $G_x\mid M P''(x)$ 及 $G_x\mid P'(x)$。又 $\gcd(G_x,M)\mid L_k$，因为 $R_x$ 与 $Q$ 互素。故 $G_x/\gcd(G_x,M)$ 整除 $P'(x),P''(x)$ 及其结式。$P'$ 在相邻根之间各有一简单根，所以结式非零。对 $G_y$ 同理。若固定 $k\ge4$，在足够高的同值点上 $D_2/(G_xG_y)>M^2$，因为 (4) 的证明给 $D_2/M^2\gg_k (y-x)(y+1)^{k-4}$，且有限个可能的 $\alpha=(B/A)^{1/k}>1$ 给 $y-x\asymp_k y$。此处先分别约分两个读数再作交叉相减。最后对整个差分数再约分会涉及两窗口分母的共同因子，[临界层配对定理 §3](erdos677-critical-pairs.md) 在 $H/(k^2\log(2k))\to\infty$ 时控制了这部分。这里没有排除另造低高度代表。


## 4　把几条看似不同的路线放在一起

| 操作 | 共同信息与新增信息 | 本轮判断 |
| --- | --- | --- |
| 提高精度，增加同次方向积 | 本位单位比，深层还识别严格相等 | (2)–(3) 给出完整停止规律。不能把各阶当成独立的整除因子 |
| 在曲线格点上反复使用切线 | 一阶为同一斜率，接触更高时要用调和数及二次倒数和 | [饱和线分类](erdos677-line-saturation.md)在 $k\ge16$ 分类计重达到 $k$ 的所有直线，接触至多三阶。奇数 $k$ 且 $A+B\mid k$ 时额外出现两条错一位的反射线 |
| 把线值乘积改为最小公倍数 | 各素数幂的重复命中 | [射影交点插值](erdos677-line-lcm.md)按平面、曲线、有限点降维，[格点与面积](erdos677-direction-gap.md)按共线或不共线分类。两法都利用同一直线簇，后者还有随 $k$ 一致的误差 |
| 同时让方向改变 | 还要控制系数、截距及线值大小 | [方向余量](erdos677-direction-closure.md)在长度增长时给出一个可能例外方向的上限。固定 $k\ge41$ 的充分高处另用 Roth 给出统一方向结论，阈值依赖 $k$ |
| 只保留四个投影 | 把共同最高幂的乘法约束改写成分布与二次矩 | [精确模型](erdos677-projection-model.md)表明临界四投影本身相容。加两个方向会打破该模型，不代表全部模型都被排除 |
| 对多方向结果再取公因数 | 各层可能同时取等，关键在允许的方向高度 | [方向联合构造](erdos677-direction-crt.md)给出任意窗口的缩放版，允许任意有限或可数个方向和分别指定的开区间。大素数额外指数可以自由指定，小素数由有限剩余类覆盖判定。额外余因子可两两互素 |
| 去掉临界值重叠或约去两读数分母的共同部分 | 需要比较整个临界值序列，单个格的精度不能决定 | [临界层配对](erdos677-critical-pairs.md)证明对任意 $\rho>1$，能相配的临界点对数一致为 $o(k)$。这使两个未共享平方根的对数都达到 $(1-o(1))kH$。较高处第二阶差整体约分后仍过大 |

最容易混淆的是两种“终止”。(3) 给出全部阶的公式，插值中的降维给出覆盖辅助式零点的有限步骤。两者都没有得到原题反例集合为空的结论。特别地，证明一个方向上始终有 $W\gg MS$，说明它通常不能靠右端太小得到矛盾。即使把唯一例外方向的余量也证为正，仍无从推出原题。

**下一步优先检验的量。** 把 $z=B P(x)=A P(y)$ 处两侧独有的临界值多项式保留在同一式子里。写 $U_x,U_y$ 为归一化后保留的两个导数因子。上轮只用晚段的平方上界有相邻同值反例。现在对不交真点已知 $\log(U_xU_y)\sim 2kH$，还要能独立限制二者共同出现的大小。先检验能否利用同一个 $z$、两个真实不交逆像和系数预算，给出与这个量级冲突的上界。若只用“两个临界值集合不交”再取结式，至多限制它们的公因数，不限制它们各自很大。固定次数外部估计的常数也不能直接用于这两个增长次数的整式。


## 5　来源和验证范围

**部分复用。** 四方向低阶矩与间距指数的外部对照见[多区间 §2](erdos677-translates.md)。单个格集的最大公因数拼合复用 [Distribution.gcd_product](../LeanSmallProblems/Erdos677/Distribution.lean)，整表总积复用 [Packets.total](../LeanSmallProblems/Erdos677/Packets.lean)，插值输入使用 [ReadScale](../LeanSmallProblems/Erdos677/ReadScale.lean)。新方向的比较没有改动这几条输入。

本轮用 Exa 按题号、等差数列最小公倍数、二维线值、临界值比例、二项式重复值检索。检索到 [Danesh 与 Bianchetti 的素数幂传递](https://doi.org/10.14445/22315373/IJMTT-V72I9P101)、[固定长度六的研究](https://doi.org/10.5281/zenodo.24836248)、[一维等差数列下界](https://doi.org/10.1016/j.crma.2006.11.002/)、[分离变量方程](https://doi.org/10.1007/s10998-017-0195-y)及[二项系数重复值](https://arxiv.org/abs/1411.4111)。未据题名或摘要认定其证明范围，也没有将这些材料作为本次定理的前提。尚未核实覆盖本页联合结论的文献，不作首创性判断。对附录中实际引用的 [Laurent 两对数估计](https://doi.org/10.4064/aa133-4-3)，核查了原文 Corollary 2 对实正数、乘性独立、对数高度和 $b'$ 的要求。该补充不参与任意精度定理、临界层配对定理或至多一个方向的证明。

**外部包的作用。** [增长方向 §4](erdos677-direction-closure.md)只需独立包中固定次数移动式定理的两个特例。另在[临界层配对 §6](erdos677-critical-pairs.md)把两侧的平方同时用于共同整数 $z$，给出至多 $2k-2$ 次的接法。后者的常数依赖次数，不能抹去。没有用合成算术上同调，也未在本项目引入新的外部公理。

**Lean。** 新增七个模块共 34 条公开引理及定理，均接入 [All](../LeanSmallProblems/Erdos677/All.lean)。代码取 $n=k-1$，幂阶为 $h+1$，窗口内部用右端倒数下标，在整表处换回正向下标。

* [PowerCofactor](../LeanSmallProblems/Erdos677/PowerCofactor.lean) 验证真实余因子和插值系数在本位为单位，在异位有整除，以及二者的比例。
* [PowerSelector](../LeanSmallProblems/Erdos677/PowerSelector.lean) 验证两列函数的和按总次数提升精度。
* [PowerWindow](../LeanSmallProblems/Erdos677/PowerWindow.lean) 验证约分、本位读数 (1)、单位及两窗的任意方向格等式。
* [SlopeTransfer](../LeanSmallProblems/Erdos677/SlopeTransfer.lean) 验证在同一单位变换下，任意有限多个等长方向积的带权和与模数的最大公因数不变。
* [PowerStop](../LeanSmallProblems/Erdos677/PowerStop.lean) 验证任一非零读数停止增加的充分阈值、第一阶幂上限和任意有限乘积下一步公式。
* [PowerGrid](../LeanSmallProblems/Erdos677/PowerGrid.lean) 验证在真实窗口的任意格集上，(2)、(3)、第一阶幂上限及同值时恢复原始 $S$。对一般多项式及无限族、相邻增量整除、最早停止点的推导为纸笔。
* [CriticalProfile](../LeanSmallProblems/Erdos677/CriticalProfile.lean) 验证临界层配对的极限函数、导数、至多一个正临界点及至多两个非负解。离散到连续的推导未形式化。

Lean MCP 的 lean_diagnostic_messages 对七个模块和统一入口均完整返回空诊断。返回结果后客户端清理子进程时报告事件循环已关闭。独立运行 lake build LeanSmallProblems.Erdos677.All 通过。逐条检查上述 34 个声明的公理，均只依赖 propext、Classical.choice、Quot.sound。原题文件第 64 行既有的 sorry 保留，不在新增声明的公理依赖中。没有枚举候选，未修改 AGENTS.md。本页的实处比较和其余链接中未明确列为 Lean 已验的数学均属纸笔。
