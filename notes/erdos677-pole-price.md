# Erdős 677　极点的整数代价与排除判据为何分开

2026-12-29。用户要求把额外消失阶、实际素数幂和中心精度联系起来，先检查能否闭合。沿用[整行与中心](erdos677-row-restore.md)、[沿曲线的消失阶](erdos677-row-curve.md)。交流稿区分了既约分母、允许极点和补齐缺失因子的乘数。以下由 Codex 复核并推导整数公式和统一高度结论。另见[无理极限](erdos677-pole-limit.md)与[有理极限](erdos677-pole-gap.md)。

记 $k\ge1$，$y\ge x+k$，$P(X)=\prod_{i=1}^k(X+i)$，$U=P(X),V=P(Y)$。$M_x$ 为早段最小公倍数，$f_x=P(x)/M_x$，晚段同理。记
$$
 L=L_k,\quad g_{ij}=\gcd(x+i,y+j),\quad
 q_{ij}=g_{ij}/\gcd(g_{ij},L),\quad D_\delta=\prod_{i,j}q_{ij}^{\delta_{ij}} .
$$
$q_z$ 两两互素，$\prod q_z=\gcd(M_x,M_y)/L$。因为每个素数超过 $L$ 的第一层在每段至多命中一项。Lean 中 $q_{ij}$ 记作 [Packets.packet](../LeanSmallProblems/Erdos677/Packets.lean)。

## 1　不先假定同值，中心检验能补齐什么

令 $A=M_x/\gcd(M_x,M_y)$，$Q=\prod q_z$。对任意乘数 $T$，
$$
                  M_x\mid TM_y\quad\Longleftrightarrow\quad A\mid T .
$$
若只用 $T=D_\delta$ 且允许任意非负整数表，则有精确解。$A$ 的素因子必须都在 $Q$ 中，否则全族无解。有支撑时令
$$
 \mu_z=\max_{p\mid q_z}\left\lceil \frac{v_p(A)}{v_p(q_z)}\right\rceil ,
 \qquad\max\varnothing=0 .
$$
所有可行表恰为 $\delta_z\ge\mu_z$。每个 $p$ 仅在一格中，故逐素数比较即证。$D_\mu$ 同时是最小乘数，且整除其余每个可行乘数。若允许预乘 $T_0>0$，把 $A$ 换成 $A/\gcd(A,T_0)$ 即可。若表还有上界，再查 $\mu$ 是否满足上界。额外的几何要求可能使 $\mu$ 本身不能成为辅助式的极点表。

在[中心判据](erdos677-row-restore.md)中取 $C_z=2z+k+1$，$a=C_y^k f_x,\ b_0=C_x^k f_y$。若 $a\le b_0$，则 $T b_0<(T+1)a$ 和 $(T+1)k(k-1)^2<C_x^2$ 都随 $T$ 减小而保持。因而只问某个格权乘数能否同时满足这两条和覆盖时，检查 $D_\mu$ 即可。用中心配对的纸笔估计可把高度条件换成 $(T+1)k(k^2-1)/24<(C_x/2)^2$，因为 $P(z)/(C_z/2)^k$ 单调且介于 $1-k(k^2-1)/(24(C_z/2)^2)$ 与一之间。

这一计算对任意实际候选都合法。若原本同值，则 $A=1,\ \mu=0$。因此仅靠最小补齐表不能证明同值不可能。尤其不能在一般候选上预先使用 $P(y)=(f_y/f_x)P(x)$，这条方程与同值等价。

## 2　在乘积曲线上，把极点阶换回实际整数

以下**假定同值**。写 $\rho=f_y/f_x=u/v$ 既约，取整系数方程 $F=vV-uU$ 和整系数分子 $G$，$J=G/U^h$。$r_z$ 为 $G$ 沿曲线的实际阶，$e_z=\min(h,r_z)$，$\pi_z=h-e_z$。令
$$
                 N_x=\prod_i\gcd(x+i,L)= L f_x .
$$
这是因为 $x+i=\gcd(x+i,L)\prod_j q_{ij}$，总高层积为 $M_x/L$。利用分子在各格的实际消失阶，可以省去逐阶清分母时引入的额外阶乘因子。
$$
 D_e\mid |G(x,y)|,\qquad
        N_x^h D_\pi |J(x,y)|=\frac{|G(x,y)|}{D_e}\in\mathbb N.       \tag{1}
$$

**局部证明。** 取 $p\mid q_z$，$l=v_p(L)$，$a=v_p(q_z)$，把 $X=-i+p^l Z,\ Y=-j+p^l W$ 代入 $F$。行侧展开是首个线性项乘
$$
            \prod_{i'\ne i}(1+p^l Z/(i'-i)),
$$
其中每个系数都是 $p$ 整的，列侧同理。把方程除以两项线性系数共有的最大 $p$ 幂，所得方程仍为 $p$ 整，且至少有一个线性系数为单位。在 $\mathbb Z_{(p)}$ 上可用这个系数逐阶消元。具体说，若剩余式最低次齐次项次数小于 $e_z$，它在切线方向上为零，因此被方程的线性部分整除。单位系数保证商也 $p$ 整。减去方程的相应倍数后最低次严格升高。原来的有理消失阶在非零缩放下不变，故能消至 $e_z$。代入真实坐标 $Z,W$，二者都被 $p^a$ 整除，得到 $p^{a e_z}\mid G(x,y)$。各素数相乘即得第一式。第二式由 $D_e D_\pi=(\prod q_z)^h$ 得到。

也可以整格一次换元，取 $D_z=\gcd(g_z,L)$，用 $X=-i+D_z Z,\ Y=-j+D_z W$。对所有 $p\mid q_z$，$v_p(D_z)=l$，故将变换后的整方程除以其内容后，两个线性系数在这些素数处至少有一个为单位。每一处的局部恒等式清掉与该素数互素的分母，所有可用乘数生成的整数理想与 $q_z$ 互素。取其生成元的 Bézout 组合即得一个与整格互素的乘数。$q_z=1$ 时有理消元后直接清分母。此步说明如何获得 [PolePrice.localProof](../LeanSmallProblems/Erdos677/PolePrice.lean) 的输入。局部换元与构造为纸笔，给定局部恒等式后到 (1) 的整数步骤由 Lean 核验。

**反向约分。** 固定 $J$ 后，设 $E$ 为代入后的既约正分母，则有 $E\mid N_x^h D_\pi$ 和 $D_\pi\mid C_J E$，$C_J$ 可预先计算。复核后一条如下。每个实际极点写 $n=h-\pi_z$，沿曲线 $G=(a_z/b_z)U^n+\cdots$，$a_z\ne0$。对 $b_zG-a_z U^n$ 用上述局部证明到 $n+1$ 阶。若 $m=v_p(q_z)>v_p(a_z)+n v_p(N_x)$，则
$$
 v_p(b_z G(x,y))=v_p(a_z)+n(m+v_p(N_x)),\quad
 v_p(E)\ge \pi_z m-v_p(a_z).
$$
否则 $m$ 已有固定上限，因为 $N_x\mid L^k$。每格取整数 $|a_z|(|a_z|L^{kn})^{\pi_z}$，再作全体极点的最小公倍数即可取作 $C_J$。故除 $L$ 与这些首项分子的素因子以外，实际分母逐素数恰为所计代价。改变 $J$ 时常数可能改变。

## 3　把固定权重推到随高度变化的任意表

固定 $k$，整数 $a,b\ge0$。对足够大的假定同值点，所有格同时满足
$$
       ka<b\ \Rightarrow\ y^a<q_z^b,\qquad
       b<ka\ \Rightarrow\ q_z^b<y^a .                            \tag{2}
$$
已有[矩阵幂估计](erdos677-matrix.md)有同类纸笔结论。本轮把两个方向接到 [ContactMass.weighted](../LeanSmallProblems/Erdos677/ContactMass.lean) 的 Lean 结果，并把高度放在所有权重选择之前。代码中第一坐标取晚段，$q$ 表相应转置。

取 $t=k(k-1)/2+1$。上界单用一格权 $bt$，次数 $at-1$。下界用同一行其他 $k-1$ 格各权 $bt$，次数 $(b-a)t-1$。两者的插值余量分别来自 $b<ka$、$(k-1)b<k(b-a)$。事实上当 $w<kj$ 且 $j\ge1$ 时
$$
 wt<kjt-k(k-1)/2\le\sum_{i=0}^{k-1}\max(0,jt-i).
$$
下界再用晚段项 $y+i\le L\prod_j q_{ji}$，消去其余格的乘积。提高 $y$ 超过固定系数即可，取有限格的最大门槛。

由 (2)，当 $ka<b$ 时，存在只依赖 $k,a,b$ 的 $H$，任取 $y>H$ 的假定同值点，再选任意非负整表 $\delta$ 和正整数 $s$，都有
$$
                 bs\le a\sum_z\delta_z\quad\Rightarrow\quad y^s<D_\delta .
$$
只需将 (2) 逐项升幂相乘。故即使权重和 $s$ 依赖实际起点，只要超出 $ks$ 的比例有统一正下界，就不能靠这份代价取得幂次优势。

对[无理极限](erdos677-pole-limit.md)，另记 $a_*=4k-3,\ w=2ka_*+1$。当 $d\ge2,\ k\tau<d\sum\pi_z$ 时，导数界推出 $(w+1)\tau\le2a_*d\sum\pi_z$。在 (2) 取 $a=2a_*, b=w$，再取格权 $d\pi$，得到 $y^{(w+1)\tau}<D_\pi^{dw}$。对固定的 $J$，上节约分界和非零的渐近首项进一步给出
$$
 E^d|\Phi(J)|\ \ge c_J\, y^{\tau/w}
$$
在足够高的假定同值点成立，$c_J>0$，因为 $x,y$ 同阶。**这说明所需的“小于一”不会从固定商的这一估计中自动出现。** 关于 $E$ 的结论依赖 $J$。没有预设同值点无穷多，也没有把这一高度当作原题的反例上界。

## 4　核验、复盘与下一步

* [PolePrice](../LeanSmallProblems/Erdos677/PolePrice.lean) 从局部整数证书推出精确配平与严格矛盾判据。[PoleScale](../LeanSmallProblems/Erdos677/PoleScale.lean)、[PoleUniform](../LeanSmallProblems/Erdos677/PoleUniform.lean) 核验 (2) 与共同高度。[PoleLimit](../LeanSmallProblems/Erdos677/PoleLimit.lean) 在给定导数数值界后核验取等上限和严格幂差。
* [PoleOrbit](../LeanSmallProblems/Erdos677/PoleOrbit.lean)、[PoleAtoms](../LeanSmallProblems/Erdos677/PoleAtoms.lean)、[PoleTrace](../LeanSmallProblems/Erdos677/PoleTrace.lean) 分别核验线性算子张成的严格增长、可比相减族的有限生成、无穷远分离式的整数选参。曲线到这些引理的连接、导数与范数、取等分类及大次数排除都是纸笔。没有假定外部有效 Mordell 或 abc 界。
* Codex 新增 7 个模块、31 条定理和引理。Lean MCP 的 `lean_diagnostic_messages` 对这些文件与 `All.lean` 均完整返回空诊断。两批在返回后均有客户端清理提示 `RuntimeError: Event loop is closed`。独立 `lake build LeanSmallProblems.Erdos677.All` 成功，公理审计仅有标准三项以内。原题文件第 64 行的 `sorry` 仍在。没有执行候选枚举。
* 回查临界矩的交流结果。对 $\sum_i1/n_i=1,L=\operatorname{lcm} n_i$，在第 $j<L$ 层固定前层后需拟合的单变量导数个数为 $\sum_i\lceil j/n_i\rceil$，超过 $j+1$ 的数目就是任意导数数据空间中的余维。倒数第 $t$ 层余维为 $t-1-\sum_i\lfloor t/n_i\rfloor$。从 $t=1$ 后第一次正值落在 $2,3,5$ 之一，因为同时出现 $2,3$ 时不能再出现 $5$。这与[四行读数](erdos677-row-moments.md)一致。它对给定辅助表有用，不能强迫真实候选出现该表。
* 结论改变了路线选择，尚未排除全部反例或证明新长度整体成立。固定商的无理极限路线在严格分支有统一幂差，在取等分支可有限分类。有理极限仍允许随高度改变的近取等式。下一步应检验剥去饱和因子后能否统一控制剩余商的局部首项及系数代价。另一条路线需要独立信息，证明早段有一个素数在晚段缺失。若仅从已有的共用因子选取乘数，第 1 节的最小表已穷尽这种选择。
