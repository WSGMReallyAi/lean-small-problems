# Erdős 677 的任意高度判据、方向重复与周期间隔

2026-12-26。接续[辅助系数](erdos677-auxiliary.md)、[方向筛](erdos677-cofactor-sieve.md)和[独占层](erdos677-exclusive.md)。这里的结论对给定的任意高度成立。它们没有证明所有高度的碰撞均不可能。

## 1. 一次约分留下的整数

设 $k>0$，$I_a=(a,a+k]\cap\mathbb N$，$P_a=\prod I_a$，$M_a=\operatorname{lcm} I_a$，$\ell_a=P_a/M_a$，$F=(k-1)!$，$L_h=\operatorname{lcm}(1,\ldots,h)$。记

$$
G=\gcd(M_m,M_n),\quad V=M_m/G,\quad U=M_n/G,\quad D_0=|V-U|,\quad W=G/L_k.
$$

$W$ 是原格子表的总乘积。本页把两段乘积的最大公因数另记为 $G_P$，以免与 $G$ 混淆。取

$$
 g=\gcd(\ell_m,\ell_n),\quad A=\ell_n/g,\quad B=\ell_m/g,\qquad
 C=P_n/G_P,\quad D=P_m/G_P,\quad R=|CB-DA|.
$$

[GapDet](../LeanSmallProblems/Erdos677/GapDet.lean) 把两对约分关系联立。令 $w=\gcd(AU,BV)$，$J=AB/w$。有

$$
 w\mid AB,\quad w\mid UV,\quad wC=AU,\quad wD=BV,\quad
 \boxed{R=J D_0},\qquad J=\gcd(R,AB).
$$

事实上 $P_m=gG\,BV$，$P_n=gG\,AU$。由 $\gcd(A,B)=\gcd(U,V)=1$ 可得两条整除，故 $w$ 与 $D_0$ 互素，最后的等式随之成立。即使 $R=0$，仍有 $J>0$。原行列式去掉与 $AB$ 的公因数后，精确等于 $D_0$。下文的不同观测都指向这个整数。

## 2. 任意高度的单素数检验

设 $n+k\le m$。任取素数 $p$，令 $X_0=\ell_nP_m$，$Y_0=\ell_mP_n$，把下式称为精度 $e$ 的检验。

$$
 X_0\equiv Y_0\pmod {p^{v_p(Y_0)+e}}.
$$

[ProbeMod](../LeanSmallProblems/Erdos677/ProbeMod.lean) 的 probe_iff_dist 先约去公共因子 $\ell_m\ell_n G$，得 $p^{v_p(U)+e}\mid D_0$。若 $e>0$，则检验恰好等价于 $p^e\mid D_0$。因为若 $p$ 同时整除 $U$ 和 $D_0$，就违反 $U,V$ 互素。零精度必须保留 $v_p(U)$。

任取正整数 $H,Q$，若

$$
 P_m\le H F G,\qquad H L_k\le k Q,
$$

则 $D_0<Q$。理由是 $k!M_a\le L_k P_a$，且 $P_n\le P_m$，故 $1\le V,U\le Q$。这给出 [HeightProbe](../LeanSmallProblems/Erdos677/HeightProbe.lean) 中两个无起点截断的判据，每行均与 $M_m=M_n$ 等价。

| 大小条件 | 同时要求的检验 | 可用的统一额外精度 |
|---|---|---|
| $P_m\le FG$ | $L_k\le k p^e$ 时通过精度 $e$ 的检验 | $2k$ |
| $(m+1)^k\le FG$ | $2^k L_k\le k p^e$ 时通过精度 $e$ 的检验 | $3k$ |

第二行用 $m+k\le2(m+1)$，两行再用 $L_k\le4^k$。必要性来自 $P_m\mid FM_m$。只需任取一个素数，甚至可固定为 $2$。精度指在 $v_p(Y_0)$ 以上追加的层数，原始模数的指数仍随起点变动。大小条件涉及整表，不能由该有限读数单独替代。

## 3. 格子、尺度、正反窗口与素数表同时使用

这部分取 $n+k<m$，以保证所用窗口商为正。边界 $n+k=m$ 已有独立定理 erdos_677_boundary。任取保留格集 $S$，任意有限的合法尺度和窗口集合 $I$，任意有限的素数与正精度对集合 $T$。按[原有定义](erdos677-auxiliary.md)，$M$ 是 $W_S$ 与 $I$ 内各线性检验有效模数的最小公倍数。令

$$
 Q_*=\operatorname{lcm}\left(\frac{M}{\gcd(M,J)},\ \operatorname{lcm}_{(p,e)\in T} p^e\right).
$$

[JointHeight](../LeanSmallProblems/Erdos677/JointHeight.lean) 的 passes_iff 给出

$$
 \boxed{\text{周期系数通过所选格子、所有指定尺度和窗口，且素数表全通过}
 \quad\Longleftrightarrow\quad Q_*\mid D_0.}
$$

原线性观测等价于 $M\mid R$，除去 $J$ 的影响后再合并素数表，同一层不会重复贡献精度。若 $H\ge1$ 且 $H L_k\le kQ_*$，则

$$
 M_m=M_n\quad\Longleftrightarrow\quad
 P_m\le H F G \ \text{且上述联合检验全部通过}.
$$

这里允许任一组观测为空，联合精度须满足所列门槛。without_gaps 还允许在精度门槛中把 $J$ 换成 $AB$，得到整除 $Q_*$ 的保守值，不必预先知道 $U,V$。大小条件可用第 5 节的方向公式直接读出。**全通过与碰撞等价只在已证明的精度和大小条件下成立**。这一步不能证明联合检验一定失败。

## 4. 真实乘积公因数与行列式的严格上界

[DeterminantHeight](../LeanSmallProblems/Erdos677/DeterminantHeight.lean) 令 $K=(g/\ell_0)w$。由于 $\ell_0L_k=k!$ 且 $\ell_0$ 整除每个 $\ell_a$，有

$$
 \boxed{G_P=k!\,W K,\qquad kK\mid L_k.}
$$

右式来自 $G_P\mid FG$，后者由 $P_m\mid FM_m$ 和 $P_n\mid FM_n$ 同时得到。此前的通用整除量为 $FW$。由正整数 $CB,DA$ 的差严格小于其中较大者，有

$$
 k!\,W K R < \max(AP_m,BP_n).
$$

不需要起点的线性下界，也不需要假设 $R>0$。若右端至多 $k!\,W K W_S$，即得 $R<W_S$。在 $P_m\le HFG$ 下，简便的充分条件为

$$
 H L_k\max(A,B)\le k K W_S.
$$

只要一条合法的联合检验失败，真实最简乘积比 $(C,D)$ 就为每个符合上述门槛的区域同时给出严格证书，且它本身通过全部共同尺度和正反窗口。注意两种角色有别，失败的是 $(A,B)$ 或素数检验。这里没有证明对每个输入都存在满足门槛的区域，也没有证明每一张大小合格的表都有失败项。

## 5. 扣除跨方向重复与方向自身的周期损耗

[RepeatBase](../LeanSmallProblems/Erdos677/RepeatBase.lean) 适用于任意有限正整数族 $(f_i)_{i\in S}$。记 $E_j$ 为所有 $j$ 元子集的最大公因数的最小公倍数。对 $j\ge1$，$p^e\mid E_j$ 当且仅当至少 $j$ 项均含该层。固定素数下，各层指数是原指数的降序排列，故

$$
 E_1=\operatorname{lcm}_i f_i,\qquad \prod_{j=1}^{|S|}E_j=\prod_{i\in S}f_i.
$$

$E_2$ 是使 $f_i/\gcd(f_i,Q)$ 两两互素的最小正整数 $Q$，所有可行 $Q$ 恰为它的倍数。即使不同素数幂由不同指标承载，也可按出现次数计入重复。

对既约正方向 $z=(u,v)$，取 $a_z=\max(h,\lfloor m/u\rfloor,\lfloor n/v\rfloor)$，$b_z=\min(\lfloor(m+k)/u\rfloor,\lfloor(n+k)/v\rfloor)$，只保留 $a_z<b_z$。记 $r_z=b_z-a_z$，$B_z=\operatorname{lcm}(a_z,b_z]$，$f_z=\binom{b_z}{r_z}$。若同一素数幂同时整除两个方向的 $B_z$，则在两段中各有倍数。大于 $k-1$ 的素数幂在每段至多出现一次，故会锁定同一对格子及同一既约方向。由此对不同方向有 $\gcd(B_z,B_{z'})\mid L_{k-1}$，甚至两者可使用不同的截断高度。又 $f_z\mid B_z$，故二项式族的 $E_2\mid L_{k-1}$。

当 $h\ge k$ 时，给定方向子族 $S$，置

$$
 c_z=\frac{L_h\,\ell(a_z,r_z)}{r_z!}
 =\frac{L_h}{L_{r_z}}\operatorname{coef}(a_z,0,r_z),\quad
 \mathcal D=\prod_{z\in S}\gcd(f_z,c_z),\quad
 \mathcal L=\operatorname{lcm}(L_h,(B_z)_{z\in S}).
$$

这里 $\ell(a,r)$ 是长度 $r$ 的乘积损耗。由 $B_z c_z=L_h f_z$，超出底层的部分是 $f_z/\gcd(f_z,c_z)$。不同方向的这部分两两互素，从而

$$
 \mathcal D\mathcal L=L_h\prod_{z\in S} f_z,\qquad
 \mathcal D=\left(\prod_{j=2}^{|S|}E_j\right)\mathcal Q,\qquad
 \mathcal Q=\frac{L_h E_1}{\mathcal L}\mid\gcd(L_h,E_1).
$$

$\mathcal Q$ 与重复项可能含同一素因子，不能把几个独立的下界直接相乘。取全部方向时 $\mathcal L=\operatorname{lcm}(L_h,G)$，故 $\mathcal D G=\gcd(L_h,G)\prod f_z$。特别是 $h=k$ 时

$$
 \boxed{\mathcal D G=L_k\prod_z f_z.}
$$

这就是 size_iff 中消去 $G$ 的公式。对 $m+k\le b k$ 和 $n+k\le m$，沿用方向总开销 $W_c$，得到 $\mathcal D(m+1)^k\le k^k V L_h(3b)^{W_c}$。这给出可验证的缺额下界，尚无每个潜在反例都足够大的 $\mathcal D$ 下界。

[DirectionLayers](../LeanSmallProblems/Erdos677/DirectionLayers.lean)、[BlockRatio](../LeanSmallProblems/Erdos677/BlockRatio.lean)、[DirectionDiscount](../LeanSmallProblems/Erdos677/DirectionDiscount.lean) 给出上述恒等式及整除证明。[DirectionWidth](../LeanSmallProblems/Erdos677/DirectionWidth.lean) 还给出方向宽度的必要界。若 $M_m\mid M_n$，$n+k\le m$，某方向有至少 $r+1$ 个格子，$r>0$，则

$$
 m+1\le(k-1)4^{2\lfloor(k-1)/r\rfloor}.
$$

因此越过 $r=1$ 的界后，全表在 $h=0$ 且不预删直线时有 $k^2$ 个不同方向。每个非空方向都只有一个点，依赖同一方向多点的估计无法独自覆盖任意高度。

## 6. 任意高的严格局部构造与窗口反证

[ProbeSeparation](../LeanSmallProblems/Erdos677/ProbeSeparation.lean) 的 separation 证明，对任意 $k\ge3$、任意高度下限、任意事先指定的有限素数精度表及正整数 $Q$，存在同一组任意高的起点 $n+k<m$，同时满足

* $A=1,\ B=k-1$，原格子表**全部通过**。
* 有限素数精度表全通过，每个 $Z\mid Q$ 的正尺度检验也通过。
* $M_n\mid M_m$，但 $M_n\ne M_m$，且 $(m+1)^k>FG$。
* 正向与反向的零阶窗口分别失败。

令 $n+2$ 是 $L_{k-1}$ 及 $(k-1)!Q\prod p^e$ 的充分大公倍数，$m+1=M_n$。Lean 中用最小公倍数合并模数即可。此时 $\ell_n=(k-2)!$，$\ell_m=(k-1)!$，且

$$
 M_m=M_n\binom{M_n+k-1}{k-1}.
$$

该二项式模 $Q$ 和每个指定的 $p^e$ 均余 $1$。[ChooseResidue](../LeanSmallProblems/Erdos677/ChooseResidue.lean) 给出更强的平移同余，若 $L_r d\mid a$，则 $\binom{a+b}{r}\equiv\binom br\bmod d$。据此二项式模 $W=M_n/L_k$ 也余 $1$，所以原表全部通过。另一方面正反零阶窗口分别要求
$$
 \frac{m-n}{n+1}\mid B-A,\qquad
 \frac{m+n+k+1}{n+k}\mid B-(-1)^k A.
$$
这里的两分母是对应线性式与 $M_n$ 的最大公因数。两商分别至少为 $n+k-1$ 和 $n+k$，在所取的 $n\ge k$ 时各自给出矛盾。

[ProbeFamily](../LeanSmallProblems/Erdos677/ProbeFamily.lean) 给出构造，[WindowFailure](../LeanSmallProblems/Erdos677/WindowFailure.lean) 证明窗口障碍。[ProbeLift](../LeanSmallProblems/Erdos677/ProbeLift.lean) 对任意原始配置还给出保持 $n$、$G$、周期损耗、格子与指定素数检验真值的等差平移。注意量词是先指定有限读数，再选起点。该构造没有通过所有正反窗口，亦不满足大小条件，不能作为原问题反例。

## 7. 同一周期类内两组假设碰撞的间隔

设 $k\ge2$，两组区间均有序且不相交，$n<n'$，$P_m/P_n=P_{m'}/P_{n'}$。记 $x=2m+k+1,y=2n+k+1$，$x',y'$ 类似，$t=(k-1)^2$。[RatioGap](../LeanSmallProblems/Erdos677/RatioGap.lean) 将第 $i$ 项和第 $k+1-i$ 项配对，得到中心平方减偏移平方。比较两组相同偏移的乘积，得到

$$
 D_c=x'y-xy'>0,\qquad
 D_c(x'y+xy')(y^2-t)\le y'^2(x^2-y^2)t.
$$

特别地 $2D_c(y^2-t)<xy't$。若两组均发生碰撞且周期系数比相同，则乘积比相同，且 $x\le4y$。于是每个 $q\mid D_c$ 都满足 $q(n+1)<y't$。两对中心各自的公因数之积可用作 $q$。

若 $q_0>0$ 且 $L_k\mid\operatorname{lcm}(k,q_0)$，则 $q_0$ 是损耗函数的周期。若两组碰撞满足 $m\equiv m', n\equiv n'\pmod{q_0}$，则 $2q_0\mid D_c$。[PeriodGap](../LeanSmallProblems/Erdos677/PeriodGap.lean) 取 $q_0=L_k$，由 Mathlib 的 $L_k\ge2^k$ 得到对 $k\ge7$ 的必要条件

$$
 \boxed{2^k(n+1)<(n'+k)(k-1)^2.}
$$

这是同一剩余类内两组不同碰撞的限制，没有排除某一类的首个碰撞。

## 8. 验证和余下的问题

统一入口 [All](../LeanSmallProblems/Erdos677/All.lean) 的目标构建通过。17 个新增文件的 167 项公开结论逐项检查公理，只依赖 propext、Classical.choice、Quot.sound。Lean MCP 的 lean_diagnostic_messages 对这 17 个文件及统一入口均返回空诊断，客户端在退出清理时报告事件循环已关闭。另行运行的 Lake 构建与 Lean 公理检查均成功。本轮没有数值枚举或新的外部文献假设。周期结论的文献背景见 [ExactPeriod](../LeanSmallProblems/Erdos677/ExactPeriod.lean) 与[既有核对记录](erdos677-literature.md)。

实际缺口是，在满足整表大小和全部必要条件的候选上，无条件推出 $D_0>0$。若先假设真实碰撞，就已强制 $D_0=R=0$。上界、同余合并、同类间距都不能单独承担这一步。
