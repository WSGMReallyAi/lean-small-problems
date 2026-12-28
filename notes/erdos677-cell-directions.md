# Erdős 677 的共同素数、方向和全部高度

令 $k\ge2,\ m\ge n+k,\ n\ge0$，$H=\log m$。对 $z=(i,j)\in[k]^2$ 置
$$
 x_i=m+i,\quad y_j=n+j,\quad g_z=\gcd(x_i,y_j),\quad
 U_z=g_z/\gcd(g_z,L_k),\qquad L_k=\operatorname{lcm}(1,\ldots,k).
$$
令 $M_m,M_n$ 为两段最小公倍数。记 $P_k(X)=\prod_{i=1}^k(X+i)$。

**结论分两层。** §1 的有限等价式和 §2 的高处估计都不需要 OpenAI 的结果。§§3–6 使用[上轮核对的雅可比估计 (J)](erdos677-jacobian-bridge.md#2-外部命题-j-的精确接口)，这次只需每个取值域都是 $\mathbb Q$ 的特例。对 $k\to\infty$ 的实际碰撞，条件性地可由**同一批**素数 $p>k$ 承担 $(1-o(1))kH$ 的对数总量。每个 $p$ 只出现一次，而且对它所落的格子，正反窗口和任意预先固定的有限族非零整数方向也都恰好只出现一次。这给单点必要条件，未排除所有碰撞。

## 1. 任意方向读取同一个周期系数对

在 $M_m=M_n$ 时有 $A P_k(m)=B P_k(n),\ 1\le A<B,\ AB\mid L_{k-1}$，取既约比。令
$$
 c_i=(-1)^{i-1}\binom{k-1}{i-1},\qquad
 (a_z,b_z)=(A c_j,B c_i)/\gcd(|A c_j|,|B c_i|).
$$
允许任意非零整数对 $(u,v)$，记
$$
 D_{z;u,v}=u x_i+v y_j,\qquad C_{z;u,v}=u b_z+v a_z .
$$
任意正因子 $t\mid U_z$ 都满足
$$
 \boxed{g_z t\mid D_{z;u,v}\ \Longleftrightarrow\ t\mid C_{z;u,v}.}       \tag{1}
$$
[Forms.primitive、forms_eq](../LeanSmallProblems/Erdos677/Forms.lean) 已证明 $a_z(x_i/g_z)\equiv b_z(y_j/g_z)\pmod{U_z}$ 及本原二向量任意线性型的最大公因数等式。只要把等式两侧同时限制到 $t$ 再乘回 $g_z$，即得 [CellDirection.all_directions](../LeanSmallProblems/Erdos677/CellDirection.lean)。这里 $D$ 或 $C$ 为零也不改变整除等价式。

对 $R\ge1$ 定义 $\mathcal A_R=\{(u,v)\in\mathbb Z^2:1\le\max(|u|,|v|)\le R\}$，
$$
 B_z(R)=\operatorname{lcm}_{(u,v)\in\mathcal A_R}
      \gcd(U_z,|C_{z;u,v}|),\qquad \Gamma_R=\sum_z\log B_z(R).
$$
$B_z(R)\mid U_z$。每个方向可按格、按素数幂改变，重叠的部分只付一次。由 (1)，也可把 $C$ 换成 $D/g_z$。这衡量付过共同因子后，所有方向还能从同一格吸收多少层。

## 2. 高处的无条件估计

对任意 $R\ge1$ 和实际碰撞，
$$
 \boxed{\frac{\Gamma_R}{kH}\ll
 \frac{R^2 k(k+\log(2R))}{H}+\frac{R^2}k+R\sqrt{\frac kH}.}           \tag{2}
$$
事实上 $A,B\le4^k,\ |c_i|\le2^k$。非零 $C$ 的对数绝对值至多 $O(k+\log(2R))$，直接合计给第一项。对固定方向，若 $uv=0$，则 $C$ 不会为零。否则固定 $i$ 后，$C=0$ 要求固定的 $|c_j|$，二项式系数先增后减，最多两个位置。故可能有某个 $C=0$ 的格集 $E$ 大小至多 $O(kR^2)$。对该并集只付一次。由[任意高度平方和估计](erdos677-energy.md)及 Cauchy 不等式，
$$
 \sum_E\log U_z\le |E|H/k+O(k\sqrt{|E|H}).
$$
除以 $kH$ 得余下两项。因而沿 $H/k^2\to\infty$，只要 $R=o(\min\{\sqrt k,\sqrt H/k\})$，即有 $\Gamma_R=o(kH)$，方向个数可增长。若方向族仅有 $q$ 个元素，且大小最多 $R$，对该子族的估计中 $R^2$ 和孤立的 $R$ 可分别替换为 $q$ 和 $\sqrt q$。这只限制在 $U_z$ 内计入的提升层数。若 $p^e\Vert U_z$，方向只多出现一次时只计 $\log p$，不可将其当成 $e\log p$。

## 3. 外部 (J) 的一个有理数推论

令 $s=1$ 或 $2$，有整数 $x_1,\dots,x_s$，$|x_l|\le M$，$M\ge k\ge2$。每个 $l$ 可选一组至多 $r$ 个互不相同的整数平移 $I_l\subset[-k,k]$，要求 $x_l+i\ne0$。置
$$
 T=\prod_l\prod_{i\in I_l}|x_l+i|,\qquad E(T)=\log(T/\operatorname{rad} T).
$$
**以下以 (J) 为前提。** 对每个固定 $r\ge1,\epsilon>0$，存在 $C=C(r,\epsilon)$。或者
$$
 E(T)\le(s+\epsilon)\log M+C\log(2k),                              \tag{3}
$$
或者 $s=2$ 且有非零整系数多项式 $F(x_1,x_2)=0$，总次数至多 $C$，系数绝对值至多 $(2k)^C$。对 $s=1$ 无例外。常数与这些平移如何选取无关。

**推导。** 若不存在 $C$，取 $C$ 依次趋于无穷的反例，固定 $s$ 及各集合大小。由 $E(T)\le sr\log(2M)$ 可知 $\log(2k)=o(\log M)$。在有理数的非主超积中，取所有平移生成的域 $K_0$ 及 $K=K_0(x_1,\dots,x_s)$。下文同一符号也表示相应的序列类。$s=2$ 时 $x_1,x_2$ 在 $K_0$ 上代数无关，否则固定关系清分母给次数有界、系数为 $(2k)^{O(1)}$ 的非零关系。这与反例排除的第二项矛盾。$s=1$ 时若代数相关，同理用整数根界得 $\log(1+|x_1|)=O(\log(2k))$，与 (3) 失败矛盾。

在平移中取超越基 $b_1,\ldots,b_h$，非零，使用
$$
 d\log b_1,\ldots,d\log b_h,\ dx_1,\ldots,dx_s
$$
为微分基。对每个坐标除了已选平移，另允许 $1,2,3$ 中使该坐标非零的常数。可先取子列使这三者的零值模式固定。这样每个素数处可选一个单位，因三个连续整数中必有一个模 $p$ 非零。取所有元组 $(b_1,\ldots,b_h,x_1+i_1,\ldots,x_s+i_s)$。其对数雅可比为
$$
 J_{\boldsymbol i}=\prod_l(x_l+i_l)^{-1}.
$$
平移的微分落在前 $h$ 个基向量张成的空间内。元组族有限，任一固定域元素均为固定有理式，在代表元上取值的高度为 $O_f(\log M)$。取代表元给出 (J) 所需的最终保持有限次四则运算的映射。尺度为 $\log M$，次数为一，判别式项为零。

在素数 $p$ 处对每个 $l$ 选择已选平移中最大的 $p$ 进阶，没有正阶时选单位，记最大值为 $e_{l,p}$，空集给零。无穷处选非零常数平移，代价至多 $s\log(M+3)$。有限处雅可比总和为 $\sum_{p,l} e_{l,p}\log p$，罚项至多 $\log\operatorname{rad}T+\sum_j\log|b_j|$，因为在同一个 $p$ 处只罚一步。同一坐标内不同平移的最大公因数至多 $2k$，故
$$
 \sum_{p,l} e_{l,p}\log p\ge\log T-O_r(\log(2k)).
$$
取 (J) 的精度为 $\epsilon/2$ 即与反例矛盾。这里固定元组个数后再取极限，没有给 (J) 输入随 $k$ 增长的族。

## 4. 一次同时控制任意选取的格和素数重复量

令 $I,J\subset[k]$，$S\subset I\times J$，
$$
 T=\prod_{i\in I}x_i\prod_{j\in J}y_j,\qquad
 P=\operatorname{lcm}_{z\in S}g_z\quad\text{或}\quad P=\prod_{z\in S} U_z .
$$
两种取法均使 $P$ 整除两侧各自的乘积。写 $T=P^2 t$，由 $\operatorname{rad}(T)\mid\operatorname{rad}(P)\operatorname{rad}(t)$ 得到
$$
 \operatorname{rad}(T)P^2\mid T\operatorname{rad}(P),\qquad
 2\log P-\log\operatorname{rad}(P)\le E(T).                          \tag{4}
$$
有限等式和不等式见 [CellBudget](../LeanSmallProblems/Erdos677/CellBudget.lean)。重复素数会多消耗一次 $\log(P/\operatorname{rad} P)$。

固定 $\delta,\eta>0$。以 (J) 为前提，若对 $S_\delta=\{z:\log g_z\ge\delta H\}$ 有
$$
 \sum_{z\in S_\delta}(2\log g_z-\log\operatorname{rad} g_z)>(2+\eta)H,
                                                                         \tag{5}
$$
则当 $H>C_{\delta,\eta}\log(2k)$ 时，有[大格定理 §3](erdos677-cell-projection.md) 的同一条小曲线及全表重数结论。事实上首次越过门槛的子集大小有界，取其行列集用 (3)，$s=2,\epsilon=\eta/2,\ M=m$。由不同格的公因数至多 $k$，(4) 中取最小公倍数只损失 $O_{\delta,\eta}(\log(2k))$。因此必有关系，取其过大点分量即可。这里 $n+k\ge m^\delta$，可照用该文的结式论证。条件 (5) 直接推出小关系时，仍须另外核对重数平方和，不能自动把次数降到二。

(5) 与该文无条件的平方和门槛使用不同的信息。若有 $r$ 个大小为 $m^{\alpha+o(1)}$ 的近乎无平方因子的大格，(5) 的主项门槛为 $r\alpha>2$，而平方和的门槛为 $r\alpha^2>1$。若素数重复很多，(5) 还会更早触发。这里比较的是充分条件，不假定这些格子确能在碰撞中出现。


## 5. 从固定长度到全段

以下令 $k\to\infty,\ H/\log(2k)\to\infty$。实际碰撞自动满足此条件，见[六频下界](erdos677-sums.md)。固定 $C_0\ge1$，取**任意**不含零的连续整数区间，长度至多 $C_0 k$，绝对值至多 $C_0 m$，令 $T$ 是其绝对值的乘积。以 (J) 为前提，一致有
$$
 E(T)=o(kH).                                                       \tag{6}
$$
先固定块长 $r$，按每块至多 $r$ 项分块，用 (3) 的 $s=1,\epsilon=1$，每块代价至多 $2\log(C_0m+1)+O_r(\log(2k))$。可用块首作起点，平移 $0,\ldots,r-1$。在区间长度为 $l\ge1$ 时，合并各块的根基，跨块重复出现的每个素数 $p$ 最多多计 $\lfloor(l-1)/p\rfloor$ 次，所以总代价至多 $\log((l-1)!)$。负数区间取绝对值倒序即可。先对 $E(T)/(kH)$ 取上极限，至多为 $2C_0/r$，再令 $r\to\infty$。这也适用于可能经过零的区间去掉零后分成的两段，分别计算各自的 $E$。

写 $W_k(T)=\prod_{p>k,\ p\parallel T}p$。逐素数有
$$
 \operatorname{rad}(T)^2\mid T L_k W_k(T),\qquad
 0\le\log T-\log W_k(T)\le2E(T)+\log L_k.                            \tag{7}
$$
$p\parallel T$ 表示指数恰为一。见 [CellBudget.single_dvd](../LeanSmallProblems/Erdos677/CellBudget.lean)。在右段取 $T=P_k(m)$，则 $\log T=kH+O(k)$，$\log L_k=O(k)$，故 $\log W_k(T)=(1+o(1))kH$。全段结论对任意区间成立，使用实际碰撞的地方是下面的共同落点。

## 6. 同一批素数在任意固定方向族同时保留一层

现在要求 $M_m=M_n$。对 $p>k,\ p\parallel P_k(m)$，两侧各有唯一承载项，且指数均为一。记对应格为 $z(p)$，则 $p\parallel U_{z(p)}$。固定有限族 $\mathcal A$，其中每个 $(u,v)$ 都非零。保留同时满足下式的上述素数，集合记为 $\mathcal P$：
$$
 p\parallel D_{z(p);u,v}\quad ((u,v)\in\mathcal A).
$$
这里要求 $D$ 非零。对每个方向，所有可能的 $D$ 落在长度 $O_{\mathcal A}(k)$、绝对值 $O_{\mathcal A}(m)$ 的整数窗口。每个 $p$ 已经整除相应 $D$。若 $D\ne0$ 且 $p^2\mid D$，该素数在窗口相应半段的 $E$ 中至少计一次 $\log p$。由 (6)，此类素数的对数总量为 $o(kH)$。若 $D=0$，该直线至多含 $k$ 格。有限族合计 $O_{\mathcal A}(k)$ 格，由[任意删格估计](erdos677-multiscale.md) §4 它们的 $\sum\log U_z=o(kH)$。所以
$$
 \boxed{\quad\sum_{p\in\mathcal P}\log p=(1+o(1))kH,\qquad
 p\nmid uB c_i+vA c_j\quad
 (p\in\mathcal P,\ z(p)=(i,j),\ (u,v)\in\mathcal A).\quad}            \tag{8}
$$
第二式用 (1)，因 $p>k$ 不整除 $A B c_i c_j$，故约去的本原化因子是单位。若 $\mathcal A$ 同时含 $(1,1),(1,-1)$，则在同一格上和与差都只含这一层。正反窗口的选择无需独立。

**关于任意族的量词。** 对每个固定 $R$，(8) 适用于整族 $\mathcal A_R$。由 $\prod U_z=M_m/L_k$ 和 (8)，有 $\Gamma_R=o(kH)$。因此也存在某个趋于无穷的整数函数 $R(k)$ 使 (8) 和该结论同时成立，对该范围内任意按格或按素数改变的方向一致。确实对 $R=j$ 取使误差比至多 $1/j$ 的递增阈值 $k_j$，令 $k_j\le k<k_{j+1}$ 时 $R(k)=j$。这是非有效的存在性，未给定增长速度。无法对任一固定格及素数同时避开全部非零整数方向，例如 $(y_j/g_z,-x_i/g_z)$ 给零。式 (2) 的高处范围给 $\Gamma_R$ 的显式阶数，但只用 (2) 无法把最高幂都换成素数。

**删格与分布。** 记 $V_z=\prod_{p\in\mathcal P,\ z(p)=z}p$。有 $V_z\mid U_z$，且
$$
 \sum_z|\log U_z-\log V_z|=o(kH).
$$
所以对绝对值至多一的任意实权重，这次替换引起的误差一致为 $o(kH)$。特别地，[分层估计](erdos677-multiscale.md) §4 的支撑下界仍成立，至少
$$
 \gg k\min\left(k,\sqrt{\frac{H}{\log(2+k/\sqrt H)}}\right)
$$
格含有这样的素数。若 $H/k^2\to\infty$，由[全表平方和](erdos677-energy.md)和 Cauchy 不等式，
$\sum_z|\log V_z-H/k|=o(kH)$，故至少 $(1-o(1))k^2$ 格可各自选到一个不同的此类素数。这里仅断言归一化的绝对误差和，不把原平方和的误差阶自动移植给 $V_z$。

## 7. 证明依赖和下一步

* [格与投影](erdos677-cell-projection.md) §7 表明，只靠允许的周期比与行列式，试图统一证明 $\log P\ll\log k+H/k$ 会失败。实际碰撞还受整表约束。该文 §6 将异常的单格或联合分母直接转为第三逐次极小值上界。若所有 $g_z=m^{o(1)}$，取分子全零即可通过渐近检验。
* 本页只复用 [openai/math 固定提交的接口和依赖核对](erdos677-jacobian-bridge.md)。额外外部输入仅为 (J) 在有理数域的情形。新导出的 (3)、(5)–(6)、(8) 属于条件性纸笔结论，未在本地编译该外库。没有将算术张量几何或合成算术上同调作为项目依赖。(1)、(4)、(7) 的整除环节都由本地 Lean 核验，不以 (J) 为公理。
* 对实际碰撞，(8) 排除了由重复幂或有限个方向的额外层承担正比例总量的假想配置。它也说明单纯搜集固定方向的切线提升难以消灭剩下的配置。下一个可检验的问题是，对满足 $A P_k(m)=B P_k(n)$ 的点，能否用**同一行**的单位余数及二阶项，对满足 (8) 的一次素数给出严格小于 $kH$ 的总上限。若必须假设有正比例素数已在固定方向提升，便不能用该假设覆盖剩余分支。目前没有这样的上限，没有给出任何 $k$ 之后原问题全部成立的阈值。
