# Erdős 677 的分母分段、全高度反解与联合排除

[无条件分段与窗口证明](https://github.com/WSGMReallyAi/lean-small-problems/commit/f19ae7e6b22c6894e3bacee27c09626edf11bbc6) · [位置界下的短表](../LeanSmallProblems/Erdos677/RayLocation.lean) · [上轮分母反解](erdos677-ray.md) · [矩估计](erdos677-moment-window.md) · [平移及删项](erdos677-shift-compression.md)

## 1. 适用范围

设 $k\ge3,\ n\ge0,\ m\ge n+k$ 均为整数，
$P_a=\prod_{i=1}^k(a+i),\ M_a=\operatorname{lcm}_{1\le i\le k}(a+i),\ \ell_a=P_a/M_a$。
取最简正整数比 $A:B=\ell_n:\ell_m$。这对系数由起点的周期类决定，反过来同一对系数可以对应多组周期类。称 $M_m=M_n$ 为碰撞，等价于 $AP_m=BP_n$。记

$$
\begin{aligned}
 K&=k-1,\quad C=k^2-1,\quad \xi=(B/A)^{1/k},\\
 x&=2m+k+1=pg,\quad y=2n+k+1=qg,\quad g=\gcd(x,y),\\
 X_2&=3x^2-C=p_2D_2,\quad Y_2=3y^2-C=q_2D_2,\quad D_2=\gcd(X_2,Y_2).
\end{aligned}
$$

$q$、$q_2$ 是约分后的分母。起点同余的模数另记 $Q$。固定 $k,A,B$ 和任意正整数 $T$，考察 $T\le q<2T$ 的所有碰撞，不限定 $g$、起点的剩余类或起点高度。结论如下。

| 额外条件 | 这一段所需表项数的上界 | 状态 |
| --- | --- | --- |
| 无 | $6K^2$ | Lean |
| $g\ge H\ge1$ | $\lceil6K^2/H^2\rceil$ | Lean |
| $3K\le y,\ x\le3y$ | $C$ | Lean，位置条件显式保留 |
| 上行加 $g\ge k$ | 只需编号 $0$，且比例是 $\xi$ 的渐近分数 | Lean |
| 使用第 5 节更精确的外部估计 | $\lceil7C/8\rceil$ | 纸笔 |

每个表项给出至多一个起点对。表中可能有无效项和重复项。第一行替换了[旧上界](erdos677-ray.md) $12K^2+1$，并且给出了直接解码公式。表长与 $T$ 无关，表的内容依赖 $T$。**尚未排除所有段中的第一组候选**。本轮未运行数值枚举。

## 2. 给定一对相邻分数就能编号

先处理一般目标 $r\ge0$。取满足

$$
a/b\le r<c/d,\quad bc-ad=1,\quad 1\le b,d<2T\le b+d
$$

的非负分数。[RayNeighbors.exists_neighbors](../LeanSmallProblems/Erdos677/RayNeighbors.lean) 从相邻整数开始，在分母和小于 $2T$ 时插入中项，始终保留含 $r$ 的左闭右开区间。这也覆盖有理目标。对于 $r=\xi$ 只需整数幂比较，如 $Aa^k\le Bb^k$。Lean 证明了邻分数存在，供求解函数使用的四个整数由调用者提供。若需要高效生成，可以将连续移动同一侧的步骤合并，用二分取保持大小关系和分母限制的最大步数。两个方向轮换，每两轮分母和至少翻倍，故定位初始整数部分后只需 $O(\log^2(2T))$ 次幂比较。这个复杂度估计未形式化。

取既约 $p/q<r$，$T\le q<2T$，正整数 $g$，假设
$0<2(rqg-pg)qg\le W$，其中 $W$ 为正整数。设

$$
u=cq-dp,\qquad v=aq-bp,\qquad e=\lceil T/b\rceil .
$$

有 $u>0$。若 $v<0$，则 $q=bu-dv\ge b+d$，矛盾。故 $v\ge0$，而且

$$
p=au-cv,\qquad q=bu-dv,\qquad 2vqg^2\le bW,\qquad T\le eb<2T.
$$

若 $v=0$，既约性给出 $(p,q)=(a,b)$，编号 $z_1=0$。否则令

$$
s_v=1+\left\lfloor\frac{T-1+dv}{b}\right\rfloor,\quad
i=u-s_v,\quad z_1=1+(v-1)e+i .
$$

由 $T\le bu-dv<2T$ 知 $0\le i<e$。于是 $z_1\le ve$，推出

$$
\boxed{z_1 g^2<W}.
$$

反解时对 $z_1-1$ 除以 $e$，商为 $v-1$，余数为 $i$。由 $u=s_v+i$ 即得 $p,q$。这里的编号 $z_1$ 与[早先的有符号整数根](erdos677-root-compatibility.md) $z$ 含义不同。详见 [RayIndex](../LeanSmallProblems/Erdos677/RayIndex.lean) 的 `Neighbors.index_twice` 和 `entry`。

将[已有误差上界](../LeanSmallProblems/Erdos677/RayConvergent.lean)分别代入，得到

$$
z_1g^2<6K^2,\qquad z_2D_2^2<120K^4.
$$

第二表使用 $r=\xi^2$ 及 $q_2$ 所在的区间，两张表的区间起点不必相同。按中心奇偶性有 $4\mid D_2$，故第二段内至多有 $\lceil120K^4/16\rceil$ 个修正比例。该整除推论见[矩估计第 7 节](erdos677-moment-window.md)。两表来自同一对整数，不能把它们当成独立事件。

## 3. 从方向到起点，包含任意低的高度

写 $\epsilon=k\bmod2$，$\tau_i=k+1-2i$（$1\le i\le\lfloor k/2\rfloor$），令 $L_*=\operatorname{lcm}_i\tau_i$，$w=g/\gcd(g,L_*)$。真实碰撞满足

$$
 w^2\mid Bq^\epsilon-Ap^\epsilon,\qquad
 0<Bq^\epsilon-Ap^\epsilon\le(B-A)q^\epsilon,\qquad
 g^2\le L_*^2(B-A)q^\epsilon .
$$

证明把正负偏移配对。朴素地模 $g^2$ 比较会带入所有偏移的乘积。对第 $i$ 对先乘 $(L_*/\tau_i)^2$，再抽出 $D^2=\gcd(g,L_*)^2$，得到 $(pwL_*/\tau_i)^2-(L_*/D)^2$ 及 $q$ 的对应式。在模 $w^2$ 下两边都等于同一个单位，故可以消去。奇数长度还要抽出正中项的公共因子 $g$。正性由 $1<p/q<\xi<B/A$ 得到。见 [RayParity](../LeanSmallProblems/Erdos677/RayParity.lean)、[RayReduced](../LeanSmallProblems/Erdos677/RayReduced.lean) 与 [RayExclusion](../LeanSmallProblems/Erdos677/RayExclusion.lean)。

给定 $k,A,B,p,q$，构造

$$
 F_s(t)=\prod_{i=1}^k\big((st)^2-(2i-k-1)^2\big).
$$

对 $p>q,\ qt>K$，比值 $F_p(t)/F_q(t)$ 严格递减。逐项交叉相乘可见非零偏移给严格不等式，零偏移给等式。真解满足 $F_p(g)=4^kP_m^2,\ F_q(g)=4^kP_n^2$。在 $[0,L_*^2(B-A)q^\epsilon]$ 上二分第一个同时满足 $qt>K$ 与 $A^2F_p(t)\le B^2F_q(t)$ 的整数。若存在真解，这一步必返回 $g$。再由中心反解起点。对一般输入即使不越界或奇偶不对，最后的过滤也保证结果可靠。见 [RayInvert](../LeanSmallProblems/Erdos677/RayInvert.lean)。

[RayBlock.solutions_iff](../LeanSmallProblems/Erdos677/RayBlock.lean) 在解码、反解后检查分离、真实系数、分母范围和加权乘积等式。通过者恰是这一段全部碰撞。`empty_iff_failure` 又把表为空等价为每个具有正确标签且满足必要幂界的解码点，在任选一对固定相邻列的指定格集上至少失败一次。不能用这个等价关系直接断言表为空。

## 4. 整段排除和跨表约束

### 相邻有理数两侧的排除

本节取**严格**夹逼 $a/b<r<c/d$ 且 $bc-ad=1$，不要求第 2 节的分母范围。令 $M>0$ 且 $0<(rM-N)M\le W_0$。两种代入分别为

$$
(r,N,M,W_0)=(\xi,x,y,3K^2),\qquad
(\xi^2,X_2,Y_2,60K^4).
$$

由 $1\le cM-dN$ 及 $c-dr<1/b$ 得 $bM<M^2+W_0bd$。若某闭区间两端都满足反向弱不等式，二次函数的凸性排除全段。如果 $M\ge W_0 b$，则 $aM\le bN$，否则 $1\le aM-bN<bW_0/M$。此时 $u=cM-dN>0,\ v=bN-aM\ge0$ 给出 $M=bu+dv$。所以

$$
W_0 b\le M<b+d \quad\Longrightarrow\quad (N,M)=(au,bu).
$$

这里 $v$ 的符号约定与第 2 节相反，且 $N,M$ 无须约分。详见 [RayBracket](../LeanSmallProblems/Erdos677/RayBracket.lean)。

### 两组比例共用尺度

若上式分别锁定 $x/y=a/b$ 和 $X_2/Y_2=i/j$，消去 $x,y$ 得到

$$
R=ib^2-ja^2>0,\qquad 3Rg^2=C(i-j),\qquad RD_2=C(a^2-b^2).
$$

因此两次整除都必须成立，且 $C(i-j)/(3R)$ 必须是整数平方。见 [RayJoint.joint_identity](../LeanSmallProblems/Erdos677/RayJoint.lean)。`reject_joint` 只使用了自然数下取整后仍不成平方这一充分条件。即使没有锁定第二比例，任意上界 $\xi^2<\ell/t$ 仍给出

$$
C(\ell-t)<3(b^2\ell-a^2t)g^2 .
$$

右侧可代入第 3 节的尺度上界，详见 [RayExclusion](../LeanSmallProblems/Erdos677/RayExclusion.lean)。共同尺度等式本身对任意两张表给出的实际约分比例均为代数恒等式，使用时取 $a/b=p/q,\ i/j=p_2/q_2$。Lean 的 `joint_identity` 另带两个锁定区间的假设。

### 不指定高度的另一端限制

[RayLower](../LeanSmallProblems/Erdos677/RayLower.lean) 由修正比例的严格界及伯努利不等式 $2\xi(B-A)\le kB(\xi^2-1)$ 得

$$
 C(B-A)<3kB(\xi y-x)y .
$$

结合第 3 节上界得到

$$
 q^{2+\epsilon}(\xi-p/q)>\frac{C}{3kB L_*^2},\qquad
 Cb<3kB L_*^2 q^{1+\epsilon}(aq-bp)\quad(a/b>\xi).
$$

此处 $a/b$ 改作上端点。若 $aq-bp=1$，右侧只随 $q$ 一次或二次增长。违反此条件能排除该比例下的所有尺度，包括第一组碰撞。分母较小的上端点仍可能通过，不能由此断言所有渐近分数均被排除。

## 5. 文献接入及更短的表

本节核对 Danesh 与 Bianchetti 的 [Prime-Power Transport and a Three-Site Reduction](https://doi.org/10.14445/22315373/IJMTT-V72I9P101)（[全文](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf)）。该文 $X=y/2,\ Y=x/2,\ h=K/2,\ \alpha=\xi$。记 $s=x/y$。式 (281)–(288) 已给单向逼近，特别是

$$
 0<y^2(\xi-s)<\frac{C}{2}\frac{y^2}{y^2-K^2}
 \min\{1,4(m-n)/y\}.
$$

这里沿用原文用 $\alpha<3$ 放宽的常数。本文不把单向逼近和转化成渐近分数列为新发现。直接用此式，在 $y\ge3K$ 时仅得二倍误差小于 $9C/8$。改用同文命题 22 及其证明的 (223)、(225) 和 (281)，可取 $n\ge k,\ s<\xi<3$。因此真实碰撞符合下列两个整数条件。

$$
 3K\le y,\qquad x\le3y.
$$

**从这两个条件起的证明已形式化。** 由 `chord_real` 及 $\xi>s$ 得

$$
 0<y^2(\xi-s)
 \le\frac{s^2-1}{\xi+s}\frac{C}{3}\frac{y^2}{y^2-K^2}
 <\frac43\frac C3\frac98=\frac C2.
$$

其中 $(s^2-1)/(2s)\le4/3$ 等价于 $(3-s)(3s+1)\ge0$。故第 2 节可令 $W=C$，得到 $z_1g^2<C$。特别地 $g\ge k$ 强制 $z_1=0$，并满足勒让德渐近分数判据。见 [RayLocation](../LeanSmallProblems/Erdos677/RayLocation.lean)。`located_complete` 证明真解来自前 $C$ 个表项，`solutions` 仍使用无条件的表长。

**四阶矩的纸笔加强。** 保留文中 (5) 引用的 Rosser–Schoenfeld 估计 $\log L_k<1.03883k$，其中 $L_k=\operatorname{lcm}(1,\ldots,k)$。因 $B/A\le L_k$ 且 $1.03883<\tfrac32\log 2$，有 $\xi<\sqrt8$。原文命题 18 的 (186) 给 $m>5k$，于是 $x>11k,\ y>11k/\sqrt8$。该命题使用 Nagura 定理及作者的小范围核对。此处引用其结论，未重新枚举。

令 $u_i=2i-k-1$，均值取 $i=1,\ldots,k$。配对乘积的算术几何均值不等式给

$$
\xi^2-s^2\le(s^2-1)\operatorname{avg}\frac{u_i^2}{y^2-u_i^2}.
$$

由 $\operatorname{avg}u_i^2=C/3,\ \operatorname{avg}u_i^4=C(3k^2-7)/15$ 以及 $|u_i|\le K$，

$$
\operatorname{avg}\frac{u_i^2}{y^2-u_i^2}
\le\frac{C}{3y^2}\left(1+\frac{3k^2-7}{5(y^2-K^2)}\right)
<\frac{C}{3y^2}\frac{589}{565}.
$$

再用 $1<s<\xi<\sqrt8$ 得

$$
\frac{2y^2(\xi-s)}C<\frac{7\cdot589}{3\sqrt8\cdot565}<\frac78 .
$$

选择 $W=\lceil7C/8\rceil$，由 $z_1g^2$ 的整数性得到 $8z_1g^2<7C$。本节外部输入及四阶矩加强均未纳入无条件 Lean 结论。

## 6. 窗口、平移和下一步

记 $G=\gcd(M_m,M_n),\ U=M_n/G,\ V=M_m/G,\ \Delta_0=|U-V|$，$d=m-n,\ X=m+n+k+1$。固定任意 $j\ge0$，以下条件等价。

* 正反两个方向的第 $j$ 阶检验对每个保留集都通过，包括空集。
* 任取两个相邻位置，分别作单点保留，两个方向均通过。
* $\operatorname{lcm}(d,X)^{j+1}\mid\Delta_0$。

[DeletionExact](../LeanSmallProblems/Erdos677/DeletionExact.lean) 还允许任意逐素数覆盖族。[RayReducedGap](../LeanSmallProblems/Erdos677/RayReducedGap.lean) 在 $X^2\mid\Delta_0$ 下已给 $g^2\mid L_*^2|Bq^\epsilon-Ap^\epsilon|$。这一步无须先认定碰撞，系数差的正性仍需另证。[平移压缩](erdos677-shift-compression.md)进一步在纸笔上说明，全部平方平移只要求一个 $\mathcal L_0\mid dX$ 整除 $U^2-V^2$，已被两方向一阶检验蕴含。任意预先给定的有限批素数还允许局部同时通过的构造，构造没有确保必要高度界。

下一步应寻找随表项变化的约束。具体地，取任意 $T$ 及两张表中的比例，先用第 4 节的 $R$ 恢复唯一尺度，再研究是否必有一个随 $p,q,g$ 变化的素数，使得两段中该素数幂的最大指数不同。特别值得先检验 $z_1=0$ 时，能否用 $g$ 的精确整除和修正分母 $q_2=(3q^2g^2-C)/D_2$ 强制这种分歧。若只继续增加预选平移或重复固定阶数的删项，按上面的等价定理不会得到这一点。即使第零项全部排除，小 $g$ 对应的正编号仍需独立论证。

## 7. 查重与验证记录

* [Google DeepMind 的题面](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/677.lean)仍标记为开放并保留 `sorry`。本地 `leanref` 检到 open-math-agents 的 677 约化文件。[其 1005 证明](https://github.com/lefttosolve2/open-math-agents/blob/43bdb127d2857c60f54d9f8c662b6d04f05f3b2c/proofs/Erdos1005.erdos_1005.lean#L1307)的 `farey_neighbor_den_sum` 和 `farey_neighbor_det` 已在单位区间的 Farey 邻项条件下给出标准分母和与行列式结论。本库从任意非负目标构造所需邻项，没有引入该题的证明依赖。勒让德判据复用 Mathlib 的 `Real.exists_rat_eq_convergent`。
* 本轮用本地文献全文、公开仓库和 alphaXiv 按题号、连续区间最小公倍数、连分数和 Farey 邻项检索。Exa 本轮因额度不足没有返回结果。检索到的固定长度和间距限制不能直接推出分段空表。另见[既有文献核对](erdos677-literature.md)。查重范围有限，不据此断言原创性。
* 独立代理只读复核了 RayBracket、RayJoint、RayExclusion、RayLower 以及两篇配套纸笔推导，另核对了第 5 节位置界的换元和常数。没有独立重建全部模块。
* [短表提交](https://github.com/WSGMReallyAi/lean-small-problems/commit/be2cdf7206569fba0814625b18236b83194381df)后，`lake build LeanSmallProblems.Erdos677.All` 通过，原题 `Erdos677.lean` 第 64 行仍含 `sorry`。Lean MCP 的 `lean_diagnostic_messages` 对 16 个本轮改动文件均返回完整空诊断，客户端在返回后报告事件循环关闭的清理警告。另用 `lake env lean` 检查 85 项公开结果的 `#print axioms`，均只用标准公理的子集。这一数目含两个旧模块内的已有结果。
