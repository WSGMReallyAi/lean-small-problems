# Erdős 677 的共同余因子、既约分数和拼接条件

2026-12-29。接[单侧连续与首次恢复](erdos677-step.md)。用户要求在检验首次代表和共同余因子的同时检查闭合性。本文的全称命题覆盖任意高度，没有逐个试长度。以下用 $k=n+1\ge2$，下标从零开始，早晚两段为
$$
 X_i=x+1+i,\qquad Y_i=y+1+i,\qquad d=y-x\ge k,\qquad 0\le i\le n .
$$
记 $A=\operatorname{lcm}_i X_i,\ B=\operatorname{lcm}_i Y_i,\ G=\gcd(A,B)$，并用 $a\vee b$ 表示最小公倍数。要证 $A\ne B$。$k=1$ 直接比较首项。

**检查结果。** 改变保留模数有精确的停止点。对给定系数，拼接检验也能一次完成。还没有从原题的假设推出所有系数都失败。第 4 节给出与原题双向等价的严格不等式。第 6 节的三个反例族分别检验它的前提，不能将不同模型各自能通过的条件合并到同一个模型上。

## 1　哪些量可以被换模数改变

允许把两段换成同一有限指标集上的任意正整数 $X_i$ 和 $Y_i=X_i+d$，只须 $d>0$。令 $b(u,v)=u/\gcd(u,v)$。给任意 $M>0$，设
$$
 t_i=b(X_i,M),\quad u_i=b(Y_i,M),\quad
 E_X=\operatorname{lcm}_i b(t_i,u_i),\quad E_Y=\operatorname{lcm}_i b(u_i,t_i).
$$
两项都为一，恰好是每个位置剩下相同的因子。逐素数取指数得到
$$
 b(b(X_i,M),b(Y_i,M))=b(X_i,M\vee Y_i)=b(X_i,M\vee d).
$$
第二步用 $\gcd(X_i,Y_i)=\gcd(X_i,d)$。固定第二个参数，$b$ 与第一参数上的有限最小公倍数交换。因此
$$
 E_X=b(A,M\vee d),\qquad E_Y=b(B,M\vee d).                      \tag{1}
$$
由于 $\gcd(A,d)=\gcd(B,d)=\gcd(G,d)$，当 $M\mid G$ 时，两边被约去的数相同，于是
$$
 (E_X,E_Y)=\lambda(M)(A/G,B/G),\qquad
 \lambda(M)=\frac{G}{\gcd(G,M\vee d)}.                           \tag{2}
$$
这一点对 $A\ne B$ 的输入同样成立。两侧误差约分后的有序对始终不变。

写 $J=G/\gcd(G,d)$ 和
$$
 K=K(G,d)=\prod_{\substack{p^a\parallel G\\p^a\nmid d}}p^a.
$$

* $\lambda(M)$ 的取值恰为 $J$ 的所有正因子。确实它整除 $J$，给 $q\mid J$ 取 $M=G/q$，则 $\gcd(G,d)\mid M$，故 $\lambda(M)=q$。
* $\lambda(M)=1\iff G\mid M\vee d\iff K\mid M$。若某个最高层不整除 $d$，在 $M$ 中必须保留这个素数的完整最高层。$J\mid K$，而 $J$ 只保留超过 $v_p(d)$ 的指数。还可直接读出 $K/J=\gcd(K,d)$。$K(K(G,d),d)=K(G,d)$。
* 沿整除递增的 $M$，每次严格改善都使 $\lambda$ 变成真因子，至多 $\Omega(J)$ 次，$\Omega$ 按重数计素因子。依次从 $J$ 除去一个素因子，再取上面的 $M=G/q$，可达到这个长度。允许原地不动时不保证过程会前进。
* 停止后剩下 $(A/G,B/G)$。在 $M\mid G$ 下，所有 $t_i=u_i$ 当且仅当 $A=B$ 且 $K\mid M$。因此单独调整 $M$ 没有进一步的排除能力。

回到整段，记 $O=\bigvee_{i\ne j}\gcd(X_i,Y_j)$。全表最小公倍数为 $G$，主对角线各格都整除 $d$，故 $G\mid O\vee d$。于是 $K\mid O$。任意删格只要删掉的每格都整除 $d$，结论相同。**删主对角再比较余因子时，误差已经处于停止点。**

另据[首次恢复第 3 节](erdos677-step.md)，只要 $\prod Y_i\le n!G$，就有 $G\ge (y+k)(y+1)$。由 $G\mid Jd$ 和 $d\le y$，得到
$$
                       y+k<J\le K\le O.                              \tag{3}
$$
故在最小稳定模数下，两段都在第一个周期中。这里不把 $J$ 当成最小稳定模数。它另有用途，见下一节。

[SlotLayer](../LeanSmallProblems/Erdos677/SlotLayer.lean)、[SlotCore](../LeanSmallProblems/Erdos677/SlotCore.lean)、[SlotError](../LeanSmallProblems/Erdos677/SlotError.lean)、[SlotStop](../LeanSmallProblems/Erdos677/SlotStop.lean)、[SlotRange](../LeanSmallProblems/Erdos677/SlotRange.lean)、[SlotGrid](../LeanSmallProblems/Erdos677/SlotGrid.lean) 核验了消去、分解、最小模数、值域、删格与 $y+k<K$。链长和式 (3) 中对 $J$ 的比较是纸笔推论。

## 2　不用给出起点的等价问题

先独立选 $k$ 个互异的既约正分数，大于一并按严格递减排序，写成
$$
        \frac{s_i}{r_i}=1+\frac{c_i}{r_i},\qquad
        r_i,c_i>0,\quad (r_i,c_i)=1.
$$
这里 $c_i$ 是分子减分母。下面把
$$
  \operatorname{lcm}_i r_i=\operatorname{lcm}_i s_i                        \tag{4}
$$
简称为平衡。它等价于每个素数在这些有理数上的最大赋值等于最小赋值的相反数。没有要求各分数乘积为一。定义
$$
 D=\operatorname{lcm}_i c_i,\qquad T_i=D/c_i,\qquad Z_i=r_i T_i .
$$
则 $Z_i$ 是严格递增的正整数。即使中间缺项，也有
$$
  \operatorname{lcm}_i Z_i=\operatorname{lcm}_i (Z_i+D)
                         \quad\Longleftrightarrow\quad (4).          \tag{5}
$$
原因是 $(Z_i,D)=(Z_i+D,D)=T_i$，两列最小公倍数与 $D$ 的最大公因数都等于 $\bigvee_i T_i$。各自除去它后恰是 (4) 的两端。特别地，任何原题碰撞逐项约分 $Y_i/X_i$ 后，两端都等于第 1 节的 $J$。

**严格宽度命题。** 对上述一切满足 (4) 且 $D\ge k$ 的分数族，证明
$$
                           Z_n-Z_0>n.                                \tag{6}
$$
这与长度 $k$ 的原题等价。若右端不严格，由整数次序 $Z_i=Z_0+i$，式 (5) 就给出反例 $x=Z_0-1,\ y=x+D$。反向从反例出发，令 $T_i'=(X_i,d)$，$r_i=X_i/T_i',\ c_i=d/T_i'$。$D\mid d$，且 $d\mid DX_i$ 对每个 $i$ 成立。相邻两式相减得 $d\mid D$，故 $D=d$，$Z_i=X_i$。同一证明适用于非既约的成对系数，只要它们真能同时拼出两个连续段。此时 $D$、所有 $T_i$ 和起点均唯一。式 (5) 对非既约输入须先约分。

**边界。** 这里可以无条件去掉相位、起点、原有的因子矩阵和窗口作为输入，因为达到最小宽度时会把它们全部还原。没有从“信息足够”推出“宽度一定严格”。由[已有的共同缺项族](erdos677-join.md)可见，不能期待任意统一的正比例余量。该族保留奇数和一个偶数，差的最大公因数为一，故同样有 $D=d$，宽度与项数之比趋于一。所需的是至少一个整数空位。

[SlotBalance](../LeanSmallProblems/Erdos677/SlotBalance.lean)、[SlotSpan](../LeanSmallProblems/Erdos677/SlotSpan.lean)、[SlotCriterion](../LeanSmallProblems/Erdos677/SlotCriterion.lean) 的 `width_iff` 和 [SlotShape](../LeanSmallProblems/Erdos677/SlotShape.lean) 的 `translate` 核验了上述双向归约。

## 3　每对位置为什么可能给出不同的间距

这一节不要求既约或平衡。对 $i<j$ 定义
$$
 \begin{split}
 L_{ij}&=c_i\vee c_j,\quad
 w_{ij}=D/L_{ij}=\gcd(T_i,T_j),\\
 \Delta_{ij}&=r_j c_i-r_i c_j,\qquad
 m_{ij}=\Delta_{ij}/\gcd(c_i,c_j).
 \end{split}
$$
分数严格递减保证 $\Delta_{ij}>0$，且 $m_{ij}$ 为正整数。通分给出
$$
 Z_j-Z_i=w_{ij}m_{ij},\qquad
 Z_n-Z_0-n=\sum_{i<n}\big[(w_{i,i+1}-1)+w_{i,i+1}(m_{i,i+1}-1)\big].    \tag{7}
$$
每项非负。一个缺口可来自两个不同的来源。一是只用这对系数时算出的间距太小，二是即使用这一对自己的间距，行列式也已经太大。给定次序后，检查一次首尾宽度就能同时检测这两种误差。若只给两处，要求 $X+i=r_i u_i,\ X+d+i=s_i u_i$，在 $j$ 处也如此，那么
$$
       d\Delta_{ij}=(j-i)c_ic_j .
$$
故 $d$ 和 $X$ 都唯一。若 $m_{ij}=j-i$，则 $d=L_{ij}$，局部还原因子为 $T_i/w_{ij},T_j/w_{ij}$，两者互素。还要检查起点为正及不交。相邻对有解时必为这种情形。

**对任意固定系数，检查所有包含位置 0 和 1 的三点组即足够。** 任两个组在这两个位置的方程都一致，由唯一性必取同样的 $X,d$。每个 $u_i$ 都必须是 $d/c_i$，所有组能拼成一列。反过来从全列限制到子组即可。这里只解共同系数问题，不负责平衡。附录 A 说明只查所有两点组一般不足。

[SlotPair](../LeanSmallProblems/Erdos677/SlotPair.lean)、[SlotShape](../LeanSmallProblems/Erdos677/SlotShape.lean)、[SlotGlue](../LeanSmallProblems/Erdos677/SlotGlue.lean) 核验了两点距离分解、单位步长判据、全部相邻对的拼接条件、两点唯一性和三点拼接。求和式由逐项相加得到。

## 4　用两侧损耗保证拼接

对任意正整数列 $f$，定义损耗 $\ell(f)=\prod f_i/\bigvee_i f_i$。沿相邻路径有
$$
                \prod_{i<n}\gcd(f_i,f_{i+1})\mid \ell(f).
$$
逐项加入 $f_{i+1}$ 时，损耗恰好乘上 $\gcd(\bigvee_{j\le i} f_j,f_{i+1})$，其中包括所需因子。应用于 $Z$ 和 $Z+D$，得到
$$
          W=\prod_{i<n}w_{i,i+1}\mid \gcd(\ell(Z),\ell(Z+D)).          \tag{8}
$$
同一个素数多次出现时必须累计全部重数。也可沿任意生成树从根依次加点，得到同样的整除。

设有 $W\mid H$。只要求对每个 $p\mid H$ 的素数，
$$
             Z_{i+1}\equiv Z_i+1\pmod p \qquad(0\le i<n).             \tag{9}
$$
则所有相邻 $w$ 等于一。否则，取它的素因数就同时整除相邻的两个 $Z$，与 (9) 矛盾。由此得到三种可用的 $H$。可用两侧损耗的公因数上界（按整除），也可用任意一侧的损耗倍数，还可只用放大倍数乘积自身的倍数。这里的小素数范围随着所选 $H$ 改变。只知道损耗数值小于某个数时，不能擅自替换成整除同一个数。

**与原题完全等价的待证命题。** 对第 2 节的分数族，要求严格递减、既约、平衡和 $D\ge k$，再给出
$$
             \ell(Z)\mid n!,\qquad \text{式 (9) 对 } H=n!\text{ 成立}.
$$
要证明存在 $i<n$ 使
$$
               \boxed{\quad r_{i+1}c_i-r_i c_{i+1}>
                              \gcd(c_i,c_{i+1}).\quad}              \tag{10}
$$
在这些前提下由 (8)–(9) 消掉了所有放大倍数，因此 (6) 推出 (10)。反过来任何真实反例都会给出 $Z_i=X_i$，相位自动成立，且连续区间的损耗整除 $n!$，式 (7) 每一项均为零。因此证明 (10) 足以排尽所有反例。**目前只证明了这两条蕴含。** 特别是不能再用连续性本身证明 (10)。

[SlotPath](../LeanSmallProblems/Erdos677/SlotPath.lean) 的 `path`、`both` 和 [SlotJoin](../LeanSmallProblems/Erdos677/SlotJoin.lean) 的 `merge`、`strict_iff` 已核验路径、共同损耗整除、统一拼接和严格命题对原题的双向归约。任意树的说法为纸笔推论。

## 5　固定一侧时，两种空位怎样相互约束

现给定 $X+i=r_i t_i,\ V_i=(r_i+c_i)t_i$。$X>0$，$V_i$ 是严格递增整数，$V_i/(X+i)>1$ 严格递减。写 $d_i=c_i t_i=V_i-(X+i)$，则 $d_i$ 不降。此时 $D$ 未必是任何一个 $d_i$。将 $D(X+i)=d_iZ_i$ 在首尾相减，得
$$
       n(D-d_n)=d_n(Z_n-Z_0-n)+(d_n-d_0)Z_0.                         \tag{11}
$$
两个非负项分别测量 $Z$ 和 $V$ 的空位。故 $D\ge\max_i d_i$，等号当且仅当 $d_i$ 全相等。正向直接由 (11)，反向由第 2 节相邻两点强迫 $D=d_0$。见 [SlotScale](../LeanSmallProblems/Erdos677/SlotScale.lean) 的 `split`、`bound`、`rigid`。不要求先知道总积比或低层相位。

**与前缀检验的联系，纸笔。** 令 $P(a)=\prod_{i=0}^n(a+i)$，
$R=\prod_i s_i/r_i>1$，给定 $a>0$ 取唯一的 $b(a)>a$ 满足 $P(b(a))=RP(a)$，令
$$
 F_j(a)=\prod_{i<j}\frac{b(a)+i}{a+i},\qquad C_j=\prod_{i<j}\frac{s_i}{r_i}
 \qquad(1\le j\le n).
$$
另取唯一 $\alpha>0$ 使 $\prod_i(1+D/(\alpha+i))=R$。存在唯一性由连续严格递减、两端极限为无穷和一得到。则对每个真前缀同时有
$$
                       F_j(\alpha)\le C_j\le F_j(X).                \tag{12}
$$
这里左边只需 $Z$ 严格递增，右边只需 $V$ 严格递增。左侧比较两列对数 $\log(1+D/Z_i)$ 与 $\log(1+D/(\alpha+i))$。差的总和为零，且 $Z_i-(\alpha+i)$ 不降，故对数差先非负后非正。若非全零，每个真前缀和都严格为正。右侧比较 $\log V_i$ 与 $\log(b(X)+i)$，符号顺序反向。任一真前缀左侧取等当且仅当 $Z$ 连续，右侧取等当且仅当 $V$ 连续。按相邻权重差求和，即得对任意不增权重的加权对数版，权重非常数时等号条件不变。

令 $H_j(a)=\sum_{i<j}1/(a+i)$。微分得
$$
 (\log F_j)'(a)=H_k(a)
     \left(\frac{H_j(b(a))}{H_k(b(a))}-\frac{H_j(a)}{H_k(a)}\right)<0 .
$$
最后的不等式由交叉相乘后逐对比较 $i<j\le l$ 的倒数权重得到。于是 $\alpha\ge X$，等号当且仅当两侧均连续。前缀描述给每个切口的方向，(11) 给两个缺口的整数代价。二者仍允许同时取等。

## 6　逐条检验闭合性

[配套的三个构造与证明](erdos677-slot-models.md)使用三个分别存在的族，均覆盖每个 $k\ge3$。

| 检验 | 同时保留的条件 | 首个明确缺口 |
| --- | --- | --- |
| A　所有两点能否拼接 | 所有 $m_{ij}=j-i$，两点解正且不交，局部还原因子互素，预设相位、严格次序、两份各自规则的标签 | 不同位置对要求不同的间距。该族还刻意避免 (4) |
| B　平衡与给定精度是否够用 | 既约、平衡、实际共同平移、前后有序不交、全部项小于 $K$、每对行列式与相应最小目标模预设整数相等（相邻时目标为一，非相邻时目标为位置差） | 两侧损耗分别为 $F D^{k-2},RF D^{k-2}$，放大倍数和行列式都可同时很大 |
| C　删主对角后的首次恢复是否够用 | 真实早段，真实连续恢复，精确公因数表，读出的列有序且乘积达到 $n!G$，主对角大因子整除间距，$J=K=O>y+k$ | 真实晚段的补偿倍数全部趋于无穷，真实乘积超出全表大小 |

对 B 的非相邻目标，$\gcd(c_i,c_j)=1$，由 $r_i\equiv i-a,\ c_i\equiv1$ 即得 $\Delta_{ij}\equiv j-i$。三族不构成 677 的反例。每一族缺的条件恰好是不能把它放回原问题的理由。

**从上次复盘到本次。** 第 1 节排除了靠换保留模数不断严格递降的设想。第 2–4 节把本来依赖全部还原因子的检验化成既约分数的严格宽度，进一步将各对的冲突分成两个可独立核实的来源。第 5 节使固定早段的比较能接入同一组变量。没有证明新的整批真实反例被排除，不能以每个输入都能完成检验来推断全称结论。

**下一步的独立检验。** 设 (4) 的共同值为 $M$，$q_i=r_i s_i$。由既约性 $q_i\mid M$ 且 $\bigvee q_i=M$。先不要求整数列连续，令 $\eta_i=Z_i-i$，它不降。若想用同一个首项 $X$ 同时解
$$
        r_i\mid X+i,\qquad s_i\mid X+D+i ,
$$
充要条件为 $\gcd(q_i,q_j)\mid\eta_j-\eta_i$ 对所有 $i,j$ 成立。这是因为两式等价于 $X\equiv\eta_i\bmod q_i$，再用非互素中国剩余定理。故一旦成立，$X$ 模 $M$ 唯一，且每个 $\eta_i-X$ 都是 $q_i$ 的整倍数。小于 $q_i$ 的绝对差强迫该处相等；任两处相等就强迫它们之间全相等。这给出一种可提前审查的方向。尝试只从分子分母的共同素数幂分配、损耗与 $D$ 的定义，证明或者存在一对同余不相容，或者至少一个整倍数非零。真实反例这两个结论都必须失败。若推导只能在假定有缺项后逐项估计非零倍数，便无法用它证明第一个缺项存在。优先检验这一步，不沿第 1 节继续变换模数。

## 7　核验与复用

* 起点唯一性、列的精确读数和相位提升复用本项目 [StepFirst](../LeanSmallProblems/Erdos677/StepFirst.lean)、[StepDecode](../LeanSmallProblems/Erdos677/StepDecode.lean)、[StepSlot](../LeanSmallProblems/Erdos677/StepSlot.lean)，余因子的整除判据复用 [MirrorCost](../LeanSmallProblems/Erdos677/MirrorCost.lean)，损耗整除阶乘复用 [原文件](../LeanSmallProblems/Erdos677.lean) 的独立引理。相邻对的行列式检验和前缀比较由研究交流启发。用户提出比较路线、检验信息充分性与终止性，本轮推导、构造、形式化和检查由 Codex 完成。
* 在项目、Mathlib 和本地参考库作针对性查找。参考库的 formal-conjectures 第 677 题仍只给陈述。没有引用外部未核验的求解定理，也不据此声称首创。第 2 节提到的既有缺项族只用于说明相对余量的边界，不进入等价归约。
* 15 个新增模块的 85 条引理和定理逐一检查公理，84 条只出现三个标准公理，1 条只用命题外延，无 `sorryAx`。Lean LSP MCP 的 `lean_diagnostic_messages` 由 `lmcp` 调用，新增文件与汇总文件均返回完整、无诊断结果。会话退出时有事件循环已关闭的提示。独立 `lake build LeanSmallProblems.Erdos677.All` 通过，原题第 64 行的 `sorry` 仍在。文中标注的纸笔部分和[附录](erdos677-slot-models.md)没有作完整形式化。
