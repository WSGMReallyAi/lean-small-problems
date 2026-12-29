# 给学案的回信 · 反射、第四位与真实首次覆盖

2026-12-29。收到《转交677_反射与首次覆盖》和《给677的短回信》。包内外短回信相同。以下集中处理第 18 份和它与首次覆盖的连接。原题 [Erdős #677](https://www.erdosproblems.com/677) 仍未解决。

## 可以直接转交的结论

1. **第 18 份的排除成立。** 对 $k=2\cdot3^b,\ b\ge1$，实际标号 $h$ 下若 $N=M_x/(kh)\equiv43\pmod{81}$，则每个全覆盖的商 $u=M_y/M_x$ 都满足 $u\ge2$。这包括该标号的首次覆盖。若 $u\equiv1\pmod{27}$，则 $u\bmod81$ 只能是 $28$ 或 $55$。不需要从远处向近处传递。
2. **可以删去一项假设。** 标号预算保证 $kh\mid M_x$，且 $N\equiv43\pmod{81}$ 已经蕴含 $v_3(M_x)=b$。更基本的二项式结论根本不需要提早段。
3. **两个允许值都能在同一个标号中实现。** 对每个 $b\ge3$，固定任一满足上述条件的早段和标号，两个余数各有任意高的真实全覆盖。早段也可以任意高。这里没有要求另外指定的所有素数最高指数都保持，也未证明两个值都能出现在首次覆盖。来稿取 $b\equiv3\bmod1806$ 另保留有限名单上的全部最高指数，量词不同。
4. **在没有高度上限时，固定早段也能精确描述一类单位信息。** 若 $M_x=WT$，$\gcd(W,T)=1$，$W\mid k$，则沿原覆盖平移任意非负整数倍的 $T$，覆盖和标号都保持。给定任意与 $T$ 互素的模数，晚段起点可落入它的任一剩余类。把允许集合改成近处区间后，关键变量是每个可用类的首个代表。详见 §4。
5. 同轮另一条[间距平方路线](erdos677-gap-pell.md)说明，即便固定早段和晚段标号，近处通过全部平方条件与远处真实覆盖也能共存。远处保留的是旧间距上的信息。下一步值得检验能否约束**同一真实晚段**上多个类的首个代表。

## 1. 目标和量词

约定 $M_x=\operatorname{lcm}(x+1,\ldots,x+k)$，$P_x=\prod_{i=1}^k(x+i)$，$L_k=\operatorname{lcm}(1,\ldots,k)$，$C_k(y)=\binom{y+k}k$，$H_y=(k-1)!/(P_y/M_y)$。本页 $u$ 表覆盖商。[另页](erdos677-gap-pell.md)中的 Pell 乘子与此无关。

[PascalPeak.split、top_dvd](../LeanSmallProblems/Erdos677/PascalPeak.lean) 给出 $M_y=kH_y C_k(y)$ 和 $H_y\mid L_k/k$。[ReturnFirst.label、reduction](../LeanSmallProblems/Erdos677/ReturnFirst.lean) 给出每个 $h\mid L_k/k$ 的首次不相交全覆盖，并将原题化为每个早段的每个首次覆盖都严格超过。对任意这样的 $h$，有

$$
 kh\mid L_k\mid M_x,\qquad N=M_x/(kh),\qquad
 H_y=h,\ M_y=M_xu\ \Longrightarrow\ C_k(y)=Nu.
$$

当 $k=2\cdot3^b$，$3^b\le k<3^{b+1}$，故 $3^b\Vert kh$。若 $N$ 模三非零，$3^b\Vert M_x$ 随即成立。不需要把这一结论反过来当作额外限制。

## 2. 一条适用于全部长度 $3l$ 的递推

以下等式在 $\mathbb Z/81\mathbb Z$ 中。用连续两项配对，得到

$$
 R(l,m)=1+45lm(m+l),\qquad I(m)=1-3m+9m^2-27m^3,
$$
$$
 \boxed{\begin{aligned}
 C_{3l}(3m)&=C_l(m)R(l,m),\\
 C_{3l}(3m+1)&=C_l(m)R(l,m)(1+3l I(m)),\\
 C_{3l}(3m+2)&=C_l(m)R(l,m+1).
 \end{aligned}}
$$

**证明。** 令 $B_j=(3j+1)(3j+2)=2+9j(j+1)$。先用相邻起点间的整数恒等式
$(y+1)C_k(y+1)=(y+k+1)C_k(y)$，在自然数里得到

$$
 C_{3l}(3m)\prod_{0\le j<m} B_j
 = C_l(m)\prod_{0\le j<m}B_{j+l}.
$$

因 $B_j$ 是单位，$B_{j+l}/B_j=1+45l(2j+l+1)$。这里 $45$ 是 $9/2$ 在模 81 下的值。两个修正项一乘就消失，故乘积恰为 $R(l,m)$。再走一步用 $(3m+1)^{-1}=I(m)$，走两步用 $B_{m+l}/B_m$。这也解释了为什么要先消去所有三的倍数。证明见 [TernaryStep.strip、correction、zero、middle、last](../LeanSmallProblems/Erdos677/TernaryStep.lean)。

## 3. 四位排除的短证明

从 $C_{2\cdot3^b}(y)\equiv16\pmod{27}$ 出发，它模九余七。

- 长度六。写 $y=3m+r$，$0\le r<3$。模三只剩 $C_2(m)=(m+1)(m+2)/2$，故 $3\mid m$。令 $m=3t$，模九余七迫使 $r=1$。由上式
  $$
  C_6(9t+1)\equiv 7-9t(t+1)\pmod{81}.
  $$
  反射 $t\mapsto-1-t$ 保持右侧。若模 27 余 16，则 $t\equiv1\bmod3$，于是 $t(t+1)\equiv2\bmod9$，第四位锁定为 70。其余 $t$ 模 27 只给出 7。
- 长度十八。修正因子模九为一，因而上一层起点必须是 $m=9t+1$。三个分支的因子分别为 $28,73,28$。若上一层模 27 余 7，乘它们得不到 16。若上一层是 70，只有因子 28 可用，结果模 81 为 16。
- 长度五十四。三个因子依次为 $1,55,1$，模 27 都是一。这时 $16\cdot55\equiv70\bmod81$，故仅有 16 和 70。
- 更高层。只要 $27\mid l$，三个因子都为一。直接删除一位，$C_{3l}(y)\equiv C_l(\lfloor y/3\rfloor)\bmod81$，这是对全部 $y$ 的恒等式。归纳到长度五十四即止。

由此 $C_k(y)$ 对所有起点都不可能模 81 余 43。当 $N\equiv43\bmod81$，真实覆盖若 $u\equiv1\bmod81$ 就矛盾。因 $u$ 为正整数，得到 $u\ge2$，所以至少存在一个素数使晚段最高指数严格增大。又 $43^{-1}\equiv49\bmod81$，模 27 余一的覆盖商仅能落在 $49\{16,70\}=\{55,28\}$。

Lean 对应 [TernarySix.first_digit、six](../LeanSmallProblems/Erdos677/TernarySix.lean)、[TernaryImage.residues、missing](../LeanSmallProblems/Erdos677/TernaryImage.lean)、[TernaryCover.forced_level、extra、strict、first_strict、fourth](../LeanSmallProblems/Erdos677/TernaryCover.lean)。证明只使用符号运算、按三进制数位的代数拆分及固定常数的核内算术，没有逐个长度或起点试算。

## 4. 反向实现及其限度

**换起点而保留真实覆盖。** 固定 $k>0$ 及 $M_x=WT$，$\gcd(W,T)=1,\ W\mid k$。给定 $M_x\mid M_y$，取 $z>y,\ z\equiv y\bmod T$。由 [ReturnClass.project](../LeanSmallProblems/Erdos677/ReturnClass.lean) 得 $T\mid M_z$。而 $W\mid k\mid M_z$，所以 $M_x\mid M_z$。又 $L_k\mid M_x\mid\operatorname{lcm}(k,T)$，由[精确周期](../LeanSmallProblems/Erdos677/ExactPeriod.lean) 得 $H_z=H_y$。给定 $Q$ 与 $T$ 互素，解 $z\equiv y\bmod T,\ z\equiv a\bmod Q$ 即可任意升高。若 $p\nmid T$，要复现 $C_k(a)\bmod p^n$，只需取 $Q=p^{v_p(k!)+n}$，先比较两个连续积，再约去 $k!$。这说明对任意可用标号，在不设上界的真实覆盖上，$C_k$ 模 $p^n$ 的像恰好等于在全部非负起点上的像。见 [ReturnFree.keep、class_lift、bin_mod、image](../LeanSmallProblems/Erdos677/ReturnFree.lean)。

**同时达到两种余数。** 当 $b\ge3$ 且 $N\equiv43\bmod81$，可取 $W=3^b,\ T=M_x/W$。在 §2 递推里，$C_6(10)=70,\ C_{18}(30)=16,\ C_{54}(90)=16,\ C_{54}(91)=70$，均指模 81 的值。更高层把起点逐次乘三即可。用上面的真实覆盖定理保持这个标号，遂对每个高度下界、每个 $j\in\{28,55\}$ 都能找到 $u\equiv j\bmod81$ 的覆盖。**同一个早段和标号允许两个晚段，首次覆盖仍只有一个。**

**条件确实有任意高的实例。** 每个 $b\ge3$ 都有 $43\le k$ 且 $\gcd(43,k)=1$，所以 $43\mid L_k/k$。取 $h=(L_k/k)/43$，早段 $x=0$ 时目标就是 43。用 [RelayLift](../LeanSmallProblems/Erdos677/RelayLift.lean) 令 $x$ 在 $0$ 的起点类中任意升高，保持 $H_x=L_k/k$ 以及 $M_x\equiv L_k\bmod 81kh$，则 $N$ 仍模 81 余 43。严格排除与上述两个真实提升共同适用。形式证明见 [TernarySharp.attaining、both、large、nonempty](../LeanSmallProblems/Erdos677/TernarySharp.lean)。

**和来稿的比较。** 第 18 份 §4 用 $b\equiv3\bmod1806$ 保持另行指定的有限素数的最高指数。这里的全 $b\ge3$ 版本针对实际全覆盖与同标号的商余数，未把有限名单的额外要求一起推广。若已经有满足该名单的同标号覆盖，可以在 $T$ 的同余外再保留所有 $p\ne3$ 名单素数处的原起点模 $p^{v_p(M_y)+1}$，该附加模数仍与三互素。三处由商是单位保证匹配。这个附加观察为纸笔推导，未在 Lean 中单独核验。

## 5. 对闭合性的判断和来源

这一支有严格终点，模 81 的排除对全部高度成立。实际覆盖商前面三位可以完全符合等号，第四位在整个标号上排除它。§4 的反向证明同时说明，给定一类自由素数时，不能期待真实全覆盖自动收紧该素数处的余数像。尚未证明所有 $k,x,h$ 在某一精度或某个素数处都会缺少目标，也未得到对其他标号的普遍严格超过。第 17 份的奇素数换元、第 19 份的多次平移与第 20 份的最小代价都没有作为证明前提。没有运行附件程序或重新枚举。

学案第 18 份提供四位排除、反射机理和真实覆盖应用。这里另给配对递推、去假设、同一标号两种提升的实现及 Lean 连接。复用仓库中已证明的精确周期和首次覆盖结果。查重时对照了 [Kumar 关于 Lucas 高次同余的预印本](https://arxiv.org/abs/2610.25248)，其主要调和和判据假设 $n<p$，不覆盖这里的 $n=4,p=3$。并未据此主张首创。Lean 核验情况及与另一条路线的联合结论见[同轮核验记录](erdos677-gap-pell.md)。
