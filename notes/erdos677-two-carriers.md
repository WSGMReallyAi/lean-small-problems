# Erdős 677 的间距因子如何分配到两行

2026-12-28。符号沿用[三项恢复与有限除数表](erdos677-quotient.md)。设 $m=n+d,\ d\ge k\ge2$。本页研究的是**真实碰撞**要求的独立算术限制。只要 $M_m=M_n$，对任意素数 $p,q$、任意 $e,f\ge0$ 和满足 $d=r p^e q^f$ 的正整数 $r$，就有
$$
 \boxed{d\le C_k r^{2k},\qquad C_k=k\,2^k L_k^{4k+2}.}                       \tag{1}
$$
该结论允许两个因子都不足以单独排除碰撞。更一般地，$p^e,q^f$ 可以换成下面 §2 中由两个位置承载的互素因子。常数只用于给出有效终点，数值很大。此处没有排除终点以下的全部情形，也没有证明所有可能的间距都集中在两行。

## 1. 用两次整除消去起点

设 $L=L_k,\ D=B-A$，这里 $D$ 表示系数差，插值分母仍写作 $D_{k,s}$。碰撞给出
$$
 0<A<B,\quad (A,B)=1,\quad kAB\mid L,\quad A P_k(n+d)=B P_k(n).
$$
取 $S=(n,n+k]\cap\mathbb N$。对任意 $y\in S$ 定义
$$
 E_y=By-A(y+d)=Dy-Ad .
$$
有统一估计
$$
                    0<E_y<kBd\le Ld .                                    \tag{2}
$$
左边来自其余 $k-1$ 个比值都严格大于一。右边用 [Joint](../LeanSmallProblems/Erdos677/Joint.lean) 已证的第一余项正性
$$
 kd(A+B)-(2n+d+k+1)D>0 .
$$
从 $2E_y=(2y+d)D-(A+B)d$ 及 $y\le n+k$ 得
$2E_y<(k-1)d(A+B)+(k-1)D\le2(k-1)Bd$。Lean 只使用较宽的 (2)。

任取 $u\mid d$。称 $y$ 承载 $u$，若 $\gcd(u,M_n)\mid y$。不要求 $u\mid y$。对素数幂 $u$，它和 $M_n$ 的最大公因数仍为该素数的幂，因此总可取一个达到所需指数的位置。对任意 $u$，将其各完整素数幂分别分给合适的位置，再把分到同一位置的相乘，就得到两两互素的各行因子。某个合数能否只用一个位置，正好取决于这些最高层能否同时命中。

**联合整除。** 设
$$
 G=\gcd(d,M_n),\quad H_y=\gcd(d,\operatorname{lcm}(S\setminus\{y\})),\quad
 g_y=\gcd(d,y),\quad
 c(u)=\gcd(u,D)\gcd(u,L_{k-1}).
$$
则只要 $y$ 承载 $u$，就有
$$
                         u^2\mid c(u)E_y .                                 \tag{3}
$$
证明用 [WindowValuation](../LeanSmallProblems/Erdos677/WindowValuation.lean) 的 signed_dvd 和 omit_one。保留全部项得 $d/G\mid D$。抽出位置 $y$，先在该位置约掉 $g_y$，其余位置共同给出 $d/H_y$ 的精度，故 $g_y(d/H_y)\mid E_y$。又因 $u\mid G(d/G)$ 且 $\gcd(u,G)\mid g_y$，得到 $u\mid g_y\gcd(u,D)$。同理 $u\mid\gcd(u,H_y)(d/H_y)$。其中 $\gcd(u,H_y)$ 的每个素数幂既整除 $y$，又整除另一项，因而整除 $L_{k-1}$。两式相乘即得 (3)。这一步不要求 $\gcd(u,D)=1$，也保留了在多行重复命中的低素数幂。见 [QuotientSquare](../LeanSmallProblems/Erdos677/QuotientSquare.lean)。

**单行排除。** [QuotientGap](../LeanSmallProblems/Erdos677/QuotientGap.lean) 使用周期预算的完整形式
$$
 \operatorname{lcm}(\gcd(u,L_{k-1}),k)\,B\mid L .
$$
结合 (2)(3)，得到 $u^2<\gcd(u,D)\gcd(u,k)Ld$。因 $kD<L$，对所有 $u=p^e\mid d$ 有 $u^2<L^2d$。当 $u=p$ 是素数时，更有
$$
                              p^2<Ld .                                    \tag{4}
$$
若 $p\nmid kD$，直接约去两项。若 $p\mid D$，则 $p<L$ 且 $p\le d$。若 $p\mid k$，则 $p\le k\le L$ 且由既有边界定理 $k<d$。见 [QuotientExclude](../LeanSmallProblems/Erdos677/QuotientExclude.lean)。特别地，任意固定 $k,r$，若 $p\ge Lr$ 是素数且 $d=rp$，全高度排除。证明并未使用质数间隔估计。

## 2. 两行为什么可以合并

假设 $d=r u v$，其中 $u,v$ 分别由 $y,w\in S$ 承载，不要求 $y\ne w$。将 (3) 相乘可得
$$
 d^2\mid Z E_y E_w,\qquad Z=r^2c(u)c(v).                                  \tag{5}
$$
这一步不要求 $u,v$ 互素。若互素，则 $c(u)c(v)\mid D L_{k-1}$，因此 $Z\le r^2 L^2$。问题变成研究只用两行的有理数 $t^2=E_yE_w/d^2$ 的分母，$t$ 取非负平方根。

下述定理可脱离承载方式使用。只需 $A P_k(n+d)=B P_k(n)$、$0<A<B$、$\gcd(A,B)=1$、$kB\mid L$、$d\ge k\ge2$。若对任意选定的两项 $y,w$ 有 $Z\ge1$ 且 $Z E_y E_w/d^2$ 是整数，则
$$
                      d\le k\,2^k L^{2k+2} Z^k .                          \tag{6}
$$
核心是 (5) 左边的幂恰好等于位置个数。于是当两行已经承载所有因子时，分母上界完全脱离未知间距。见 [QuotientTwo](../LeanSmallProblems/Erdos677/QuotientTwo.lean) 的 threshold。

## 3. 有理数上的非零整数

令 $h(T)=A(T+B)^k-B(T+A)^k$。将 $t^2$ 写成既约的 $X/Z_0$，$Z_0\le Z$。设
$$
 U=ABZ_0-X,\qquad V_a=a^2Z_0-X,\qquad
 T_0=2,\quad T_1=2U,\quad T_{j+2}=2U T_{j+1}-V_AV_B T_j .
$$
两数 $Z_0(t+B)(-t+A)$ 和 $Z_0(t+A)(-t+B)$ 的和为 $2U$，积为 $V_AV_B$，故其 $j$ 次幂之和是 $T_j$。于是
$$
 N=Z_0^k h(t)h(-t)=A^2 V_B^k+B^2 V_A^k-AB T_k\in\mathbb Z .
$$
[QuotientNorm](../LeanSmallProblems/Erdos677/QuotientNorm.lean) 和 [QuotientReal](../LeanSmallProblems/Erdos677/QuotientReal.lean) 证明 $N\ne0$。细节如下。

取任一素数 $\ell\mid B$，写 $b=v_\ell(B)>0$。由 $kB\mid L$ 得 $\ell^b\le k$。若相等，则 $\ell^{2b}\mid L$，与 $\ell^{2b}>k$ 冲突。因此 $2b\le2^b\le\ell^b<k$。

若 $N=0$，模 $\ell$ 第一项迫使 $\ell\mid X$，因为 $\ell\nmid A$。从而 $\ell\nmid Z_0$，$\ell\nmid V_A$，而 $\ell\mid V_B,U$。递推给出 $\ell^{\lceil j/2\rceil}\mid T_j$。于是第一项和第三项均被 $\ell^{2b+1}$ 整除，第二项的指数恰为 $2b$，矛盾。得到
$$
                          1\le Z^k |h(t)|\,|h(-t)|.                         \tag{7}
$$
证明只用整数递推，不依赖数域次数、不可约性或外部整点定理。

## 4. 一个端点区间控制全部位置对

令 $a=E_{n+1}/d,\ b=E_{n+k}/d$，由 (2) 得
$$
               0<a\le t\le b<L,\qquad d(b-a)=(k-1)D\le L.
$$
因为 $(y+d)/y$ 随 $y$ 递减，把全部因子与两个端点比值比较，得到
$$
 A(n+d+1)^k\ge B(n+1)^k,\qquad A(n+d+k)^k\le B(n+k)^k .
$$
又因 $E_y+Bd=D(y+d)$，$E_y+Ad=Dy$，所以 $h(a)\ge0$，$h(b)\le0$。无需确定实根的位置。对任意 $a\le t\le b$，
$$
 -B\big((t+A)^k-(a+A)^k\big)\le h(t)
 \le B\big((b+A)^k-(t+A)^k\big).
$$
两边分别使用一次端点符号和 $(T+B)^k$ 的单调性。由幂差公式及 $A\le B\le L$，
$$
 d|h(t)|\le L^2 k(2L)^{k-1},\qquad |h(-t)|\le2L^{k+1}.
$$
代入 (7) 即 (6)。见 [QuotientEnds](../LeanSmallProblems/Erdos677/QuotientEnds.lean) 与 [QuotientSpread](../LeanSmallProblems/Erdos677/QuotientSpread.lean)。

## 5. 量词、终止和剩余部分

[QuotientCover](../LeanSmallProblems/Erdos677/QuotientCover.lean) 把 (5)(6) 接起来。对 $d=r p^e q^f$，若 $p\ne q$，取两个素数幂各自的承载位置。若 $p=q$，合并成 $p^{e+f}$ 和一。两者都给出 (1)。在固定 $k,r$ 下，这涵盖任意两素数、任意指数、任何相对大小和任意高度。

[QuotientStop](../LeanSmallProblems/Erdos677/QuotientStop.lean) 的 variable_part 允许 $r$ 变化。若有一种表示满足 $r^{4k}\le d$，则由 (1) 平方并消去 $d$，沿用 [Strip](../LeanSmallProblems/Erdos677/Strip.lean) 的高度比较，
$$
 d\le C_k^2,\qquad 2n+d+k+1\le2Lkd\le2Lk C_k^2 .
$$
在这两个界之外，failure 保证[三项检验](erdos677-quotient.md)至少有一个右段位置失败。对固定 $k$，这个分支因此可终止。未声称已验完有限区间，也未声称常数适合实际枚举。

**方法的边界。** 给定 $k$，若一族正整数 $d$ 无界，可取 $d$ 为大致等大的三个互异素数之积。任意两素数幂之外的余因子 $r$ 至少是最小的那个素数，于是 $r^{4k}>d$，且 (1) 的右边可以远大于 $d$。这类间距只用于检验数值判据，未构造真实碰撞。若其中两个素数实际落在同一个位置，合数版本可能仍适用。

更一般地，令 $d=r\prod_{j=1}^s u_j$，$u_j$ 两两互素，由 $y_j$ 承载。逐行相乘给出
$$
 d^2\mid r^2\left(\prod_{j=1}^s c(u_j)\right)\prod_{j=1}^s E_{y_j},\qquad
 \prod_{j=1}^s c(u_j)\mid D L_{k-1}.
$$
这是 (3) 的纸笔推论。直接改用 $s$ 行几何平均时，为使 $\prod_j E_{y_j}/d^s$ 成为整数，现有保证给出的分母乘数多出 $d^{s-2}$。从三行开始就失去 (6) 所需的独立性。这个计算只说明逐行相乘提供的精度不足，并未证明剩余分母必然大。

## 6. 三个不同位置对低次合并的障碍

以下检验一种可能补救 §5 的办法。既然归一化次数二正好吸收间距的平方，能否用同一个二次式利用三行以上的位置？

写 $U=Dn-Ad$，则 $E_{n+i}=U+Di$。任取整数 $d\ne0$ 和 $U$，取三个不同的整数 $a_i$，每处有非零整数 $q_i\mid d$，且 $U\equiv a_i\bmod q_i$。考虑
$$
 F(U,d)=P(U)+d Q(U)+c d^2,\qquad
 P,Q\in\mathbb Z[T],\quad \deg P\le2,\quad \deg Q\le1.
$$
若每处都满足 $|P(a_i)|,|Q(a_i)|<|q_i|$，则
$$
                 d^2\mid F(U,d)\quad\Longleftrightarrow\quad P=Q=0 .
$$
理由是先模 $q_i$ 得 $q_i\mid P(a_i)$。三个值全为零使 $P$ 恒为零。约掉 $d$ 再对 $Q$ 使用同一推理。[QuotientRigidity](../LeanSmallProblems/Erdos677/QuotientRigidity.lean) 的 quadratic 和 all 已证明这个等价式和任意有限系数表版本。后者允许每个系数多项式单独选择比次数更多的受控位置，模数也可不同。

对原题可以取 $a_i=-Di$ 以及 $q_i=\gcd(d,E_{n+i})$。若一行承载 $p^e\mid d$，且 $p\nmid D L_{k-1}$，(3) 保证 $p^{2e}\mid E_{n+i}$，故这里的 $q_i$ 至少为 $p^e$。例如所有系数绝对值均不超过 $H$，$|a_i|\le kD<L$，只需三处模数均超过 $H(1+L+L^2)$。把许多位置的关系合并成这种小系数二次式，无法得到非平凡的整除。结论只约束上述表示和大小区间，不能排除较大系数、利用其他变量或依靠本题额外高阶关系的办法。$P=Q=0$ 是多项式恒等式，强于只在实际 $U$ 处取零。

### 所有次数的一个边界（纸笔）

如果合并式仅由同一个剩余类 $U\bmod d^2$ 的信息推出，可以把障碍推广到任意总次数 $h\ge1$，仍然只要求三个位置。设 $F(X,Y)\in\mathbb Z[X,Y]$ 总次数至多 $h$，系数绝对值不超过 $H$。取三个不同的整数 $a_i$，令 $R=\max(1,\max_i |a_i|)$。设每处有一个素数 $p_i$，写 $e_i=v_{p_i}(d)>0$，满足
$$
 p_i>\max\{h,(h+1)2^h H R^h\},\qquad U\equiv a_i\pmod {p_i^{2e_i}} .
$$
若对一切整数 $v$ 都有 $d^h\mid F(U+v d^2,d)$，则 $F(X,Y)=cY^h$。

证明用总次数归纳。对任一上述素数 $p$，把 $F(U+v d^2,d)$ 按 $v$ 展开。次数至多 $h$，前 $h+1$ 个整数处的值全被 $p^{he}$ 整除。求系数的 Vandermonde 行列式是 $p$ 的单位，故每个系数都被 $p^{he}$ 整除。记 $F^{[j]}_X$ 为取 $F(X+T,Y)$ 中 $T^j$ 的系数。于是 $2j<h$ 时
$$
 p^{(h-2j)e}\mid F^{[j]}_X(U,d),\qquad p\mid F^{[j]}_X(a_i,0).
$$
最后的整数绝对值至多 $(h+1)2^h HR^h$，所以等于零。故 $F(X,0)$ 在每个 $a_i$ 处重数至少 $\lceil h/2\rceil$。三个重数之和大于 $h$，只可能 $F(X,0)=0$。除去因子 $Y$，对剩余多项式以 $h-1$ 重复即可。次数为零时显然成立。

这里对整条剩余类的要求不可省略到证明外面。$h=2$ 时成立于一个 $U$ 就自动成立于其整类。$h>2$ 时本题在真实起点上的单个整除通常不蕴含这一条件。这个界限正好把两种路线分开。仅保留位置和模平方信息的有界系数构造在上述三行配置中遇到障碍。下一步可检验真实乘积关系能否额外固定 $U$ 在 $p^{2e}$ 以上的数位，尤其要研究三行共同的、对整个 $U\bmod d^2$ 类不恒成立的整除式。尚无统一构造。

本页 (1)–(7) 的关键不等式和连接步骤、§6 的二次式及逐系数定理已用 Lean 核验。§5 末尾的多行分析、§6 的原题代入说明和最后的任意次数三位置定理为纸笔推导。核验范围见[三项恢复末节](erdos677-quotient.md)。
