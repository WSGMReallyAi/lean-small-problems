# Erdős 677 的自适应素数幂与尺度的局部恢复

本页给出纸笔证明，接[分母分段与相邻分数](erdos677-farey.md)。第 1 节直接找出在哪个素数幂上最小公倍数不同。第 2–5 节检验加权乘积等式，并在高层恢复尺度。某素数上的乘积同余失败，能推出全局不等，未必表示两个最小公倍数在这个素数上的指数不同。

取 $k\ge3$，$m\ge n+k,\ n\ge0$，写 $P_u=\prod_{i=1}^k(u+i)$ 与 $M_u=\operatorname{lcm}_{1\le i\le k}(u+i)$。真实系数 $A:B$ 为 $(P_n/M_n):(P_m/M_m)$ 的最简正整数比。令

$$
x=2m+k+1=pg,\quad y=2n+k+1=qg,\quad
g=\gcd(x,y),\quad p>q,\quad\gcd(p,q)=1 .
$$

从候选方向反推时，先固定 $k,A,B,p,q$，唯有正整数 $g$ 可变。真解应有 $M_m=M_n$，从而 $AP_m=BP_n$，且 $1<p/q<\xi=(B/A)^{1/k}$。最后一个严格不等式可由非零偏移配对项 $(x^2-\tau^2)/(y^2-\tau^2)>x^2/y^2$ 直接得到。以下 $\lambda$ 表示素数，$\nu_\lambda$ 表示赋值，$\|z\|_M=\min_{b\in\mathbb Z}|z-bM|$ 表示到最近倍数的距离。

## 1. 由比例分子和分母直接找分歧

### 任意两段与任意锚点

先允许任意两组正整数 $tp+S$ 和 $tq+U$，其中 $t,p,q$ 为正整数，$\gcd(p,q)=1$，$S,U$ 为含 $0$ 的有限整数集。任选一组 Bézout 系数 $qc-pd=1$。

设 $\lambda^a\parallel p$，$a>0$，$r=\nu_\lambda(t)$，$M=\lambda^{a+r}$。右组锚点 $tp$ 是 $M$ 的倍数。左组有成员承载 $M$ 当且仅当

$$
\exists b\in U,\quad t+cb\equiv0\pmod M . \tag{1}
$$

因为 $c(tq+b)=t+pdt+cb$，且 $\lambda\nmid c$。同理对 $\lambda^a\parallel q$，$tq$ 的这个素数幂出现在右组，当且仅当有 $b\in S$ 使 $t-db\equiv0\bmod M$，使用 $d(tp+b)=qct-t+db$ 和 $\lambda\nmid d$。这些式子允许 $p,q$ 来自任一对实际成员，故可对任意长度和位置使用。若两组最小公倍数相等，则所有这些必要条件须在同一对起点上同时成立。

### 奇数长度的真实中心

设 $k=2h+1$，取 $t=g/2$，则两个中心为 $tp,tq$，$S=U=[-h,h]\cap\mathbb Z$。若为[候选表](erdos677-farey.md)的编号零，$p/q$ 为左端点，可直接用同一张表的右端点 $c/d$。任意其他编号同样可用扩展欧几里得算法给出的 $c,d$。

令 $b_\lambda=c$ 当 $\lambda\mid p$，$b_\lambda=d$ 当 $\lambda\mid q$。对 $\lambda^a\parallel pq,\ a>0$，$r=\nu_\lambda(t)$，令 $t'=t/\lambda^r,\ h'=\lfloor h/\lambda^r\rfloor$。承载 $M=\lambda^{a+r}$ 的准确条件为

$$
\boxed{\quad \|j t'\|_{\lambda^a}\le h'\,\|j b_\lambda\|_{\lambda^a}\quad
    \text{对每个整数 }j .\quad} \tag{2}
$$

由 (1) 或其对称式，偏移必须是 $\lambda^r$ 的倍数，除去该因子后由距离的次可加性得必要性。反向 $\lambda\mid p$ 时取 $j=q$，此时 $qc\equiv1\bmod\lambda^a$，得到 $\|qt'\|_{\lambda^a}\le h'$，即所需成员存在。$\lambda\mid q$ 时取 $j=p$，用 $pd\equiv-1\bmod\lambda^a$。特别地，$\lambda^r>h$ 时 $h'=0$，这次承载不可能发生。对 $M>h$，拥有这个中心的区间内，其他成员都不是 $M$ 的倍数。若要求两边在该素数的最大指数恰好相同，还须对侧没有 $\lambda M$ 的倍数。记 $s=q$ 当 $\lambda\mid p$，$s=p$ 当 $\lambda\mid q$，则精确条件是

$$
\|s t'\|_{\lambda^a}\le h'<\|s t'\|_{\lambda^{a+1}} .
$$

**给定尺度范围时的整段否决。** 若 $t_0\le t\le t_1$，可直接用未约分版本 $\|jt\|_M\le h\|j b_\lambda\|_M$。即使 $r$ 未知，用 $M_0=\lambda^a$ 代替 $M$ 的弱化条件仍是必要的。找到任意整数 $j>0$ 满足

$$
h\|j b_\lambda\|_{M_0}<j t_0\le j t_1<M_0-h\|j b_\lambda\|_{M_0}
$$

便能排除整个区间。这里对每个尺度都有同一个具体的素数幂 $M_0$ 在两边的出现情况不同。允许 $b_\lambda$ 改为任意 Bézout 解不会改变模 $M_0$ 的判定。

### 多个素数共用一个尺度

对任意选定的有限素数集 $\Lambda\subseteq\{\lambda:\lambda\mid pq\}$，记 $M_\lambda=\lambda^{\nu_\lambda(pq)}$，任选整数 $j_\lambda$。若全部中心幂的承载成立，按 (1) 逐素数选偏移，乘 $j_\lambda/M_\lambda$ 后相加，得到

$$
\left\|t\sum_{\lambda\in\Lambda}\frac{j_\lambda}{M_\lambda}\right\|_1
\le h\sum_{\lambda\in\Lambda}
 \frac{\|j_\lambda b_\lambda\|_{M_\lambda}}{M_\lambda}=:E .
$$

若 $\theta\in[0,1)$ 为左边系数和的小数部分，$E<t_0\theta\le t_1\theta<1-E$，便同时排除区间内所有尺度。具体失败的素数可随尺度变化，但一定在 $\Lambda$ 内。尚未证明上述可提前排除整段的权重总存在。

## 2. 所有长度的共同尺度与任意阶数

写 $h=\lfloor k/2\rfloor,\ \epsilon=k\bmod2$，令

$$
\begin{aligned}
\tau_i&=k+1-2i\quad(1\le i\le h),&
L&=\operatorname{lcm}_i\tau_i,& c_i&=L/\tau_i,\\
d_0&=\gcd(g,L),&w&=g/d_0,&v&=L/d_0,\qquad N=w^2,\\
F&=A p^\epsilon,&G&=B q^\epsilon,&D&=G-F>0,\qquad P=p^2-q^2>0.
\end{aligned}
$$

本页 $L$ 就是前篇的 $L_*$。$D>0$ 来自 $1<p/q<\xi<B/A$。定义整数多项式和整数序列

$$
\Phi(Z)=\prod_{i=1}^h(1-c_i^2 Z)=\sum_{j=0}^h(-1)^j H_j Z^j,\qquad H=H_1=\sum_i c_i^2 .
$$

对 $j>h$ 令 $H_j=0$。配对并消去相同因子，乘积等式等价于

$$
F\Phi(p^2 z)=G\Phi(q^2 z),\qquad z=(g/L)^2=N/v^2. \tag{3}
$$

任取 $\lambda\mid w$，令 $a=\nu_\lambda(w)>0$。此时 $\nu_\lambda(z)=2a$，$\Phi(q^2z)$ 为 $\lambda$ 进单位。对真实碰撞，$F,G$ 也都是单位。偶长时 (3) 直接给 $\nu_\lambda(A)=\nu_\lambda(B)$，由互素性均为零。奇长时 $L=2\operatorname{lcm}(1,\ldots,h)$，因而 $\nu_\lambda(t)>\lfloor\log_\lambda h\rfloor$。由 (2) 或两边均以中心独占该素数的高层可知 $\lambda\nmid pq$。再用 (3) 和 $\gcd(A,B)=1$ 得 $\lambda\nmid AB$。此处奇长用到了真实中心幂的承载。若对一般加权乘积等式没有这一假设，应另行要求 $F,G$ 为单位才使用第 3–5 节的赋值和恢复结论。

令

$$
 S_j=\frac{p^{2j}-q^{2j}}P=\sum_{i=0}^{j-1}p^{2i}q^{2(j-1-i)},\qquad
 C_j=(-1)^jH_j S_j-\sum_{\ell=1}^{j-1}(-1)^\ell H_\ell q^{2\ell}C_{j-\ell}.
$$

直接比较形式幂级数系数，得到

$$
 f(Z):=\frac{\Phi(p^2Z)-\Phi(q^2Z)}{P\Phi(q^2Z)}
 =\sum_{j\ge1} C_j Z^j,\quad C_1=-H,\quad C_2=H_2(p^2+q^2)-H^2q^2 .
$$

所有 $C_j$ 均为整数。级数在各 $\lambda\mid w$ 的 $\lambda$ 进拓扑收敛，使用它无须 $z$ 的实绝对值小于 $1$。由 (3) 有 $D=FP f(z)$。故任意正整数 $b$ 和任何正因子 $T\mid P$，只要 $T$ 的全部素因子都整除 $w$，就有

$$
\boxed{\quad NT\mid D,\qquad
 v^{2b}\frac{D}{NT}\equiv
 F\frac PT \sum_{j=1}^b C_j N^{j-1}v^{2(b-j)}
 \pmod{N^b}.\quad} \tag{4}
$$

事实上在每个 $\lambda\mid w$ 处，$D$ 的赋值至少为 $2a+\nu_\lambda(P)$。截掉 $j>b$ 的项后除以 $NT$，余项赋值仍至少为 $2ab$。合并这些素数幂即得。$w=1$ 时 $T=1$ 且同余自动成立。第一阶给 $v^2D/(NT)\equiv-F(P/T)H\bmod N$，保留了尺度整除后的系数。[RayDigit](../LeanSmallProblems/Erdos677/RayDigit.lean) 的 product_lift 和 square_power 对应第一阶在模 $N^2T$ 下尚未约去 $NT$ 的形式。对给定正整数尺度 $g$ 且 $w>1$，(4) 取 $T=1$ 对所有 $b$ 成立也能反推 (3)，因为 $D-FP f(z)$ 是一个在任一 $\lambda\mid w$ 处具有任意高精度零剩余的有理数，此时分母 $\Phi(q^2 z)$ 为单位。这里没有声称每一阶各取一个不同尺度能推出公共整数解。

## 3. 高层指数与尺度的局部充要判据

记 $e=\nu_\lambda(H)$。对每个 $\lambda\mid w$，都必须有

$$
\nu_\lambda(D)\ \ge\ \nu_\lambda(P)+2a+\min(e,2a). \tag{5}
$$

若 $2a>e$ 则等号成立。因为 $-Hz$ 赋值为 $e+2a$，所有后项赋值至少为 $4a$。这也给出两个仅用指定方向和系数就能算出右边的尺度预算。

* 两种奇偶下都有 $w^2\mid D/\gcd(D,P)$。
* 若 $k$ 奇，$w^2\mid D/\gcd(D,B^2-A^2)$。事实上 $q(B\pm A)=D+A(p\pm q)$，而 $\nu_\lambda(D)>\nu_\lambda(P)$ 且 $\lambda\nmid Aq$，故 $\nu_\lambda(B\pm A)=\nu_\lambda(p\pm q)$。

以下把 $a\ge1$ 当作待指定值，$\lambda\nmid FG$，若 $\lambda=2$ 则只考虑奇长。偶长两中心均为奇数，自有 $2\nmid w$。所谓局部解，只要求在 $\mathbb Z_\lambda$ 中存在 $\gamma$，使得 $z=\gamma^2$ 满足 (3)，且 $\nu_\lambda(\gamma)=a$。全局有解时对应 $\gamma=g/L$。记

$$
\delta=\frac{D}{FPH}.
$$

**高层判据。** 若 $2a>e$，存在局部解当且仅当满足以下两项。

1. $\nu_\lambda(\delta)=2a$。
2. 对奇素数，$-\delta/\lambda^{2a}$ 是模 $\lambda$ 的非零平方。对 $\lambda=2$，$-\delta/2^{2a}$ 在 $a=1$ 时模 $8$ 为 $5$，在 $a\ge2$ 时模 $8$ 为 $1$。

因此每个给定素数至多有一个高层指数。只要该指数可行，平方尺度 $z$ 在 $\lambda^{2a}\mathbb Z_\lambda$ 内唯一。

**证明。** 在球 $\lambda^{2a}\mathbb Z_\lambda$ 中写

$$
 f(Z)/H=-Z+R(Z),\qquad R(Z)=\sum_{j\ge2}(C_j/H)Z^j .
$$

对球内 $Z,Z'$，有 $\nu_\lambda(R(Z)-R(Z'))\ge \nu_\lambda(Z-Z')+2a-e$，因为 $Z^j-Z'^j$ 提出差后还含至少一个球内因子。于是 $Z\mapsto-\delta+R(Z)$ 在第一项条件下是球内严格压缩，从 $0$ 迭代便得到唯一的不动点 $z$。其赋值为 $2a$，且 $z\equiv-\delta\bmod\lambda^{4a-e}$。反向赋值条件由 (5) 的严格主项情形得到。奇素数下，$z/\lambda^{2a}$ 与 $-\delta/\lambda^{2a}$ 模 $\lambda$ 一致，单位是平方当且仅当它模 $\lambda$ 是平方。

若 $\lambda=2$，则 $L=2\operatorname{lcm}(1,\ldots,h)$，$1,\ldots,h$ 中只有最大的 $2$ 的幂拥有最高的 $2$ 进赋值。故恰有一个 $c_i$ 为奇数，$H$ 为奇数，$e=0$。又 $p,q$ 皆奇，$C_2$ 为奇数。令 $u=z/2^{2a}$，展开至二阶得到

$$
-\delta/2^{2a}\equiv u-(C_2/H)\,2^{2a}u^2\pmod8 .
$$

单位 $u$ 是 $2$ 进平方当且仅当 $u\equiv1\bmod8$。$a=1$ 时修正项为 $4\bmod8$，$a\ge2$ 时为零。两种单位平方条件的充分性均可直接由 Hensel 引理作用于 $X^2-u$ 得到。证毕。

## 4. 低层例外的有限判据

剩下的 $a>0,\ 2a\le e$ 要求 $\lambda^2\mid H$，由 (5) 又有 $4a\le\nu_\lambda(D)-\nu_\lambda(P)$。不假定首项不发生抵消。固定这样的 $\lambda,a$，构造

$$
J(X)=F\Phi(p^2\lambda^{2a}X^2)-G\Phi(q^2\lambda^{2a}X^2).
$$

局部解等价于 $J$ 有 $\lambda$ 进单位根。$J(0)=-D\ne0$。若 $J$ 是常数则无解。否则在 $\mathbb Q[X]$ 中取 $J/\gcd(J,J')$，清分母并除去系数的公因数，所得整数多项式记作 $J_0$。它与 $J$ 在 $\mathbb Q_\lambda$ 中有相同的根。置

$$
b=\nu_\lambda\big(\operatorname{Res}(J_0,J_0')\big).
$$

由于去掉了重因子，结式非零。存在局部解当且仅当模 $\lambda^{2b+1}$ 存在单位 $u$ 使 $J_0(u)\equiv0$。必要性由约化得到。充分性由整数多项式的结式等式 $V J_0+W J_0'=\operatorname{Res}(J_0,J_0')$ 给 $\nu_\lambda(J_0'(u))\le b$，强 Hensel 引理保证提升为同余于 $u\bmod\lambda$ 的根。精度取决于具体输入，本节没有声称这项检验在大参数上快速。

## 5. 从局部尺度恢复全局候选

上面各素数的局部解不能自由拼接。这里给出一个把全局候选拆成低层与若干单点的界。首先可用 $L_0=L$。若使用真实周期系数，记 $L_k=\operatorname{lcm}(1,\ldots,k)$。由 $g\mid(1+\epsilon)(m-n)$ 及 [RayBudget.budget_share](../LeanSmallProblems/Erdos677/RayBudget.lean)，有 $AB d_0\mid(1+\epsilon)L_k$，因此还可改取

$$
 L_0=\gcd\left(L,\frac{(1+\epsilon)L_k}{AB}\right).
$$

两种选法都有 $d_0\mid L_0\mid L$。这一缩减只影响上界中的 $L_0$，归一化 $z=(g/L)^2$ 和 $H$ 的定义始终使用原先的 $L$。对正整数 $d$ 定义

$$
\operatorname{root}_j(d)=\prod_{\lambda\mid d}
 \lambda^{\lfloor\nu_\lambda(d)/j\rfloor},\qquad
D_0=D/\gcd(D,FP),\qquad
U_0=\gcd\big(\operatorname{root}_2(H),\operatorname{root}_4(D_0)\big).
$$

$\operatorname{root}_j(d)$ 是满足 $v^j\mid d$ 的最大正整数 $v$。这里用 [RayBudget.budget_content_dvd](../LeanSmallProblems/Erdos677/RayBudget.lean) 的 $w^2\mid D_0$。在实际的 $\lambda\mid w$ 上，$F$ 为单位，故把 $F$ 纳入公因数不改变这些素数上的赋值。若 $w$ 的每个素因子都属于第 4 节的例外情形，则由 (5) 得 $w\mid U_0$，故 $g\mid L_0 U_0$。特别地 $g^2>L_0^2H$ 强迫至少有一个高层素数。更精确地，$g\nmid L_0 U_0$ 已经足够。当 $\gcd(H,D_0)$ 无平方因子时，$U_0=1$。

对每个可能的高层素数 $\lambda$，只需以 $\lambda^2\mid D_0$ 的素数为起始范围。剔除 $\lambda\mid FG$ 以及偶长的 $2$，再应用第 3 节的充要判据。对通过的素数，记 $a_\lambda=\nu_\lambda(\delta)/2$，取整数 $s_\lambda$ 满足

$$
\lambda^{s_\lambda}>L_0^2D_0 .
$$

计算第 3 节的唯一平方尺度 $z_\lambda$ 至模 $\lambda^{s_\lambda}$，取 $R_\lambda$ 为 $L^2 z_\lambda$ 模 $\lambda^{s_\lambda}$ 的最小非负整数代表。这里可以直接用 $R(Z)=Z+f(Z)/H$ 的有理式迭代。从 $0$ 起步，第 $j$ 次迭代的误差赋值至少为 $2a_\lambda+j(2a_\lambda-e)$。这个估计保证有限步足够，无需选择 $\lambda$ 进平方根的符号。

**全局必要条件。** 每个碰撞尺度都满足

$$
\boxed{\quad g\mid L_0 U_0\quad\text{或}\quad
            g^2=R_\lambda\text{ 对某个通过的高层素数 }\lambda .\quad} \tag{6}
$$

事实上 $w^2\mid D_0$ 给 $g^2\le L_0^2D_0$。若 $w$ 中有实际高层素数，则 $(g/L)^2$ 在相应的球中，必等于 $z_\lambda$。故 $g^2$ 与 $R_\lambda$ 同余，且均在 $[0,\lambda^{s_\lambda})$，只能相等。任何两个实际高层素数都必须给出同一恢复值。可以先舍去非正、非平方、超过 $L_0^2D_0$ 或 $\nu_\lambda(R_\lambda)\ne2(a_\lambda+\nu_\lambda(L))$ 的结果。两个恢复值不同，只能排除这两个高层素数同时出现，不能由此断言某个素数必须出现。

把剩下的高层素数按 $R_\lambda$ 分组。记 $\mathcal G$ 为这些组，额外允许空组。对任意真解都有

$$
g^2\le U^2:=\min\left\{L_0^2D_0,\quad
L_0^2 U_0^2\max_{\mathcal S\in\mathcal G}
           \prod_{\lambda\in\mathcal S}\lambda^{2a_\lambda}\right\}.
$$

因为 $w$ 中的低层部分整除 $U_0$，高层部分只能来自同一组。可用 $U$ 取代旧尺度上界。例如由 [RayLower.raw_lower](../LeanSmallProblems/Erdos677/RayLower.lean) 必须有

$$
(k^2-1)(B-A)<3kB\,q(\xi q-p)\,U^2 .
$$

该式失败就排除给定比例的全部高度。奇长时 $t=g/2\le U/2$，又 $t(p-q)=m-n\ge k$，给第 1 节的区间判据两端。以上都无需假设分母所在的区间或候选编号。

## 6. 对照与局限

* [Danesh 与 Bianchetti 原文](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf)第 8.1–8.2 节命题 25、定理 26 已给奇偶中心公因数的整除和完整的平方尺度多项式。该文奇长中心为本页的 $x/2,y/2$。本库 [RayReduced](../LeanSmallProblems/Erdos677/RayReduced.lean) 把偏移的乘积约化为最小公倍数。[两侧联合窗口](erdos677-band-conic.md)的 $q_dq_X$ 已保留 (4) 所用的部分额外因子。这里着重研究提出 $P$ 后每一阶剩余、局部可逆性和跨素数恢复约束。没有据此作首创性判断。
* 第 4 节使用的通用工具在 Mathlib 中可查 [hensels_lemma](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Padics/Hensel.html) 和 [Polynomial.exists_mul_add_mul_eq_C_resultant](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Resultant/Basic.html)。本页的局部充要判据与恢复算法为纸笔推导，没有执行枚举。
* 高层恢复提供了独立的算术限制。给定全部比例和系数后，[RayInvert](../LeanSmallProblems/Erdos677/RayInvert.lean) 已由单调性给出一组全高度反解。尚未排除同一整数同时通过实数反解、尺度的全部局部检验及中心项的素数幂承载。尚未推出原猜想。
