# Erdős 677 的成对整除、总积比和第二组解

2026-12-29。接[共同余因子与严格宽度，第 6 节](erdos677-slot.md)的相容性问题。设 $k=n+1$，原题要求对每个 $x\ge0,\ d=y-x\ge k\ge1$ 排除
$$
 \bigvee_{0\le i\le n}(x+1+i)=\bigvee_{0\le i\le n}(y+1+i).
$$
用 $\bigvee$ 记最小公倍数。以下研究一个候选能否同时满足所有位置的整除和一个总积等式。

**结论。** 在第 1 节的交叉整除规则下，给定真实早段和间距，只要通过原题的全表大小检验，上述方程组中所有严格递增的还原列都只能是早段本身。连允许删去哪些因子也有精确解。加入两侧最小公倍数相等这个条件后，原列是否可行仍是原题。第 6 节证明原窗口内的重排有平方高度门槛，并给出同阶佩尔族。第 5 节给出两族明确的障碍，其中第二族即使允许每个位置完全约分、比较列任意排列，也只能得到原列。它们都有缺项，不能否定原题。

[另文](erdos677-sync-limit.md)给出放开次序、允许完全约分时的显式阈值。阈值控制的是有**不同**解的输入。在原列上，所有位置的偏差同时为零。

## 1　同一位置删去多少，才能一起控制两侧

先取任意非空有限指标集 $S$ 和正整数 $Z_i,d$。写
$$
 T_i=(Z_i,d),\quad r_i=Z_i/T_i,\quad c_i=d/T_i,\quad s_i=r_i+c_i,
 \qquad f(z)=1+d/z,\quad P(z)=z(z+d).
$$
括号 $(u,v)$ 表示最大公因数。$s_i/r_i=f(Z_i)$ 已既约。这里允许 $d$ 大于 $\bigvee_i c_i$。再令
$$
 L=\bigvee_i T_i,\quad L_{-i}=\bigvee_{j\ne i}T_j,\quad
 g=d/L,\quad C_i=d/L_{-i},\quad u_i=L/L_{-i}.
$$
空最小公倍数为一。至少有两项时 $C_i=\gcd_{j\ne i}c_j$。$C_i=g u_i$，$u_i\mid T_i$。按每个素数取指数，$u_i$ 只取本位超过其他所有位置最高层的部分，故它们两两互素。

任给 $t_i\mid T_i$，从两项 $Z_i,Z_i+d$ 同时除去 $t_i$。本节称一组删因子满足交叉整除，或简称合法，如果
$$
             t_i T_j\mid d\quad(i\ne j).
$$
其全部解恰为
$$
             t_i\mid t_i^*:=\gcd(T_i,C_i) \qquad(i\in S).                 \tag{1}
$$
因为固定 $i$ 后交叉条件恰为 $t_i L_{-i}\mid d$。各项可独立选取。$t_i=u_i$ 总合法，$g=1$ 时它们同时取最大值。完全约分 $t_i=T_i$ 不一定合法。(1) 仅对指定规则给出最大值。

**对最小公倍数的作用。** 记 $M=\bigvee_i Z_i,\ N=\bigvee_i(Z_i+d)$，删后相应值为 $M',N'$。若合法，则
$$
            M'=\frac{M}{L}H,\qquad N'=\frac{N}{L}H,\qquad
            H=\bigvee_i(T_i/t_i).                                      \tag{2}
$$
证明如下。逐项有 $T_i/t_i\mid H$ 且 $H\mid d/t_i$，后者对其他位置用交叉整除，对本位用 $T_i\mid d$。于是 $(Z_i/t_i,H)=T_i/t_i$。固定 $H$ 时，$v\mapsto v/(v,H)$ 与有限最小公倍数交换，逐素数就是先取最大值再减固定量并截断到零。由 $(M,d)=(N,d)=L$ 得 $M'/H=\bigvee_i r_i=M/L$，对另一列同理。故 $M'=N'\iff M=N$。完全约分时 $H=1$，即使不合法也有这个结论，因为此时直接得到 $r_i,s_i$。

[SyncClear](../LeanSmallProblems/Erdos677/SyncClear.lean) 的 `maximum_iff`、[SyncFactors](../LeanSmallProblems/Erdos677/SyncFactors.lean) 的 `single`、`split`、`allowed` 以及 [SyncBalance](../LeanSmallProblems/Erdos677/SyncBalance.lean) 的 `formula`、`balance` 分别核验了 (1)、独有因子的可用性与 (2)。完全约分另见 [SlotBalance](../LeanSmallProblems/Erdos677/SlotBalance.lean)。

## 2　一次偏差必须由哪些位置补偿

给另一列正整数 $X_i$。约定两侧的**读数条件**为
$$
     Z_i/t_i\mid X_i,\qquad (Z_i+d)/t_i\mid X_i+d .                     \tag{3}
$$
它们等价于一条同余。两项之差都是 $X_i-Z_i$，故模数为
$$
       \operatorname{lcm}(Z_i/t_i,(Z_i+d)/t_i)=P(Z_i)/(T_i t_i).
$$
完全约分时就是上篇的 $r_i s_i$。令 $F_i=d|X_i-Z_i|/P(Z_i)$。于是对不同位置有
$$
 F_iF_j\in\frac{d^2}{(T_i t_i)(T_j t_j)}\mathbb Z_{\ge0}.                \tag{4}
$$
合法时系数为正整数。若 $X_i<Z_i$，就有 $0<F_i<1$，所以这样的位置至多一个。

**两点不等式。** 对 $0<A<U\le V<B$，设 $\alpha=U-A,\ \beta=B-V$。若 $f(A)f(B)\le f(U)f(V)$，则
$$
              4P(V)\alpha\beta\le P(A)P(B).                             \tag{5}
$$
先将假设以两种方式交叉相乘并约去 $d>0$，得
$$
 \alpha V(B+d)\le\beta A(U+d),\qquad
 \alpha B(V+d)\le\beta U(A+d).
$$
将第二式的 $U$ 换成较大的 $V$，加上 $(A+d)B(V+d)$，得到
$$
 (U+d)B(V+d)\le(A+d)(B(V+d)+\beta V)=(A+d)(P(B)-\beta^2).
$$
第一式乘 $B(V+d)$ 再用此界，给出
$\alpha P(V)P(B)\le\beta P(A)(P(B)-\beta^2)$。乘 $4\beta$ 并用
$4\beta^2(P(B)-\beta^2)\le P(B)^2$ 得 (5)。

把 $A,U,V,B$ 取为 $Z_i,X_i,X_j,Z_j$。若一对反向偏差能使 $f(Z_i)f(Z_j)\le f(X_i)f(X_j)$，则由 (3)–(5)
$$
                4P(X_j)\le (T_i t_i)(T_j t_j).                         \tag{6}
$$
这里尚未用合法性。合法时右侧至多为 $d^2$。这个比较不含长度或其他位置上的误差。

[SyncPair](../LeanSmallProblems/Erdos677/SyncPair.lean) 的 `bound`、`strict` 和 [SyncPrice](../LeanSmallProblems/Erdos677/SyncPrice.lean) 的 `grid`、`threshold` 用自然数核验了整除下界与实数比较所需的交叉乘积不等式。

## 3　真实区间上的全部解，及为什么还不闭合

令 $S=\{0,\ldots,n\}$，$X_i=x+1+i$，$Z$ 严格递增。假设 (1)、(3) 且
$$
                   d^2<4P(X_n).                                      \tag{7}
$$
如果存在 $Z_i<X_i$，则必有 $\prod f(Z_l)>\prod f(X_l)$。事实上 $Z_l-X_l$ 不降，而 $X_l<Z_l$ 至多发生一次，因此只可能在末位 $n$。若发生，把它与 $i$ 配对，(6) 和 (7) 排除补偿，其余位置均有 $f(Z_l)\ge f(X_l)$。若末位也不超出，直接用严格单调性即可。反过来，所有 $Z_i\ge X_i$ 时，只要有一处严格，乘积就严格较小。由此得到

$$
 \boxed{\quad
  \{(Z,t):\,Z\text{ 正且严格递增},\ (1),(3),\,
                         \prod f(Z_i)=\prod f(X_i)\}
    =\{X\}\times\prod_i\{t:t\mid t_i^*(X,d)\} .\quad}                  \tag{8}
$$

式中 $t_i^*(X,d)$ 表示把 (1) 中的 $Z$ 换为 $X$。这个结论不预设平衡。(7) 对原题的每个潜在反例自动成立。写
$$
 G=\gcd\left(\bigvee X_i,\bigvee(X_i+d)\right).
$$
相等时全表大小 $\prod_i(X_i+d)\le n!G$ 成立。只凭这个大小条件与 $d\ge k$，已有 [RationalHeight.ratio](../LeanSmallProblems/Erdos677/RationalHeight.lean) 给出 $X_n+d\le4X_n$，故 $d^2\le3X_n d<4P(X_n)$。没有排除任何低起点，也没要求固定长度。

**闭合性检查。** 全表大小加上 (8) 左侧存在一组删后平衡的解，恰好等价于原题碰撞。这是因为 (8) 强制 $Z=X$，而 (2) 把删后的平衡还原到原区间。去掉平衡时，原列在每个这样的输入上都通过。若真有碰撞，**所有**合法删法都会同时通过平衡。把同一列换模数、换删因子、重读总积，均不可能凭自身制造一个非零偏差。

[SyncTotal](../LeanSmallProblems/Erdos677/SyncTotal.lean) 的 `unique`、`gain`、`rigid` 与 [SyncFiber](../LeanSmallProblems/Erdos677/SyncFiber.lean) 的 `actual`、`classify`、`copy`、`criterion` 已核验上述结论。Lean 中 `row` 的参数取实际首项 $x+1$。

## 4　一个整数同时进入两个方向的估计

仍取一般的 $Z$，$k=|S|\ge2$。设 $\prod f(Z_i)=b/a$，这里 $a,b$ 是正整数，可不既约。令
$$
 E_i=bZ_i-a(Z_i+d)>0,\qquad
 N_{ij}=\frac{c_i}{C_j}\frac{c_j}{C_i}\quad(i\ne j).
$$
$E_i$ 正是因为每个其他因子都大于一。$N_{ij}$ 为正整数，因为 $C_i\mid c_j$。两种作用如下。

**共同总积给出的分母。** 由 $a\prod s_i=b\prod r_i$，对每个 $l\ne i$ 有 $s_l\equiv r_l\bmod C_i$，且 $(r_l,C_i)=1$。消去其余项得
$$
 C_i\mid b r_i-a s_i,\qquad T_i C_i\mid E_i.
$$
因此
$$
         (T_i C_i)(T_j C_j)N_{ij}=d^2,\qquad
                       d^2\mid N_{ij}E_iE_j.                         \tag{9}
$$
这里用不到两侧最小公倍数相等。原来借平衡得到的两处消去，实际只用一个总积。若 $Z_i=x+1+i,\ d\ge k,\ (a,b)=1,\ kb\mid L_k:=\operatorname{lcm}(1,\ldots,k)$，可直接代入已有的[两行合并](erdos677-two-carriers.md)得到
$$
                 d\le k\,2^k L_k^{2k+2}N_{ij}^{k}.                    \tag{10}
$$
真碰撞的既约总积满足这里的整除前提。不能把 (10) 中随输入变化的 $N_{ij}$ 当作只依赖 $k$ 的常数。

**偏差给出的倍数。** 对合法的删法，(4) 的步长恰为
$$
                N_{ij}(C_i/t_i)(C_j/t_j).
$$
特别地取 $t_i=u_i$，则 (6) 强迫 $4P(X_j)g^2N_{ij}\le d^2$。所以同一个 $N_{ij}$ 小时 (10) 有用，大时两处的非零偏差难以并存。缺口在于，(9) 对原列有效，偏差的严格下界却需要偏差先非零。

**任意约分的代价。** 去掉交叉整除，仅保留 $t_i\mid T_i$ 和 (3)。定义
$$
 Q_i=\frac{t_i}{\gcd(t_i,C_i)},\qquad
 Q_i\mid m\ \Longleftrightarrow\ \forall j\ne i,\ t_i T_j\mid dm.       \tag{11}
$$
等价式取其余位置的最小公倍数即得。每个 $\gcd(Z_i,Z_j)$ 都整除 $m$ 时，$t_iT_j=\gcd(t_i,T_j)\operatorname{lcm}(t_i,T_j)\mid md$，所以 $Q_i\mid m$。这包含两个常用情形。

* 对连续的 $Z$ 可取 $m=L_{k-1}$，因为各公因数都整除位置差。
* 对任意 $Z$ 可取 $m=\ell(Z)=\prod Z_i/\bigvee Z_i$，也可取 $m=\ell(Z+d)$ 来控制 $Q_i$。后一说法直接用 $\gcd(t_i,T_j)\mid\gcd(Z_i+d,Z_j+d)$，两处的公因数整除整列损耗可先合并这两处再逐项加入。

由 $t_i\mid C_i Q_i$，(3)、(9) 给出
$$
 Q_i\,\frac{E_i|Z_i-X_i|}{P(Z_i)}\in\mathbb Z,\qquad
 F_iF_j\in\frac{N_{ij}}{Q_iQ_j}\mathbb Z_{\ge0}.                       \tag{12}
$$
这里特意不把完全约分当成交叉整除。(12) 允许在 [显式阈值证明](erdos677-sync-limit.md) 中同时覆盖这两种情形。

[SyncRemainder](../LeanSmallProblems/Erdos677/SyncRemainder.lean) 的 `row`、`pair`、`limit`、`collision` 以及 [SyncPrice.dual](../LeanSmallProblems/Erdos677/SyncPrice.lean) 核验了 (9)、(10) 及反向不等式。[SyncDebt](../LeanSmallProblems/Erdos677/SyncDebt.lean) 的 `exact_iff`、`common`、`term`、`grid` 核验了 (11)、公因数倍数判据和 (12)。损耗与连续列的代入在这里是纸笔推论。

## 5　两组不能从平衡推出第二组解的例子

先不要求 $X$ 有序、等间隔或落在任何给定窗口。要求 $X$ 正、(3) 成立且 $\prod f(X_i)=\prod f(Z_i)$。若 $X\ne Z$，由 $f$ 严格递减必有一处 $X_j<Z_j$，也必有一处 $X_i>Z_i$。由单点模数得到
$$
         T_j t_j>Z_j+d .                                             \tag{13}
$$
反过来若 (13) 成立，取 $X_j=Z_j-P(Z_j)/(T_jt_j)$ 就得到一个正的较小读数。这仅解决单点，尚未满足总积。合法时将 $t$ 一起放到 (1) 的最大值，(13) 仍至多有一个可能位置，因为两处左端之积至多为 $d^2$。若各处 $T_i^2\le d$，连完全约分都不能降低任何一项，故必有 $X=Z$。

为说明正性与总积本身不总是迫使相等，一个直接的代数例子为 $d=3,\ Z=(2,3,4),\ t=(1,3,1),\ X=(12,1,4)$。读数模数为 $10,2,28$，前两项的 $f$ 乘积都是 $5$，末项未动。交叉整除成立。这里 $X$ 既非连续早段也未按原次序递增，$Z$ 两侧不平衡。

### A　镜像、共同平移和平衡同时成立，所有合法删法都被固定

沿用[缺项族](erdos677-join.md)的记号。取任意 $s\ge0$，
$$
 P=2^{4s+5},\quad d=2P-1,\quad I=[3,2P-3]\cap\mathbb Z,\quad G=L_{2P-2},
 \quad A=\{z\in I:d+z\mid G\},\quad S=A\cap(2P-A).
$$
本节大写 $P$ 是常数，$P(z)$ 仍表示上文的二次式。对 $S\subseteq U\subseteq A$，取 $Z$ 为 $U$ 的各元素。两侧最小公倍数都等于 $G$。$U=S$ 时还保留镜像。$S$ 包含 $I$ 的全部奇数和 $P$。

令 $v=2^{2s+3}$，则 $d=(v-1)(v+1)$，两因子互素且均至少为七。每个因子 $q=v\pm1$ 和 $3q$ 都是 $I$ 的奇数。删去任一位置，仍各有一处能提供相应的完整因子，所以 $L_{-i}=d$ 对每个 $i$ 成立。于是 $C_i=t_i^*=1$。所有合法删法都只能取 $t_i=1$，故 (3) 与总积等式只能给 $X=Z$。

### B　完全约分也不能得到第二组解

改取任意 $l\ge0,\ s=5l+1$，仍用上面的 $P,d,A,G$，令
$$
       U=\{z\in A:\gcd(z,d)^2\le d\}.
$$
这一族不要求保留镜像。我们证明
$$
          \bigvee U=\bigvee(d+U)=G.
$$
于是由 (13)，对所有 $t_i\mid T_i$，无论是否满足交叉整除，(3) 加总积相等的唯一正整数解都是 $X=Z$。

1. 对任意素数幂 $q$，$\gcd(q,d)\le v-1$。事实上 $v=2^{10l+5}$，$33\mid v+1$，因为 $2^5\equiv-1\bmod33$。$\gcd(q,d)$ 只能整除 $v-1,v+1$ 之一。在后者中只能是真因子，因为 $3$ 与 $11$ 不能同时整除一个素数幂。因此它的平方小于 $d$。给 $q$ 乘任意二的幂不改变这个公因数。
2. 早侧的每个奇素数幂 $q\le 2P-2$ 自身就能保留。最大二次幂 $P$ 也保留。故早侧最小公倍数是 $G$。
3. 晚侧对上述奇素数幂 $q$，不断翻倍到首次超过 $P$，如本来就超过则取自身。得到 $P<z\le2P-2$，因为不可能恰好到达 $P$。取 $x=2z-d$，这是 $I$ 的奇数，属于 $A$，且 $\gcd(x,d)=\gcd(q,d)$。故 $x\in U$，晚项 $2z$ 提供 $q$。最后 $x=P+1$ 提供 $3P$，因 $\gcd(P+1,d)\mid 3$ 也能保留。所有晚项按定义都整除 $G$。
4. 这里确有缺项，$d/3\in I$ 的公因数平方大于 $d$。另一方面，$|U|/|I|\to1$。按旧族的判据，$I\setminus A$ 的项数为相应区间的素数幂数，切比雪夫上界即给 $o(d)$。新增删除数至多为 $\sum_{m\mid d,\,m>\sqrt d}d/m\le\sqrt d\,\tau(d)=o(d)$。例如 $\tau(d)=O(d^{1/4})$ 可对大素数用 $e+1\le 2^e\le p^{e/4}$，有限个小素数分别吸收常数。因 $P$ 与 $d$ 互素，这里也有 $\bigvee c_i=d$。

[SyncHoles](../LeanSmallProblems/Erdos677/SyncHoles.lean) 的 `necessary`、`locked`、`full`、`model` 及 [SyncThin](../LeanSmallProblems/Erdos677/SyncThin.lean) 的 `rigid`、`lower`、`upper`、`broad`、`model` 核验了 (13) 的必要性与 A、B 两族的平衡和唯一性。核验沿用 [SpectrumHoles](../LeanSmallProblems/Erdos677/SpectrumHoles.lean)。单点反向取值、三位置例子和密度为纸笔。A、B 所证的前提不同，没有把镜像与任意约分的结论合在同一族上。这里也没有额外声称还满足完整区间的阶乘损耗或全表大小。

## 6　只在原窗口里重排，能否产生第二组解

再尝试一个绕开 (8) 次序要求的构造。固定正整数列 $Z$，允许 $X$ 的顺序任意，甚至重复。假设 (3)，每个 $t_i$ 可独立取 $T_i$ 的任意因子。令 $\delta_i=|Z_i-X_i|$。

**两处位移的严格下界。** 若 $Z_i\ne Z_j$，两处都改变，则
$$
               Z_i Z_j < |Z_i-Z_j|^2\delta_i\delta_j .               \tag{14}
$$
由单点模数和 $\delta_i>0$ 有 $d Z_i<P(Z_i)\le T_i^2\delta_i$。而 $T_i T_j\mid d|Z_i-Z_j|$，因为两者的最小公倍数整除 $d$，最大公因数整除 $|Z_i-Z_j|$。相乘后约去 $d^2$ 即得 (14)。

若 $Z$ 各项互异，宽度为 $W$，每个位移至多为 $R$，且 $\min Z_i\ge WR$，则总积比相等就强迫 $X=Z$。理由是不同解必然有一升一降，与 (14) 矛盾。特别地对整个窗口 $Z_i=x+1+i,\ 0\le i\le k-1$，
$$
         x+1\ge (k-1)^2,\qquad X_i\in [x+1,x+k]                       \tag{15}
$$
时，不能靠重排得到不同解。更具体地说，即使暂时不要总积相等，也至多有一个位置能在原窗口中单独读到别处。否则对这两个位置分别取不同于原项的读数，其余全取原项，便违反 (14)。这个结论不另需全表大小、平衡或任何间距上界。它只管固定 $Z$ 后如何安排比较列，和 (8) 中固定 $X$ 后求有序 $Z$ 的量词不同。

**平方量级不能普遍降低。** 在 (3)、总积和整段连续的范围内，存在任意大的宽度 $W$ 和首项 $z$ 满足
$$
           W^2/6\le z<W^2,\qquad d\ge W+1,
$$
使完全约分以后可直接交换两个端点，所有中间位置保持原样。

取任意大正整数 $a,b$ 满足 $b^2=2a^2+1,\ a\ge3$，例如从 $(12,17)$ 用 $(a,b)\mapsto(3a+2b,4a+3b)$ 递推。令
$$
        c=b-a,\quad e=2a-b,\quad W=2ab,\quad
        z=W e a,\quad d=W c e.
$$
$c\ge2,\ e\ge1$ 且 $cb=ea+1$。同一段首尾的读数为
$$
 \begin{array}{c|cc}
         &Z_i& Z_i+d\\ \hline
        i=0 & W e a & W e b\\
        i=W & W c b & W c(2a)
 \end{array}
$$
因此端点相差 $W$。约去公共倍数 $W e,W c$ 后，余下 $a,b,b,2a$ 都整除 $W$，所以把两端互换仍满足 (3)，再完全约分更成立。总积在置换下不变。由 $2b\le3a$ 可得 $W\le6ea$，故 $W^2\le6z$。上界也可直接应用 (15)。这证明幂次二在这些假设下不能换成更小的固定幂，常数是否最佳未定。没有在这个构造中同时验证最小公倍数相等，故它只检验上述重排思路。

[SyncShift](../LeanSmallProblems/Erdos677/SyncShift.lean) 的 `pair`、`fixed`、`interval` 核验了 (14)、一般位移与整窗结论。[SyncPell](../LeanSmallProblems/Erdos677/SyncPell.lean) 的 `pell`、`read`、`same`、`example_family` 核验了任意大宽度的整族构造，包含完全约分、正整数整窗、总积相等、端点改变和两个高度不等式。

## 7　复盘与核验

* **已经闭合的子问题。** (8) 对所有长度和高度统一分类，无须逐个调整删因子。任给 $Z$，(13) 在一次检查内决定什么位置能单独下降。[阈值定理](erdos677-sync-limit.md)把有非平凡比较列的输入限制在显式间距范围。它不保证范围内有解，也不为原题提供无条件的间距界。
* **不能单独闭合的推论。** 只凭平衡和几乎处处连续，不能保证存在另一组不同的读数。若只变换合法删因子，原列在每个真碰撞上必同时保留。不能把“任何另一组解都会导致矛盾”换成“必有另一组解”。本轮没有排除新的整批真实反例。
* **下一项检查。** 优先检验完整连续区间能否在所有偏差都是零时直接违反最高素数幂覆盖。对候选共同值 $G$，缺项族通过挑掉不能提供 $d+z\mid G$ 的位置实现平衡。真实连续列不能挑掉任何位置。应寻找直接从完整的早段推出某个晚项不整除早段最小公倍数、或反向出现缺层的原理。若改走第二组解路线，至少要先独立推出 (13)，并说明如何同时补偿总积。在 (15) 的高处更要解释为何比较值能跑到原窗口以外。尤其，平衡只保证每个最高素数幂能去**另一侧**找到提供者，各素数的提供者可以不同。(3) 却要求两项标签分别在原来的两侧读到同一新位置。不能用前者直接推出后者。
* **复用与分工。** 用户提出比较方法、检验充分性与闭合性。关于两个位置以外因子的研究交流启发了 (9)，本轮从总积直接重证并用于偏差。两行的显式界、反例的基础区间、消去整除和高度比较都复用仓库已证定理。查阅了项目、Mathlib、本地参考库和[677 文献重合记录](erdos677-literature.md)，未将形式化题库的原题陈述视为证明。这里不作首创性主张。推导、反例改造、Lean 实现与核验由 Codex 完成，未运行数值枚举。
* **机器核验。** 本文及附文共 16 个新模块，94 条引理和定理。逐条运行 `#print axioms`，93 条只使用 `propext`、`Classical.choice`、`Quot.sound`，1 条不依赖公理，均无 `sorryAx`。通过 `lmcp` 调用 Lean LSP MCP 的 `lean_diagnostic_messages`，所有新文件及汇总文件均返回成功、完整、无诊断。进程退出清理时出现 `Event loop is closed`，已核对返回条数与每项状态。独立 `lake build LeanSmallProblems.Erdos677.All` 通过，原题 [第 64 行](../LeanSmallProblems/Erdos677.lean#L64) 的 `sorry` 仍在。附文的完整定量估计仅为纸笔证明。
