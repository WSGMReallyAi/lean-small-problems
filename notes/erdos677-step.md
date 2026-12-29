# Erdős 677 的单侧连续构造与首次恢复

2026-12-29。承接[补足链和共同多项式](erdos677-pay.md)第 6、7 节。用户提出，比较实际比例与因子分配两条路线时，应当先检验统一排除机制。这次固定一侧为真实连续区间，区分三个问题。

* 哪些列因子能被同一段连续整数逐项整除，且精确恢复整张交叉公因数表？
* 恢复连续性要付出多大的倍数？在允许总整数变化时，哪些倍数能同时出现？
* 任意指定有限精度、保留所有公因数和一整侧的连续性后，能否强迫另一侧也在规定高度内连续？

**结论。** 前两个问题有精确判据。第三问有反例族，连最低可能的一个约分分子都能保留。但这些构造依赖沿等差数列移动早段。任何真实反例的两段起点在删去整条主对角线后仍被迫落在第一个周期中，因而这份自由对真实反例消失。以下给出一个只涉及第一次恢复的等价目标。尚未排尽这个目标中的反例。

本文用 $k\ge2,\ n=k-1$，早段 $X_i=x+i$，$1\le i\le k$，$x\ge0$，$A=M_x=\operatorname{lcm}_i X_i$。$V_i$ 是正整数列，$G=\operatorname{lcm}_i V_i$。尝试用连续的 $Z_i=z+i$ 恢复各列，$z\ge0$，要求 $V_i\mid Z_i$，记 $b_i=Z_i/V_i$。$L=L_k=\operatorname{lcm}(1,\ldots,k)$。前几节允许 $G$ 变化。固定早段的模型中 $G=A$。讨论两段实际区间的大小界时，另用 $G_{\cap}=\gcd(M_x,M_z)$。两处的 $G$ 在恢复整个早段时相同。

## 1　只有一个起点类可以恢复整表

对任意有限的非负整数指标集 $S$ 和正整数列 $V$，令 $G=\operatorname{lcm}_{i\in S}V_i$。有
$$
 \exists z\ge0,\quad V_j=\gcd(G,z+j)\quad(j\in S)
 \iff
 \forall i,j\in S,\ \forall d\mid V_i,\quad
 d\mid V_j\ \Longleftrightarrow\ i\equiv j\pmod d.                 \tag{1}
$$
右侧的内层等价对每个三元组单独要求。等价地，$\gcd(V_i,V_j)=\gcd(V_i,|i-j|)$ 对每个有序对成立。

必要性来自同一个起点。反向先用 $\gcd(V_i,V_j)\mid i-j$ 和非互素中国剩余定理解 $z\equiv-i\bmod V_i$。解恰为模 $G$ 的一个类。若 $p^a\mid G,z+j$，则取 $p^a\mid V_i$ 的承载位置 $i$。有 $i\equiv j\bmod p^a$，由 (1) 得 $p^a\mid V_j$。所以每个解都精确恢复 $V$。这也给出只要求整除和要求精确的区别。前者只用内层等价从左到右的方向。

若 $A=G$，每个 $X_i$ 整除 $G$，故任意解都满足
$$
 \gcd(X_i,Z_j)=\gcd(X_i,V_j) \qquad (i,j\in [k]).
$$
早段根本不用移动。此处保持的是每个格子的完整公因数。$M_z$ 仍可多出新因子。

## 2　一次恢复需要多少倍数

### 2.1　整除模型的精确常数

假设 $V_1<\cdots<V_k<2V_1$，$Z_i=b_i V_i$ 连续。设 $B\ge n$ 是整数，$B(V_k-V_1)\le nV_1$。有以下二择一。

1. $b_i=1$ 对所有 $i$ 成立。
2. $b_1>\cdots>b_k\ge B+1$，特别地
$$
 b_i\ge B+1+k-i,\qquad
 \prod_i Z_i\ \ge\ \frac{(B+k)!}{B!}\prod_i V_i.                    \tag{2}
$$

若 $b_1=1$，则 $V_i\ge V_1+i-1=Z_i$，整除给出全等。否则 $Z_1\ge2V_1$，所有 $b_i\ge2$。若 $b_i\le b_{i+1}$，则 $Z_{i+1}-Z_i\ge b_{i+1}\ge2$，矛盾。于是
$$
 b_k(V_k-V_1)=(b_1-b_k)V_1+n\ge n(V_1+1)>nV_1 .
$$
这就强迫 $b_k>B$。取 $B=n$，连续首项至少为 $(2k-1)V_1$。取 $B=\lfloor n V_1/(V_k-V_1)\rfloor$ 可以直接使用实际宽度。仅用 $b_k\ge2$ 得到的 $(k+1)!$ 乘积代价已足以超过 $(k-1)!G$，因 $G\le\prod V_i$。

**同时取等的构造（纸笔）。** 只要求逐项整除。令 $b_i=B+1+k-i$，取 $N$ 为这些数的任意充分大的公倍数，令 $V_i=N/b_i-1$。于是 $Z_i=N-b_i$ 正好连续。$V_k/V_1$ 趋于 $(B+k)/(B+1)<1+n/B$，故宽度条件最终成立。所有下界都同时取等。若要求完整的公因数读数，这组相邻倍数可能不允许同时出现。

### 2.2　精确读数的全部取值

要求 $V_i=\gcd(G,Z_i)$，并保留低层，即 $L\mid G$。后一个要求等价于所有 $d\le k$ 在 $Z_i$ 上的整除都保留到 $V_i$，因为长 $k$ 的区间命中每个这样的 $d$。

**联合取值定理。** 固定 $k$ 和正整数向量 $b$，允许 $G$ 变化。存在任意高的精确恢复且保留低层，当且仅当各 $b_i$ 两两互素。进一步，给定 $1<\lambda\le2$，排除 $b\equiv 1$ 后，还要求 $V_1<\cdots<V_k<\lambda V_1$ 的充要条件是
$$
 \gcd(b_i,b_j)=1\ (i\ne j),\qquad
 b_1>\cdots>b_k,\qquad b_1<\lambda b_k .                          \tag{3}
$$
Lean 的宽度参数为正有理数，纸笔论证对实数同样成立。

必要性方面，$\gcd(Z_i,Z_j)\mid j-i$ 对 $i<j$ 成立，故它整除 $G$。两项约去各自与 $G$ 的公因数后互素。再用 §2.1 的严格递减及 $b_1/b_k=(V_k/V_1)(Z_1/Z_k)$。充分性方面，让 $b_i^{k+1}\mid Z_i$，互素保证中国剩余定理可同时实现，且起点任意高。令 $V_i=Z_i/b_i$。每个 $d\le k$ 若整除 $Z_i$ 也整除 $V_i$。确实，对 $p^a\mid d$，若 $p\nmid b_i$ 可直接约去，否则 $a\le k$ 且 $b_i^k\mid V_i$。此时 $\gcd(V_j,Z_i)\mid V_i$ 对所有 $j$ 成立，取最小公倍数即为精确读数。递减的 $b_i$ 给出递增的 $V_i$，而 $V_k/V_1\to b_1/b_k$，严格余量保证最终满足宽度限制。

**极值推论（纸笔，使用素数定理）。** 取 $C_k(\lambda)$ 为 (3) 中最小的 $b_1$。这就是在 $(D/\lambda,D]$ 中能放下 $k$ 个两两互素整数时最小的正整数 $D$。对固定 $\lambda$，
$$
 C_k(\lambda)\sim \frac{\lambda}{\lambda-1}\,k\log k .
$$
区间内全部素数给出下界计数。任何两两互素的选择中，合数各占用一个不同的至多 $\sqrt D$ 的素因子，至多增加 $\pi(\sqrt D)$ 项。由素数定理两界都渐近于 $(1-1/\lambda)D/\log D$。对任意固定 $\epsilon>0$，上取 $(1+\epsilon)k\log k/(1-1/\lambda)$ 得到存在性，下界直接用最小 $D$ 上的计数及 $D\ge k$。此论证无需区间容量关于 $D$ 单调。$\lambda$ 随 $k$ 趋于 1 时未给出一致渐近。

### 2.3　给原题的无损等价

对每个 $k\ge2,x\ge0$，存在原题反例且早段起点为 $x$，当且仅当存在一组满足
$$
 \begin{gathered}
 x+k<V_1<\cdots<V_k<2V_1,\quad \operatorname{lcm}V_i=A,\\
 V_i\mid z+i\quad(1\le i\le k),\qquad z+1<(2k-1)V_1                \tag{4}
 \end{gathered}
$$
的整数 $V_i,z\ge0$。正向直接取晚段。反向由 (2) 必须全为单位倍数。甚至 (1) 和精确读数都不必预先检查。只求整除时，若有解，最小非负代表的高度最低。因此 (4) 可只看一个代表。

(4) 给出一个统一的高度跳跃。若要用这条路线直接证明原题，需要对固定 $A=M_x$ 的所有相容有序分配，证明最早的 $z$ 总满足 $z+1\ge(2k-1)V_1$。§2.2 给出了非单位分支的下界，不能用它预设这一步。

## 3　两条独立的全高度检验

### 3.1　只看端点的符号

这次不假定 $V$ 在某个连续区间上被整除。设 $a=x+1$，$b>a$，$S$ 为 $k=n+1$ 个不同的整数，落在 $[b,b+n+d]$，其中 $d\ge0,\ L\mid d$。只用首项幂界
$$
 b^k\le n!\,A .                                                       \tag{5}
$$
若 $\prod S\le n!A$，这自动成立。则
$$
 a(b+n+d)<(a+n)b\quad\Longleftrightarrow\quad d=0.                   \tag{6}
$$
此时 $S$ 必填满窗口。若端点取 $V_1,V_k$，这就在检验 $V_k/X_k<V_1/X_1$。当上一轮的相邻交叉等式中早段已经连续时，(6) 一次判定全部晚段步长是否为一。

证明的关键是 $nb\le(n+L)a$，对任意高度有效。一般只须 $q\ge n^2$ 及 $4(n+q)\ge n(n+1)^2$ 就有 $nb\le(n+q)a$。把 $n!$ 反向配给 $a,\ldots,a+n-1$，得到
$$
 n(n-i)(a+i)\le n(n-i)(i+1)a\le(n+q)a,\qquad
 n(a+n)\le(n+q)a .
$$
相乘并用 $A\le\prod_{i=0}^n(a+i)$ 即可。取 $q=L$，因 $n(n+1)\mid L$，且 $n\ge2$ 时 $(n-1)n(n+1)\mid2L$，两个界都成立。后一个整除由 $L=n(n+1)c$ 代入 $n-1\mid L$ 得 $n-1\mid2c$。若 $d>0$，则 $a(n+d)\ge a(n+L)\ge nb$，与严格符号矛盾。反向由 $a<b$ 直接成立。

§2 的路线用全部列的整除，没有首项幂界。这里用相位、大小和端点比较，不要求任何连续实现。两条都由整性产生跳跃。若无独立办法确定端点的符号，(6) 仍只是判据。

### 3.2　删除整条对角线，两个起点仍只能取第一份代表

现在 $x+k\le z$，取 $g_{ij}=\gcd(x+i,z+j)$，$G_{\cap}=\gcd(M_x,M_z)=\operatorname{lcm}_{ij}g_{ij}$。只要求
$$
 \prod_{i=1}^k(z+i)\le(k-1)!\,G_{\cap}.                              \tag{7}
$$
原题碰撞满足 (7)。由二项式公式和 Pascal 递推
$$
 G_{\cap}\ge(z+k)\binom{z+k-1}{k-1}\ge(z+k)(z+1).
$$
删去任意一组格子，若每个被删的 $g_{ij}$ 都整除同一个 $0<D<z+k$，留下的格子的最小公倍数 $M$ 满足 $G_{\cap}\mid MD$，从而
$$
 M>z+1,\qquad D\le z\ \Longrightarrow\ M>z+k.                         \tag{8}
$$
整条 $j-i=t$ 可取 $D=z-x+t$，主对角线取 $D=z-x$。保留的每格给出 $x\equiv-i,\ z\equiv-j\bmod g_{ij}$，起点各自只在一个模 $M$ 的类里。这两份最小非负代表就是 $x,z$。推理对已知的部分因子同样适用，只要独立保证 $G_{\cap}\le MD$。未知位置可以重叠，无须边际信息互素。

更具体地，把两个真实区间的共同整数分成
$$
 G_{\cap}=H P T .
$$
$H$ 取全部小素数部分，至少包含所有 $p\le k$ 的完整幂。其余每个最高素数幂在两侧各只出现一次，按其格子在对角线上或线外分别放入 $T,P$。这时 $T\mid z-x$，故直接取 $M=HP,\ D=T$ 得 $HP>z+k$。甚至不必知道对角线上的大素数。新的问题是，第一份代表能否满足所有等式。唯一性没有解决存在性。

## 4　固定一整侧的联合构造

以下各节的存在性拼接是纸笔证明。先给通用的整数部分，再给总积取等且适用于每个 $k\ge3$ 的数据。$H$ 是一个固定正整数，每个非零位置差的绝对值都整除 $H$。选 $x_0,y_0\ge0$，正整数 $h_i,e_i,r_i,s_i$ 满足
$$
 \begin{gathered}
 x_0+i=h_i r_i,\qquad e_i s_i\equiv y_0+i\pmod H,\qquad
 \operatorname{lcm} h_i=\operatorname{lcm} e_i=H,\\
 (r_i,H)=(s_i,H)=1,\qquad
 R_0=\prod_i r_i\equiv\prod_i s_i\pmod H .
 \end{gathered}                                                       \tag{9}
$$
若希望晚段的单位部分也由真实局部起点给出，可取 $e_i s_i=y_0+i$。§5 会给这样的选择。

预先指定所有非对角格 $m_{ij}$，要求两两互素，且都与 $H$ 互素。允许部分取一。令
$$
 a_i=\prod_{j\ne i}m_{ij},\qquad f_i=\prod_{j\ne i}m_{ji},\qquad
 P=\prod_i a_i=\prod_i f_i,\qquad r_i f_i\equiv s_i a_i\pmod H .       \tag{10}
$$
在完全有向图上，(9) 的总积同余恰好保证最后一组单位方程可解。给边 $i\to k$ 赋剩余类 $r_i/s_i$，其他边赋 1，最后一个位置自动相容。对于 $k\ge3$，还可以任意指定 $P\bmod H$ 为一个单位。在一条三环上同乘 $u$，一条二环上同乘 $u^{-1}$，所有商不变，总积乘 $u$。共享的边同时乘这两个数。

### 4.1　以同一组参数同时实现

先取
$$
 x\equiv x_0\bmod H^2,\qquad x\equiv-i\bmod a_i,\qquad
 t_i=\frac{x+i}{h_i a_i},\qquad T=\prod_i t_i .
$$
$t_i$ 是正整数。暂时要求 $(T,P)=1$。这总能做到，例如加强为 $x+i\equiv a_i\bmod a_i^2$。此时 $a_i t_i\equiv r_i\bmod H$。不同的 $a_i t_i$ 互素，因为任何公因数都整除一个位置差也与 $H$ 互素。由 (10)
$$
 X_i=h_i a_i t_i=x+i,\qquad V_i=e_i f_i t_i,\qquad f_i t_i\equiv s_i\bmod H .
$$
不同的 $f_i t_i$ 也互素。于是
$$
 \begin{gathered}
 A=G=HPT,\qquad
 \gcd(X_i,V_j)=\gcd(h_i,e_j)
 \begin{cases}m_{ij}&i\ne j,\\t_i&i=j,\end{cases}\\
 \frac{V_i}{X_i}=\frac{e_i f_i}{h_i a_i},\qquad
 \frac{\prod X_i}{G}=\frac{\prod h_i}{H},\qquad
 \frac{\prod V_i}{G}=\frac{\prod e_i}{H}.                              \tag{11}
 \end{gathered}
$$
这里每一个比值都不依赖 $x$ 在允许的等差数列中移动了多少次。还得到 $V_i\equiv y_0+i\bmod H$，以及 (1)。确实，不同 $V_i,V_j$ 的公因数整除 $H$，而任何位置差也整除 $H$。由 §1，固定这份 $X$，就有整张交叉公因数表完全相同的真实连续实现。

### 4.2　恢复间距的精确取值

在 (9)–(11) 下令 $P>1$。记 $x_*$ 为上述模 $H^2 P$ 的最小非负代表，允许最初的 $T$ 与 $P$ 有公因子。写
$$
 x=x_*+H^2 P\,w,\quad t_i(w)=u_i+v_iw,\quad
 u_i=\frac{x_*+i}{h_i a_i},\quad v_i=\frac{H^2 P}{h_i a_i}.
$$
这是一个整体可逆的提升。具体而言
$$
 T(w)\equiv T(w')\pmod P\quad\Longleftrightarrow\quad w\equiv w'\pmod P. \tag{12}
$$
模 $a_i$ 看，$v_i$ 为单位，其余 $v_j$ 为零，$u_j$ 为单位，因为 $(a_i,x_*+j)=(a_i,j-i)=1$。所以乘积在每个模数上都是斜率可逆的一次式。合并即得 (12)，也给出模 $P$ 的满射。

给定 $x$ 处的连续恢复 $z>x$，每个 $t_i\mid z-x$。令 $c=(z-x)/T$，$\delta=y_0-x_0$。写 $\Delta$ 为以下同余确定的模 $P$ 的单位
$$
 \Delta\equiv i-j\pmod {m_{ij}}\quad(i\ne j).
$$
**精确结论。** 在允许改变 $w$ 的前提下，对任意充分高的早段起点下界，取 $z$ 为最小非负恢复起点并要求 $z>x$，参数 $c$ 的取值恰好为
$$
 1\le c<HP,\qquad (c,P)=1,\qquad c R_0\equiv\delta P\pmod H .           \tag{13}
$$
这里每个 $c$ 指定后恰有一个 $w\bmod P$。若 $\delta$ 与 $H$ 互素，则 $c$ 也是 $(z-x)/G=c/(HP)$ 的既约分子。

证明如下。$V_i\mid z+i$ 强迫 $z\equiv y_0\bmod H$，因为每个 $e_i\mid z+i,y_0+i$。非对角格强迫 $z-x\equiv\Delta\bmod P$。再用 $PT\equiv R_0\bmod H$，得到 (13) 的同余及互素。反向由 (12) 唯一解出
$$
 cT(w)\equiv\Delta\bmod P.
$$
于是 $T(w)$ 与 $P$ 互素，可用 (11)。令 $z=x+cT$，三个因子 $e_j,f_j,t_j$ 分别整除 $z+j$ 并两两互素，故整除要求全部成立。再沿 $w\bmod P$ 取任意高的 $x$，由 $T=\prod_i(x+i)/(P\prod_i h_i)$ 有 $T>x$。此时 $0\le z<G$ 恰好对应正整数 $c<HP$，且更小一周期的起点为负。故 $z$ 确为最小非负代表。反过来，对充分大的 $x$，$T>x$ 与 $(c,P)=1$ 也排除了最小非负代表落在 $x$ 之前的可能。

注意 (13) 的量词。换 $w$ 时，对角线和总整数会变化。固定一次构造后，$X$ 及整张交叉表在由 $V$ 恢复 $Z$ 的这一步保持不变。不同的 $c$ 并非同一张固定表上的不同首解。

## 5　极端值与可调的首次恢复位置

下面给出非空的联合族。固定任意 $k\ge3$ 和任意有限批正模数，令 $Q$ 为其公倍数，取 $H=(LQ)^2$。设
$$
 x_0=H-2,\quad y_0=\tau H-1,\qquad
 h_2=e_1=H,\quad h_i=|i-2|\ (i\ne2),\quad e_j=j-1\ (j>1).
$$
令 $r_i=(x_0+i)/h_i$。它们都是模 $H$ 的单位。令 $s_j=(y_0+j)/e_j$，要解的总积同余为
$$
 F(\tau)=\tau\prod_{\ell=1}^{k-1}(1+\tau H/\ell)\equiv R_0\pmod H.
$$
记 $\operatorname{rad}(H)$ 为 $H$ 的不同素因子之积，对每个 $1\le\ell<k$ 都有 $\operatorname{rad}(H)\mid H/\ell$。因而 $F(a)-F(b)=(a-b)(1+\operatorname{rad}(H)C)$，$C$ 为整数。它在模 $H$ 下是置换，故有正单位解 $\tau$。各 $s_j$ 都是单位。还可见 $\tau\equiv-1\bmod Q$。这验证了 (9)，且
$$
 \prod X_i=(k-2)!\,G,\qquad \prod V_j=(k-1)!\,G,\qquad
 X_i\equiv i-2,\quad V_j\equiv j-1\pmod Q .                          \tag{14}
$$
这里说的是位置相位和由这些位置计算的整系数多项式同余。没有断言保持任意除法后的精度，或对固定的一个实例同时保持所有模数。

### 5.1　实数比例和互素余数可一起实现

给定严格递增的 $1<\rho_1<\cdots<\rho_k$，$\prod \rho_i=k-1$。它们可以任意靠近 $\rho=(k-1)^{1/k}$，例如取 $\rho_i=\rho\exp(\epsilon(i-(k+1)/2))$。在完全有向图上给边 $i\to k$ 赋正实数 $d_{ik}=e_i/(\rho_i h_i)$，其余赋 1。则每个位置的入积除以出积为 $\rho_i h_i/e_i$，最后一个位置由总积保证。

同时用 (10) 的方法指定边上的单位剩余类，额外取 $P\equiv R_0\bmod H$。以下显式办法保证所有格子互素、任意大且比例足够精确，无须在素数短区间内找点。用 $e$ 表示一条边。先在给定的模 $H$ 类中选两两互素的正整数 $r'_e$，逐个要求新数模此前各数为 1 即可。取充分大整数 $N$，选正整数 $c_e=N d_e+O_k(1)$，使 $c_e/r'_e$ 两两不同。每步只须避开至多边数个值。取任意充分大的正整数 $U$ 同时为 $H$ 和所有非零
$$
 |c_e r'_{e'}-c_{e'} r'_e|
$$
的倍数。设 $m_e=U c_e+r'_e$。两项的公因数整除对应行列式，从而整除 $U$，又整除两个互素的常数项，故为一。让 $N,U$ 充分大，$m_e/(UN)$ 逼近 $d_e$。每个位置有等量的入边与出边，故 $e_i f_i/(h_i a_i)$ 同时逼近所要求的 $\rho_i$。

先固定一份足够精确的严格轮廓，再令 $x$ 沿 §4 的允许类任意增大。由 (11) 严格得到
$$
 X_k<V_1<\cdots<V_k<2V_1,\qquad
 V_1/X_1<\cdots<V_k/X_k .
$$
这里选择足够小的 $\epsilon$，使目标首尾之比小于 2。可逐次令 $\epsilon$ 趋于零，得到相对宽度趋于零的序列。各步可让 $x$ 足够大，使最小的 $V_{i+1}-V_i$ 也趋于无穷。所有早段步长恰等于一，故[上轮式 (7)](erdos677-pay.md)的交叉等式在每格模 $Q$ 成立，但没有一格在整数上成立。§3.1 中的严格符号恰好反向。

任意非空真等势位置集 $I,J$，可取 $i\notin I,j\in J$。若 $i\ne j$，$m_{ij}$ 整除 $\prod_J V_j$ 且与 $\prod_I X_i$ 互素。若 $i=j$ 则用 $t_i$。所有这些因子确实都与 $H$ 互素，在原分母中没有低层损失。故把非对角因子和所有 $t_i$ 取大后，全部这样的约分分子一起超过任意预设的常数。对调行列也可知约分分母的同样结论。这不涉及随 $x$ 增长的任意门槛。

### 5.2　分子可低至一，归一化位置可趋近任意值

因 $\delta\equiv1\bmod H$ 且 $P\equiv R_0\bmod H$，(13) 化为 $c\equiv1\bmod H,\ (c,P)=1,\ 1\le c<HP$。所以可取 **$c=1$**。于是 $z-x=T$，且 $(z-x)/G=1/(HP)$。固定这些非对角数据后 $x$ 仍能任意大，$T/x\to\infty$。即便归一化间距已经取到正分子的最小值，绝对高度仍能远超 (7)。

还有更强的联合结论。固定 $k,H$，让 $P$ 沿构造趋于无穷。对于任意固定 $0\le\alpha<\beta\le1$，使 $c/(HP)\in(\alpha,\beta]$ 的可选 $c$ 数为
$$
  (\beta-\alpha)\varphi(P)+O(2^{\omega(P)}).
$$
对 $d\mid P$，同时要求 $d\mid c$ 和 $c\equiv1\bmod H$ 给出模 $Hd$ 的一个类。容斥即得公式。又 $2^{\omega(P)}/\varphi(P)\ll P^{-1/2}$，因为对 $p\ge7$ 有 $2\sqrt{p^a}\le\varphi(p^a)$，有限个更小素数只损失有界因子。故最小非负连续恢复的归一化间距在极限可逼近 $[0,1]$ 的每一点。这里计数的是可实现的不同分子，起点上没有指定概率分布。给定 $c$ 后仍可把 $x$ 取到使 $x/G$ 任意小，故 $z/G$ 也有相同的极限范围。

### 5.3　缺少的高度信息恰好在哪里

同一张表上有两套实现。

| 项目 | $(X,V)$ | $(X,Z)$ |
| --- | --- | --- |
| 早段 | 同一个真实的连续区间 | 完全相同 |
| 所有交叉公因数和低层余数 | 保留 | 保留 |
| 晚段内部两两公因数 | $\gcd(e_i,e_j)$ | 相同，因为不同 $Z_i,Z_j$ 的公因数整除位置差，且该差整除 $H$ |
| 两侧最小公倍数 | 均为 $G$ | $M_x=G,\ G\mid M_z$ |
| 晚段形状 | 有序，相对宽度可任意小，有缺项 | 整段连续 |
| 全表大小 | 等号 | 由 (2) 严格超界 |

两种实现都保留同一份早段，补上晚段连续性必然丢失原来的高度。给定 $x$ 后，$z$ 是支持这个表的最早连续起点，所有更高的同余解只会更差。相对比例的目标 $\rho_i$ 是指 $V_i/X_i$，没有给 $Z_i/X_i$ 相同的极限。

反观真实区间，任意疑似碰撞均可按 §3.2 取 $H,P,T$，用 $h_i=\gcd(X_i,H)$、$e_i=\gcd(Z_i,H)$ 分解。取 $x_0=x,\ y_0=z$ 时满足 (9)–(11)，这里用它检查覆盖范围，不用它作为寻找反例的输入。由于 $x<HP$，**(12) 中只能取 $w=0$**。更一般地，即使只知道低层起点模 $H$ 的类，连同非对角信息后，起点也必须取模 $HP$ 的最小非负代表。§4.2 使用 $H^2$ 为了锁定单位，不能把模数加大的自由算作原题上的自由。这说明 (12) 的满射不能直接推回原题。

## 6　复盘、依据及核验

**两个方向接合后的缺口。** 现在可由 (4) 单独提出如下问题。给定早段 $x$，取 $A=M_x$ 的有序因子 $x+k<V_1<\cdots<V_k<2V_1$，要求 $\operatorname{lcm}V_i=A$ 和 (1)。证明解 $z\equiv-i\bmod V_i$ 的最小非负代表满足 $z+1\ge(2k-1)V_1$。这一命题与原题等价。由 §3.2 可事先只研究早、晚起点都小于非对角模数的情形，超界者已不可能成为反例。若各 $V_i$ 实际连续，倍数必能全为一，故 §2 的非单位分支本身不能得出这条下界。尚无迫使至少一个倍数非单位的统一证明。

* 若继续走分配路线，优先检验第一份代表上的两个必要事实能否相冲突。设低层与非对角数据已给出，记 $x',z'$ 为模 $HP$ 的第一份代表。每个 $t_i=(x'+i)/(h_i a_i)$ 必须是整数并满足 $T=\prod_i t_i\mid z'-x'$，还必须有 $x'+i$ 与 $z'+i$ 的对应商给出同一个 $t_i$。只证明对某个 $w$ 可解不够。先检查这些事实是否能给出独立的严格不等式，再决定是否深入。
* 另一条直接路线是检验能否在固定 $x$ 下，由因子分配和 (5) 推出 $V_k/X_k\ge V_1/X_1$。这是 (6) 排除连续性的正确符号，§5 的模型只验证了这一符号可实现。要排除相反符号还缺普遍证明。
* 本轮对原题给出全高度的等价判据、删线后仍有效的唯一性和方法边界。没有据此宣称排除了新的长度区间，或证明了对所有 $k$ 的终止。固定 $k$ 的有限性不用于上述推理。

**来源与复用。** 用到了本库[矩形公式](../LeanSmallProblems/Erdos677/Matrix.lean)、[补偿商互素](../LeanSmallProblems/Erdos677/MirrorCost.lean)、[对角线分解](erdos677-diagonal.md)和[有限局部实现](erdos677-shift-compression.md)的思路。有关在同一表上比较两种实现的交流促成了 §1、2 的检验。这里给出独立推导。一般中国剩余定理、容斥和素数定理是已有工具，§2.2 的渐近使用标准素数定理，对应本地 Mathlib 的 `Nat.isEquivalent_primeCounting`。本篇不依赖有效 abc 或算术几何新假设。

2026-12-29 核对 [Formal Conjectures 题面](https://github.com/google-deepmind/formal-conjectures/blob/6caac0dcc1e04503dacfeaec67d4ffb84e31b715/FormalConjectures/ErdosProblems/677.lean)，主命题仍标为开放。GitHub 检索中区分了 [补充题面](https://github.com/google-deepmind/formal-conjectures/pull/8441)、[已知变体](https://github.com/google-deepmind/formal-conjectures/pull/2946) 和 [open-math-agents 的局部归约](https://github.com/lefttosolve2/open-math-agents/pull/239250)。本地题库和 alphaXiv 检索涉及区间最小公倍数、互素子集与已有[分离界](erdos677-literature.md)。原题站本轮返回 403，另两路搜索服务缺少可用额度，未完成穷尽查重，不据此主张首创或排除其他已有解答。

| Lean 模块 | 本轮核验范围 |
| --- | --- |
| [StepDecode](../LeanSmallProblems/Erdos677/StepDecode.lean) | (1)、唯一同余类、保持每个固定因子的公因数 |
| [StepCost](../LeanSmallProblems/Erdos677/StepCost.lean)、[StepSharp](../LeanSmallProblems/Erdos677/StepSharp.lean) | 严格下降、粗阶乘界、(2) 的逐位置界、(4) 的双向归约 |
| [StepExact](../LeanSmallProblems/Erdos677/StepExact.lean)、[StepOrder](../LeanSmallProblems/Erdos677/StepOrder.lean) | 保留低层的任意高度实现及 (3) 的双向判据 |
| [StepScale](../LeanSmallProblems/Erdos677/StepScale.lean)、[StepSpan](../LeanSmallProblems/Erdos677/StepSpan.lean) | 反序配对、(5) 到 (6)、端点符号下的原题等价 |
| [StepFirst](../LeanSmallProblems/Erdos677/StepFirst.lean) | (7) 到 (8)、主对角线删除、模数内由保留的整除同时恢复两个起点 |
| [StepCRT](../LeanSmallProblems/Erdos677/StepCRT.lean)、[StepTransfer](../LeanSmallProblems/Erdos677/StepTransfer.lean)、[StepPlant](../LeanSmallProblems/Erdos677/StepPlant.lean) | 给定互素行列预分配时，早段连续、两侧同余与最小公倍数相等的联合实现 |
| [StepPerm](../LeanSmallProblems/Erdos677/StepPerm.lean)、[StepSlot](../LeanSmallProblems/Erdos677/StepSlot.lean) | (12)、由行预分配证明可逆条件、指定单位 $c$ 后解 $cT(w)$ 的唯一模 $P$ 代表 |

以上 13 个新模块共 63 条定理和引理。统一入口 `LeanSmallProblems.Erdos677.All` 构建通过。五批 Lean MCP 共 18 份诊断均完整、无诊断项，各批结束后均有事件循环关闭提示。逐条公理检查中 60 条仅依赖 `propext`、`Classical.choice`、`Quot.sound`，另 3 条仅依赖 `propext`。无新增占位证明，原题文件的开放定理仍有 `sorry`。未做数值枚举。

(2) 的加强乘积式及其等号构造、实数宽度和素数计数渐近、由给定矩阵拼接 (11) 的逐格公式、(13) 的完整拼接、§5 的相位与稠密极限以及对真实首代表的综合解释为纸笔部分。
