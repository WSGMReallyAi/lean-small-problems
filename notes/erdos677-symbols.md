# Erdős 677 的二次互反等式、整层恢复和真实反例族

2026-12-28。原题仍开放。这里的反例否定的是**一组判据的充分性**，全部满足原猜想所要求的最小公倍数不等。第 1 至 5 节列出的核心定理已用 Lean 核验。第 6 节的定量变体是纸笔推导。

## 1. 直接作用于原题的结论

沿用[上一轮](erdos677-contact.md)的记号，令 $I=\{1,\dots,k\}$，$x_i=m+i$，$y_j=n+j$，$M_m=\operatorname{lcm}_{i\in I}x_i$，$P(m)=\prod_i x_i$，$L=\operatorname{lcm}(1,\dots,k)$。损耗 $f_m=P(m)/M_m$，$A=f_n/\gcd(f_n,f_m)$，$B=f_m/\gcd(f_n,f_m)$，$D=AB$。只要 $m>n$ 且 $k\ge2$，就有 $D\mid L$。以下 $\chi_z(u)$ 表示雅可比符号，模数为 1 时恒取 1。

把正整数 $x$ 唯一写成 $a(x)R(x)$，其中 $a(x)$ 的全部素因子不超过 $k$，$\gcd(R(x),L)=1$。记
$$
a_i=a(x_i),\quad b_j=a(y_j),\quad R_i=R(x_i),\quad C_j=R(y_j),\quad
Z_{ij}=R(\gcd(x_i,y_j)).
$$
这一步删掉小素数的**全部幂**。旧格子 $U_{ij}=\gcd(x_i,y_j)/\gcd(x_i,y_j,L)$ 可能仍含小素数，且 $Z_{ij}\mid U_{ij}$。[RoughGrid](../LeanSmallProblems/Erdos677/RoughGrid.lean) 从原有精确行列积剥离因子，[SymbolInflate.identify](../LeanSmallProblems/Erdos677/SymbolInflate.lean) 把定义接回真实公因数。所有 $Z_{ij}$ 两两互素。若碰撞，必有
$$
R_i=\prod_j Z_{ij},\quad C_j=\prod_i Z_{ij},\quad
A\prod_i a_i=B\prod_j b_j. \tag{1}
$$
[SymbolBarrier.criterion](../LeanSmallProblems/Erdos677/SymbolBarrier.lean) 给出双向判据，小素数总积式与 $\prod_i R_i=\prod_j C_j$ 合取等价于碰撞。

**主结果。** [SymbolDense.witness](../LeanSmallProblems/Erdos677/SymbolDense.lean) 与 [SymbolWitness.Pass、recovered](../LeanSmallProblems/Erdos677/SymbolWitness.lean) 证明，任意 $k\ge4$、正模数 $Q$ 和下界 $N,H$，都存在真实的整数 $m,n$ 和素数 $p$ 同时满足

* $N<n$，$m\ge n+k$，$k/2<p<k$，$p\mid B$，$A<B$。两周期系数均从这两个起点计算。
* 所有真实格子 $Z_{ij}>H$，小素数总积式精确成立，全部 $2k$ 条行列积等式模 $Q$ 成立。
* 第 2 节的 $k^2$ 条互反等式全部精确成立，第 3 节恢复出的整张 $p$ 符号表也与真实符号表一致。
* $M_m\ne M_n$。所以两边的 $R,C$ 总乘积不等，至少一条整数行列积失败。

任意预定的有限多个模数可以取最小公倍数合并。这里先给 $Q,N,H$，再选 $m,n$。没有给出同一对起点对所有模数成立的构造。若交换这两个量词，模所有正整数相等已经给出整数等式。

## 2. 交点等式从哪里来

记 $\epsilon(u,v)=(-1)^{(u-1)(v-1)/4}$（奇数 $u,v$），$\chi_{ij}=\chi_{Z_{ij}}$。对所有 $i,j$ 有碰撞必要条件
$$
\begin{aligned}
&\chi_{ij}(D)
\prod_{h\ne i}\chi_{hj}(i-h)\chi_{ij}(h-i)
\prod_{\ell\ne j}\chi_{i\ell}(j-\ell)\chi_{ij}(\ell-j) \\
&\qquad=\epsilon(R_i,C_j)\epsilon(Z_{ij},Z_{ij})
  \chi_{C_j}(a_i)\chi_{R_i}(b_j). \tag{2}
\end{aligned}
$$
各项均为正负一。左边只读带符号的下标差和周期系数，右边只读行列边界与交点模四。证明适用于 $m>n$，不需要两段不相交，这一点直接用于第 5 节。

取 $z=Z_{ij}$，$r=\prod_{\ell\ne j}Z_{i\ell}$，$c=\prod_{h\ne i}Z_{hj}$。三数两两互素。由 (1) 知 $x_i=a_i zr,\ y_j=b_j zc$。对 $(z,c),(z,r),(r,c)$ 各用一次二次互反律得
$$
 \chi_c(x_i)\chi_r(y_j)\chi_z(a_i r b_j c)
 =\epsilon(zr,zc)\epsilon(z,z)\chi_{zc}(a_i)\chi_{zr}(b_j).
$$
再从 $AP(m)=BP(n)$ 约去两边各一个 $z$。设 $D_i=\prod_{h\ne i}(h-i)$，则模 $z$ 有 $A a_i r D_i\equiv B b_j c D_j$。所有因子可逆，故 $\chi_z(a_i r b_j c)=\chi_z(D D_iD_j)$。把 $\chi_c(x_i),\chi_r(y_j)$ 逐格展开并用 $x_i-x_h=i-h$ 及 $y_j-y_\ell=j-\ell$ 即得 (2)。

Lean 分别见 [CrossSymbol.cross](../LeanSmallProblems/Erdos677/CrossSymbol.lean)、[CrossCenter.center](../LeanSmallProblems/Erdos677/CrossCenter.lean)、[CrossMatrix.identity](../LeanSmallProblems/Erdos677/CrossMatrix.lean)。使用 Mathlib 的 `jacobiSym.quadratic_reciprocity'`，没有引入额外的互反律假设。

## 3. 同时恢复一整层

当 $k/2<p<k$ 为素数且 $p\mid D$，有 $p^2\nmid D$。距离 $p$ 的下标至多成对。令 $\rho$ 交换每对，保持无邻点的位置。令 $X_{ij}=\chi_{ij}(p)$。在 (2) 左边把 $D$ 换成 $D/p$，每个绝对值为 $p$ 的差只保留正负号，所得的值记为 $S_{ij}$。其余下标差不含 $p$。记右边为 $T_{ij}$，保留数值已知的边界读数。

[CrossStrip.decompose](../LeanSmallProblems/Erdos677/CrossStrip.lean) 给出剥层恒等式
$$
 \mathrm{LHS}_{ij}=S_{ij}(\mathcal T X)_{ij},\qquad
 (\mathcal T X)_{ij}=X_{ij}X_{\rho(i),j}X_{i,\rho(j)}.
$$
未配对时多写的因子恰好平方消掉。每格应用两次后原格出现三次，其余项成对，故 $\mathcal T^2=1$。于是 (2) 等价于
$$
                  X=\mathcal T(ST)
$$
其中 $ST$ 是逐格乘积。恢复时仍然使用行列边界和交点模四。不能把它解释为其余素数单独决定该层。对任意符号表，$\mathcal T$ 还将行积向量和列积向量各按 $\rho$ 置换。给定两边界后，存在解当且仅当 $ST$ 的两边界恰好是其置换。见 [SignTurn.inverse、feasible](../LeanSmallProblems/Erdos677/SignTurn.lean) 与 [CrossRecover.whole、boundary](../LeanSmallProblems/Erdos677/CrossRecover.lean)。恢复定理未断言每个可能的反例都有这种 $p$。

## 4. 边界相容究竟多强

### 4.1 符号表的精确存在判据

此处允许任意与 $L$ 互素的正整数表 $W$。给定 $m,n$，要求对每个素因子都不超过 $k$ 的非零整数 $u$，第 $i$ 行读数 $\prod_j\chi_{W_{ij}}(u)=\chi_{R_i}(u)$，第 $j$ 列读数 $\prod_i\chi_{W_{ij}}(u)=\chi_{C_j}(u)$。由分子乘法性，实际只需 $-1$ 和不超过 $k$ 的各素数。这里不要求 $W$ 本身有指定的整数行列积。

[SymbolMargins](../LeanSmallProblems/Erdos677/SymbolMargins.lean) 与 [SymbolSeed.iff_agrees](../LeanSmallProblems/Erdos677/SymbolSeed.lean) 证明，这样的起始表存在当且仅当对每个这样的 $u$ 有
$$
         \chi_{\prod_i R_i}(u)=\chi_{\prod_j C_j}(u).
$$
必要性来自交换两重乘积。反向只需在第一列填 $R_i$，第一行填 $C_j$，角上填 $R_1\prod_{j>1}C_j$，其余填 1。第一行多出的乘积为平方，第一列的读数则由总读数相容性给出。

### 4.2 边界方程自动成立

把 (2) 中的格子换成上述 $W$，行列边界不动。记 $R_*=\prod_i R_i$。固定 $i$ 对 $j$ 取积，左边为
$$
 \chi_{R_i}(D)\prod_{h\ne i}\chi_{R_h}(i-h)\chi_{R_i}(h-i).
$$
本行每一对有序项与交换顺序后的那项完全相同，乘积为 1。右边为
$$
 \epsilon(R_i,R_*)\epsilon(R_i,R_i)\chi_{R_*}(a_i)\chi_{R_i}\Big(\prod_j b_j\Big).
$$
这里用 $\epsilon(z,z)=\chi_z(-1)$，并用总读数相容性换掉 $\prod_j C_j$。令 $c=\prod_{h\ne i}R_h$。若 $A\prod a=B\prod b$，则
$$
 B^2 a_i\Big(\prod_j b_j\Big)c=a_i^2AB\prod_{h\ne i}x_h.
$$
左、右两式因此正是第 2 节互反律取 $z=R_i,r=1,b=\prod_j b_j$ 的情形。转置得到列式。证明全程不用 $R_*=\prod C_j$，也不用任何碰撞假设。见 [SymbolCollapse](../LeanSmallProblems/Erdos677/SymbolCollapse.lean) 和 [SymbolBorder.both](../LeanSmallProblems/Erdos677/SymbolBorder.lean)。

于是只要有第 3 节的 $p$，固定所有其他小素数的符号、负号读数、交点模四和行列边界，就可以用 $X'=\mathcal T(ST)$ **唯一**修正第 $p$ 层。它的行列乘积保持原值。[SymbolRepair.repair](../LeanSmallProblems/Erdos677/SymbolRepair.lean) 与 [SymbolBarrier.completion](../LeanSmallProblems/Erdos677/SymbolBarrier.lean) 中的结论是关于符号表的。固定真实整数行列积则每个格子还受整除和大小约束，并没有这些自由度。

[SymbolLift.change](../LeanSmallProblems/Erdos677/SymbolLift.lean) 进一步给出群上的提升。对交换群 $G$ 和乘法特征 $\chi:G\to\mathbb Z$，若有 $\chi(u)=-1$，先在需翻号处填 $u$，其余填单位元。依次在第一行和第一列用逆乘积调整，使所有行列的群乘积等于单位元。由于需要翻号的集合每行每列都是偶数，调整不改变 $\chi$ 的目标值，同时保持所有满足 $\psi(u)=1$ 的特征。此定理以存在这样的 $u$ 为前提。它没有声称群元素可以直接充当正整数的因子。

## 5. 用真实起点消除抽象表的疑问

下面的构造直接计算两段真实区间，不需要第 4 节的提升假设。因而也检查了底层变量是否可以在同一系统同时出现。

### 5.1 每个长度的起始碰撞都允许重叠

[SymbolOverlap.start](../LeanSmallProblems/Erdos677/SymbolOverlap.lean) 用 Mathlib 的 Bertrand 定理选 $k/2<p<k$。由 $k\ge4$ 知 $p$ 为奇素数。令 $r=2p-k$，取 $m=r,\ n=r-1$，两个窗口是 $[r+1,2p]$、$[r,2p-1]$。有 $0<r<p$。共同部分包含 $2r$、$p$、$2(p-1)$，所以两个被换出的端点 $r,2p$ 均整除共同部分的最小公倍数。由消去共同乘积得 $2p A=r B$，故 $A<B$ 且 $p\mid B$。此时 (1) 和 (2) 全部成立。起点相差一，尚不符合原题。

### 5.2 把窗口拉开

沿 $m'=m+sT,\ n'=n+tT$ 平移。对 $x=m+i,y=n+j$，有
$$
      \gcd(x+sT,y+tT)\mid |tx-sy|.
$$
若右边非零且整除 $T$，则新旧公因数互相整除。[SymbolRay.preserve](../LeanSmallProblems/Erdos677/SymbolRay.lean) 据此保持整张公因数表。对起始窗口可取 $s=t+1,\ t>n+k$。若 $tx=(t+1)y$，则 $t\mid y$，与 $0<y<t$ 矛盾。

取 $M=4QLP(m)P(n)$。再要求 $MP(m)P(n)\mid T$，于是每个 $x'$ 都等于 $x$ 乘一个模 $M$ 为 1 的正整数，$y'$ 同理。这保持全部低部，高部模 $M$ 不变，损耗也由周期性保持。雅可比符号对奇分母只需模 $4|u|$ 的分母读数，所以 (2) 两边的值分别保持。[SymbolTrace](../LeanSmallProblems/Erdos677/SymbolTrace.lean) 与 [SymbolRepeat.retain](../LeanSmallProblems/Erdos677/SymbolRepeat.lean) 形式化了这些步骤。前一段的行列等式现在模 $Q$ 成立。

取 $T$ 为这些有限正数的公倍数，并让 $T$ 任意大，窗口将会分离。若新窗口碰撞，则由旧表的第一行精确等式推得
$$
       m+sT+1\le L\prod_j U_{1j}(m,n).
$$
右端固定，故当 $T$ 不小于右端时新窗口不可能碰撞。见 [SymbolWitness.unbounded](../LeanSmallProblems/Erdos677/SymbolWitness.lean)。这一步保留的是实际格子与边界读数，已经丢掉整数行列积的大小。

### 5.3 让所有格子都任意大

只保留 5.2 的表会留下许多空格。现在选一格 $(i,j)$，令 $s=m+i,\ t=n+j$。因窗口已分离，$s>t$。要求 $T$ 被 $4MP(m)P(n)$ 以及所有**非零**的 $|tx-sy|$ 整除。横纵边界仍按前述方式保持。

* 不平行的格子公因数不变。
* 在平行格子上有 $tx=sy$。因 $4Mx\mid T$，设 $u=1+sT/x$，则 $x+sT=ux,\ y+tT=uy$。有 $u\equiv1\bmod 4M$，故低部不变，该格 $Z$ 精确乘 $u$。指定的格子乘数恰为 $1+T$。

所以没有格子缩小。由于 $4L\mid 4M$，所有非零下标差、$D\mid L$ 与负号对应的符号都保持，行列积的模 $Q$ 读数也保持。[SymbolInflate.more、chosen](../LeanSmallProblems/Erdos677/SymbolInflate.lean) 与 [SymbolKeep.keep](../LeanSmallProblems/Erdos677/SymbolKeep.lean) 分别处理大小与相容性。对有限格集归纳，每次让选定格超过 $H$，至多 $k^2$ 步完成。最后用 $s=t=1$，此时 $x>y$ 排除所有平行格。重复 5.2 的第一行论证即可保证不碰撞。这个终止机制证明的是检验反例族的存在。

[SymbolDense.finish](../LeanSmallProblems/Erdos677/SymbolDense.lean) 也允许任意 $s\ge t>0$ 且 $s/t$ 避开有限个 $x_i/y_j$。由有理数稠密性可在纸笔上再令 $s/t$ 任意接近 $(B/A)^{1/k}$，再令 $T$ 足够大，使 $AP(m')/(BP(n'))$ 任意接近 1。这个逼近不提供依赖新高度的指定误差阶。


## 6. 增长幂次与上一轮的差距（纸笔，未作 Lean 核验）

固定 $k\ge4$、$Q\ge1$、$\varepsilon>0$。存在第 1 节同样通过所有检验的真实非碰撞序列，且
$$
 \min_{i,j} Z_{ij}> m^{1/(k^2+\varepsilon)},\qquad
 \frac{AP(m)}{BP(n)}\longrightarrow1.
$$
这个版本改用一次全表的中国剩余定理和容斥。以下所有渐近常数允许依赖固定数据。

**固定模数。** 取 5.1 中的 $m_0,n_0$。令 $M_0=4QLP(m_0)P(n_0)$，$K=4M_0P(m_0)P(n_0)$。只要 $m,n$ 保持各自模 $K$ 的剩余类，每项仍是原项乘以一个模 $4M_0$ 为 1 的数。因此 $K$ 的每个素因子在每一项中的指数保持。所有原项的素因子都已包含在 $K$ 内。如果还能实现
$$
 g_{ij}=\gcd(m+i,n+j)=g^0_{ij} w_{ij},
 \qquad w_{ij}\equiv1\bmod K,
$$
其中 $g^0_{ij}=\gcd(m_0+i,n_0+j)$，则 $Z_{ij}=Z^0_{ij}w_{ij}$，上一节的所有符号和模 $Q$ 检验继续成立。

**指定格子。** 令 $v$ 把 $k^2$ 个格子双射到 $\{1,\dots,k^2\}$。取 $C=K(k^2)!$，大正整数 $J$，并令
$$
  w_z=1+C(J+v(z)),\qquad F=K\prod_z w_z\asymp J^{k^2}.
$$
这些数两两互素且与 $K$ 互素，因为两个数的公因子与 $C$ 互素，又整除 $C(v(z)-v(z'))$，而非零差的绝对值整除 $C$。按中国剩余定理取 $0\le m_1,n_1<F$，保留 $m_0,n_0$ 模 $K$ 的剩余类，同时令
$$
 m_1\equiv-i,\quad n_1\equiv-j\pmod{w_{ij}}\qquad(i,j\in I).
$$
选 $0<\delta<\varepsilon$，取 $b=\lceil J^\delta\rceil,\ n=n_1+bF$，记 $\alpha=(B/A)^{1/k}>1$。要在 $[\alpha b,\alpha b+\sqrt b]$ 里选择整数 $a$，令 $m=m_1+aF$。任意这样的选择都有 $m/n\to\alpha$，且最终 $m\ge n+k$。

**排除额外共同因子。** 只考虑 $\ell\mid P(n)$ 且 $\ell\nmid K$ 的素数。此时 $\ell>k$。

* 若 $\ell\nmid F$，只需排除使 $m_1+aF+i\equiv0\bmod\ell$ 的至多 $k$ 个 $a$ 剩余类。
* 若 $\ell\mid w_{ij}$，则 $\ell$ 只能出现在这一格，因为各段长度都小于 $\ell$。记 $e=v_\ell(w_{ij})=v_\ell(F)$。条件 $\ell^{e+1}\mid m_1+aF+i$ 只排除模 $\ell$ 的一个剩余类，因除掉 $\ell^e$ 后斜率是单位。余下的 $a$ 对该格提供恰好 $e$ 次幂。

设涉及 $d$ 个素数，分别排除 $c_\ell\le k$ 类。对候选区间内 $V$ 个整数，用容斥并对每个交集用中国剩余定理计数，可选个数至少为
$$
 V\prod_\ell (1-c_\ell/\ell)-\prod_\ell(1+c_\ell)
 \ \ge\ V(k+1)^{-d}-(k+1)^d .
$$
因 $d!\le P(n)=J^{O(1)}$，用阶乘末一半因子即得 $d=o(\log J)$。而 $V\asymp J^{\delta/2}$，故下界最终为正。这样得到的公因数表就是指定的整张表。

**比较大小。** 有 $m\asymp J^{k^2+\delta}$，每个 $Z_{ij}\asymp J$，得所述严格幂界。同时 $U_{ij}=U^0_{ij} w_{ij}\asymp J$，第一行若精确相等就要有 $m+1\le L\prod_j U_{1j}=O(J^k)$，不可能。极限式由 $m/n\to\alpha$ 给出。

### 尺度界仍保留着什么信息

[ContactDense.uniform](../LeanSmallProblems/Erdos677/ContactDense.lean) 对真实碰撞给出
$$
 U_{ij}\ge (m/B_k)^{1/h},\qquad h=1+k(k-1)/2<k^2.
$$
这里要求的是 $U$ 而非 $Z$，本节模型中两者只差有界因子。构造的指数可以从下方任意接近 $1/k^2$，没有达到 $1/h$。更强的是 (1) 的精确要求。在本节模型里一行 $k$ 个高部的乘积是 $\asymp J^k$，所需行积却是 $\asymp J^{k^2+\delta}$，所以它们远未满足整数乘积的大小。

**下一个可以证伪的问题。** 用原题变量令 $\lambda_i=(m+i)/(\gcd(m+i,L)\prod_j U_{ij})$，$\mu_j$ 同理。由两两互素与逐格整除可知它们是正整数。真实碰撞必须全部等于 1。单独对任意预定模数取剩余类已经会丢掉这一步。可先研究在所有格子服从 $m\le B_k U_{ij}^h$ 的范围内，能否证明至少一个整数余因子严格大于 1，或构造仍通过该尺度要求的系统以检验所选信息。必须保留 $U$ 与小素数高次幂的关系。这个问题仍未解决，亦未证明存在统一的严格递降。

## 7. 核验与复用

* 本轮复用 [Period](../LeanSmallProblems/Erdos677/Period.lean) 的损耗和精确比、[Packets](../LeanSmallProblems/Erdos677/Packets.lean) 的互素格子、[Leading](../LeanSmallProblems/Erdos677/Leading.lean) 的行列积与 [Literature.consecutive](../LeanSmallProblems/Erdos677/Literature.lean) 的有限乘积换元。Bertrand 定理及二次互反律直接用 Mathlib。第 6 节的等差格子沿用 [ContactModel](../LeanSmallProblems/Erdos677/ContactModel.lean) 的构造原理。
* 以等长连续区间最小公倍数、Erdős 677、雅可比符号矩阵与二次互反律在 alphaXiv 查重。返回线索涉及区间分离、固定长度与一般互反律。未从返回内容核实与上述全表恢复及真实反例族相同的定理。没有把检索摘要当成证明或新颖性证据。
* [All](../LeanSmallProblems/Erdos677/All.lean) 的目标 Lake 构建成功。新增 22 个模块的 161 条定理和引理逐条检查公理，均只使用标准的 propext、Classical.choice、Quot.sound 中的部分或全部。Lean MCP 的 lean_diagnostic_messages 对新增模块与汇总入口均完整返回、无诊断。MCP 客户端退出时有 Python 事件循环已关闭的清理报错，已核对所有请求逐一完成。原题入口的未完成证明仍在第 64 行。未做数值枚举。
