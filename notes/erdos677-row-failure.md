# Erdős 677 单行失败和中心数的两因子上界

延续[单行判据](erdos677-signal.md)。取 $m\ge n+k$，$k\ge1$，$M_a$ 和 $P_a$ 分别为 $(a,a+k]$ 内整数的最小公倍数和乘积，$L=\operatorname{lcm}(1,\ldots,k)$。令 $A:B$ 为 $(P_n/M_n):(P_m/M_m)$ 的最简整数比。行列均从 1 开始。

问题是能否在给定的一行中找到至少一个未通过周期系数同余的格子。先区分两种范围。

* 只要求不相交时，$n=0$ 就使每格模数为 1，整张表通过。任意高处也有能指定失败行的构造，见下节。
* 已通过两项必要条件 $\mathcal L\colon P_m\le (k-1)!\gcd(M_m,M_n)$ 和 $A<B$ 时，给定任一行 $i$ 满足 $m+i\ge L^3$，整行通过当且仅当 $M_m=M_n$。以下给出一类仅看中心数素因子就能排除相等的条件，再反推单行失败。证明不调用失败匹配定理。

## 1. 只看一个格子

设 $x=m+i,\ y=n+j,\ G=\gcd(x,y),\ U=G/\gcd(G,L)$，$C_a=\binom{k-1}{a-1}$，$c_a=(-1)^{a-1}C_a$。将 $(c_jx,c_iy)$ 同除以两项绝对值的最大公因数 $r$，得到 $(h,l)$。通过的定义为 $U\mid Ah-Bl$。

$G\mid r$，故通过必有 $GU\mid Bc_iy-Ac_jx$。若 $i,j$ 奇偶相反，右边的绝对值恰为 $BC_i y+AC_j x>0$。于是对任一 $g\mid x,y$，

$$
 g^2\mid L(BC_i y+AC_j x),\qquad g^2\le L^3(x+y).
$$

这里用到 $AB\mid T\mid L$ 和 $C_i,C_j\mid L$。因此违反平方界时，**这个格子本身**必失败。原先的跨段平方界要先假设最小公倍数相等，这里只用一格通过。保留 $GU$ 的整除条件通常比最终的数量界更细。

对任意 $k\ge2$、给定行 $i$ 和任意下界 $N$，取相邻列 $j$，令 $g=N+2k+3L^3+1,\ m=2g-i,\ n=g-j$。有 $n\ge N,\ m\ge n+k,\ g^2> L^3(2g+g)$。因此这一行有指定的失败格。这里允许随指定行调整区间，未要求构造同时通过两项全局必要条件。

对应 [Erdos677/Cell.lean](../LeanSmallProblems/Erdos677/Cell.lean) 中的 left_zero、cell_dvd_difference、odd_dvd、odd_miss 和 arbitrarily_high。

## 2. 两个互素因子的联合上界

设 $k=2r+1\ge3$，固定中心行 $i=r+1$，$x=m+i$。若 $M_m=M_n$，在左段任取 $y=n+j,\ z=n+l$，允许 $j=l$。设 $u\mid x,y,\ v\mid x,z,\ \gcd(u,v)=1$，则

$$
 \boxed{(uv)^6\le 50L^{23} x^5.} \tag{1}
$$

逐格使用旧平方界只能得到 $uv\le 2L^3x$。新界对固定 $k$ 把 $x$ 的指数从 1 降至 $5/6$。压缩成 $uv$ 之前，必须保留列距的符号和两个因子的互素性。

### 二阶项

由 [Cross.scale](../LeanSmallProblems/Erdos677/Gcd.lean)，可取正整数 $t,s\mid L$ 使

$$
 M_m=k\binom{m+k}k t=k\binom{n+k}k s=M_n.
$$

令 $a_j=(-1)^{r+j-1}t C_j,\ b=s C_i$，$D_j=by-a_jx$。令 $R_j(y)=(-1)^{j-1}\binom{y-1}{j-1}\binom{y+k-j}{k-j}$。删去指定成员的乘积恒等式给出

$$
 x a_j R_i(x)=y b R_j(y).
$$

中心位置使归一化余积严格满足 $|R_i(x)|>|R_j(y)|$。这是 Cross.rest_lt，利用右段其余各项严格更大及中心位置的阶乘乘积最小。于是 $x|a_j|<yb$，从而 $0<D_j\le2L^2x$。

令 $\delta_j=\sum_{a=1}^{k-j}L/a-\sum_{a=1}^{j-1}L/a$，$H_j=L a_j^2\delta_j$。由 Cross.expansion，$LR_j(y)\equiv L\bmod y$，且

$$
 L^2 R_j(y)\equiv L^2+yL\delta_j\pmod {y^2}.
$$

因为 $\delta_i=0$，在中心行代入两次展开得到

$$
 u^2\mid LD_j,\qquad
 u^3\mid L^2 bD_j+H_j x^2. \tag{2}
$$

具体地，二阶展开先给出 $u^3\mid L^2 bD_j+L\delta_j b^2y^2$。两式之差含 $L(by-a_jx)(by+a_jx)$，前一因子连同 $L$ 被 $u^2$ 整除，后一因子被 $u$ 整除。没有在同余式中约掉可能与模数不互素的数。

### 选择列的顺序

两列中可选一列作为 $j$ 使 $H_j(z-y)\ge0$。若较小列号不超过中心，就取较小者，否则取较大者。交换时连同 $u,v$ 一起交换。构造

$$
 Q=L^2 bD_jD_l+H_j(z-y)b x^2.
$$

第一项严格为正，第二项非负。由 $D_l\equiv b(z-y)\pmod u$ 及 $u^2\mid x^2$，把 (2) 的立方整除式乘 $D_l$ 得 $u^3\mid Q$。另一列给出 $v^2\mid LD_l$ 及 $v^2\mid x^2$，故 $v^2\mid Q$。由互素性及 $|H_j|\le L^7,\ |z-y|\le L,\ b\le L^2$，

$$
 u^3v^2\le Q\le 5L^{10}x^2.
$$

两边平方，再乘上旧界 $v^2\le 2L^3x$，得到 (1)。对应 [Erdos677/Central.lean](../LeanSmallProblems/Erdos677/Central.lean) 中的 column、join 和 pair。

## 3. 从两因子回到单行

* 若不同素数的幂 $p^a,q^b$ 都整除 $x$，在相等假设下左段各有一个成员承接它们，允许同一成员。代入 (1) 得 $(p^a q^b)^6\le50L^{23}x^5$。如果 $x$ 至多有两种素因子，则 $x\le50L^{23}$。这是 Central.powers 和 Central.sparse，排除相等本身不要求先验全表条件。
* 若 $\mathcal L$ 和 $A<B$ 成立，且 $x>50L^{23}$ 并至多有两种素因子，由单行判据知中心行必有失败格。任取不同两列，若 $(U_{ij}U_{il})^6>50L^{23}x^5$ 且 $x\ge L^3$，也能推出中心行失败，不限制其他格。
* 更精确地，若其余列的 $U$ 都等于 1，在相等假设下整行乘积为 $x/\gcd(x,L)$，故 $x\le L U_{ij}U_{il}$。代入 (1) 得 $x\le50L^{29}$。超过此界且通过两项全局必要条件时，指定的两格至少一格失败。此处允许两格各自含任意多种素因子。

对应 [Erdos677/RowFailure.lean](../LeanSmallProblems/Erdos677/RowFailure.lean) 中的 pair_bound、sparse_miss、pair_miss 和 two_miss。

## 4. 边界与下一步

(1) 只给出必要条件。高度门槛很大。即使超过门槛，三个或更多格子分担中心数的因子时，每一对的乘积仍可能低于此界。偶数长度的两个中间行也没有 $\delta_i=0$。下一步可保留非零的行调和差，研究二阶项系数 $L a_j(a_j\delta_j-b\delta_i)$ 在两列之间能否选到所需符号。这个推广尚未验证。一般猜想未解决。
