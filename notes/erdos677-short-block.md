# Erdős 677 的统一读数、单侧有理近似和精度的边界

设 $k\ge1$，$n\ge0$，$m\ge n+k$，$M_z=\operatorname{lcm}_{1\le i\le k}(z+i)$，$P_z=\prod_{i=1}^k(z+i)$，$L_z=P_z/M_z$。目标是在所有这些整数上证明 $M_m\ne M_n$。本文的碰撞指 $M_m=M_n$。记
$$
 A:B=L_n:L_m,\quad (A,B)=1,\qquad X=2m+k+1=pg,\quad Y=2n+k+1=qg .
$$
方向通常取既约的 $p/q$。前三节只需 $p>q\ge1$。给定 $k,A,B,p,q$，要恢复同一个 $g$，还要检验所得区间是否真的给出这对系数。

**核心结论。** 对 $k\ge4$，前三个系数给出有理数 $R$，$\lfloor\sqrt R\rfloor=g$。用前五个系数作一次有理修正得到 $U$，则
$$
 \boxed{0<U-g^2<\frac{1}{72q^2}},\qquad
 \boxed{\lfloor vU\rfloor=vg^2 \quad(0\le v\le 72q^2,\ v\in\mathbb Z)}.
$$
这是对所有方向的必要条件。完整的系数、素数估计及切线推导是纸笔证明。文末逐项列出 Lean 覆盖范围。

## 1. 同一个多项式的交错截断

记 $h=\lfloor k/2\rfloor,\ \epsilon=k-2h,\ \tau_i=k+1-2i$，下标为 $1\le i\le h$。令 $e_j$ 为 $\tau_i^2$ 的初等对称函数，$e_0=1$。置
$$
 D_j=Bq^{k-2j}-Ap^{k-2j},\qquad T_j=e_jD_j\quad(0\le j\le h),
 \qquad T_j=0\quad(j>h).
$$
设 $s=g^2$。配对正反偏移得
$$
 2^k(BP_n-AP_m)=g^\epsilon\sum_{j=0}^h(-1)^jT_js^{h-j}. \tag{1}
$$
碰撞时左端为零。因每一对的 $(X^2-\tau_i^2)/(Y^2-\tau_i^2)>X^2/Y^2$，有 $B/A=P_m/P_n>(p/q)^k$，所有 $D_j>0$。

令 $c_0=T_0,\ c_j=T_j-sc_{j-1}$。碰撞时 $c_h=0$，以后均为零，且**全部 $c_j\ge0$**。后一个结论需要比较两个乘积的同阶余项。

一般地，$0<y\le x$，列表所有 $z_i\in[0,y]$，长度 $h$，权重 $a,b\ge0$ 满足 $ax^h\le by^h$。对
$Z=b\prod(y-z_i)-a\prod(x-z_i)$，把两个乘积都截到第 $j$ 阶所得值记作 $Z_j$，则 $(-1)^j(Z_j-Z)\ge0$。
把单个乘积的带符号余项除以首项。零阶为 $1-\prod(1-z_i/x)$，非负且随 $x$ 增大而不增。高阶添入一个 $z$ 后，归一化余项变为原列表同阶余项加 $z/x$ 倍原列表低一阶余项，归纳即得。乘回首项并作差。取 $x=X^2,y=Y^2,z_i=\tau_i^2,a=AX^\epsilon,b=BY^\epsilon$，碰撞时得到 $g^\epsilon s^{h-j}c_j\ge0$。见 [RayCut](../LeanSmallProblems/Erdos677/RayCut.lean) 的整数版。

记
$$
 S=e_1=\frac{k(k^2-1)}6,\qquad K=\frac S{q^2},\qquad z=\frac K s=\frac S{Y^2}.
$$
由平方和及四次幂和公式还有 $2e_2=S^2-k(k^2-1)(3k^2-7)/30$。对 $j\ge1$，
$$
 T_{j+1}\le K T_j/j,\qquad 3T_1T_3\le2T_2^2 . \tag{2}
$$
事实上，$D_j=Bq^{k-2j}(1-\rho w^j)$，$\rho=Ap^k/(Bq^k)<1,\ w=q^2/p^2<1$。括号中的量为正且增量递减，故其相邻比至多 $(j+1)/j$，并有 $D_1D_3\le D_2^2$（只在 $h\ge3$ 需要）。用 $(j+1)e_{j+1}\le S e_j$ 得第一式。第二式另用 $3e_1e_3\le2e_2^2$，它也可从
$2e_2^2-3e_1e_3=\sum_{i<j}2x_i^2x_j^2+\sum_{i<j<l}x_ix_jx_l(x_i+x_j+x_l)$
看出，其中 $x_i=\tau_i^2$。越界各项按零处理。

[全长度下界](erdos677-low-gap.md)给出 $m>k^2$，其纸笔证明包括已有有限范围的素数间距记录。[RatioGap.center_le_four](../LeanSmallProblems/Erdos677/RatioGap.lean) 给出 $X\le4Y$。因此 $4Y>2k^2+k$。在 $k\ge4$ 时，
$$
 3(2k^2+k)^2-64(k^3-k)=k[(k-4)(12k^2-4k-13)+12]>0 .
$$
于是 $0<z<1/8$，且 $q^2s z^4=S^4/Y^6<4/81$。若单独研究加权乘积方程，可直接假定所需高度和方向界。

## 2. 三个系数读出尺度和两个中心

置 $a=T_1/T_0,\ b=T_2/T_1,\ R=a-b$。从 $c_2\ge0,\ sc_2\le T_3$ 及 (2) 知
$$
 0\le c_2\le 2T_2^2/(3sT_1),\quad 0<b/s\le z,\quad
 0\le c_1/T_1\le b/s,\quad a\le s/(1-z).
$$
用 $J=T_1^2-T_0T_2-sT_0T_1$，有
$$
 s^2J=sc_1T_2-sc_2T_1,\qquad 2T_2^2/9\le s^2J\le T_2^2 .
$$
下界只用 $b/s\le1/6$，这时 $9c_2\le T_2$ 且 $9sc_1\ge8T_2$。故
$$
 0<R-s\le\frac{b^2}{s-b}\le\frac{s z^2}{1-z}
 =\frac{S^2}{q^2(Y^2-S)}<\frac{2g}{9q}.
$$
末步由 $Y^2-S>k^4/4,\ S<k^3/6,\ Y>k^2/2$。对每个 $1\le r\le4q$ 有 $0<r\sqrt R-rg<4/9$。特别地
$$
 \boxed{\operatorname{isqrt}\!\left(\left\lfloor\frac{r^2(T_1^2-T_0T_2)}{T_0T_1}\right\rfloor\right)=rg}.
$$
取 $1,q,p$ 便恢复 $g,Y,X$，包括 $q=1$。若 $R$ 自身是整数平方已经矛盾。固定 $k,p,q$ 时，$D_{j+2}=(p^{-2}+q^{-2})D_{j+1}-(pq)^{-2}D_j$，故一旦给出 $a$，所有归一化的系数都已确定。

## 3. 五个系数、严格单侧误差和任意次幂

### 一次有理修正

记 $c=T_3/T_1,\ d=T_4/T_1$，定义
$$
 F(x)=a\left(1-\frac b x+\frac c{x^2}-\frac d{x^3}+\frac{Kd}{4x^4}\right),\qquad
 U=R+\frac{F(R)-R}{1-F'(R)}.
$$
这些量只需有理数四则运算。由 $0\le c_4\le T_5/s$ 和 (2) 有
$$
 0\le F(s)-s=\frac a{s^4}\left(\frac{Kd}4-\frac{s c_4}{T_1}\right)
 \le \frac{a z^4}{24}.
$$
对 $x\ge s$，
$$
 \frac{x^2F'(x)}a=b-\frac{2c}x+\left(3-\frac Kx\right)\frac d{x^2},\qquad
 -\frac{x^3F''(x)}{2a}=b-\frac{3c}x+\left(6-\frac{5K}{2x}\right)\frac d{x^2}.
$$
由 $c\le Kb/2,\ d\le Kc/3,\ K/x\le z<1/8$，两式均在 $(0,b]$。特别地 $F'(R)\le z/(1-z)<1/7$。严格凹性与 §2 的误差给出
$$
 0<F(R)-(R-s)F'(R)-F(s)
 \le\frac{ab}{s^3}(R-s)^2
 \le a z^4\frac z{(1-z)^2}<\frac{a z^4}{6}.
$$
相加并除以 $1-F'(R)$，用 $a\le8s/7$ 得
$$
 0<U-s<\frac5{18}s z^4<\frac{10}{729q^2}<\frac1{72q^2}. \tag{3}
$$
当 $h=2,3$ 时 $d=0$，切线余项仍严格为正。若将 $Kd/4$ 直接删去，截断误差可为负，不能照搬单侧取整。

### 分母、联合整除和同一方向的所有中心乘积

记 $M=72q^2$。由 (3)，$U$ 的既约分母严格大于 $M$，否则它大于整数 $s$ 却相距不足一个分母单位。更强地，该分母大于 $18q^2Y^6/(5S^4)$。对任意整数 $0\le v\le M$ 有 $\lfloor vU\rfloor=vs$。同时取 $v=p^2,pq,q^2,(p+q)^2,(p-q)^2$ 得 $X^2,XY,Y^2,(X+Y)^2,(X-Y)^2$。单次就能算出 $s_0=\lfloor U\rfloor$，它必须是平方，且须满足 (3) 的更强精度。

对任意 $1\le v\le M$ 和任意整数 $b_0,N$ 有
$$
 N\mid vs+b_0
 \quad\Longleftrightarrow\quad
 \exists j\in\mathbb Z,\quad 0<vU+b_0-Nj<v/M . \tag{4}
$$
因为减去 $v(U-s)$ 后得到绝对值小于 1 的整数。此式包括 $N=0$，负系数可整体变号。所有检验都在同一个 $U$ 上执行。例如 $\tau_i^2$ 对应的正反乘积为 $(X^2-\tau_i^2)/4$，故 $N$ 整除这个乘积恰好对应 (4) 中 $(v,b_0,N')=(p^2,-\tau_i^2,4N)$。换成 $q^2$ 处理另一段。对未配对的线性因子，先由 §2 恢复中心再验。平方同余本身不能恢复带符号的剩余类。

### 任意阶共同读取

记 $\sigma_i=T_{i+1}/T_1$。任取偶数 $l\ge4$，用
$$
 F_l(x)=a\left(\sum_{i=0}^{l-1}(-1)^i\sigma_i x^{-i}
                  +\frac{\sigma_{l-1}K}{l x^l}\right).
$$
仍有 $0\le F_l(s)-s\le az^l/l!$，因为 $0\le sc_l\le T_{l+1}$。由 (2)，导数及二阶导数的各项绝对值递减。二阶从第 $i$ 项到下一项的比至多 $(i+2)z/[i(i+1)]$，末项同样成立，遇零后全零。故仍有上文的单调、严格凹性和导数界。对任一 $V>s$ 在 $V$ 作一次同样的切线修正为 $V'$，有
$$
 0<\frac{V'-s}s\le\frac{z^l/l!+z((V-s)/s)^2}{1-2z}.
$$
令 $V_1=U$。对二幂 $w$，从 $V_w$ 用 $l=8w$ 得 $V_{2w}$。归纳得
$0<(V_w-s)/s<z^{4w}/(3w)$，因为 $(4/3)(1/(8w)!+1/(72w^2))<1/(6w)$。对所有 $1\le r\le w$，用二项展开及 $X^2z^4<64/81$ 得
$$
 0<(p^2V_w)^r-X^{2r}<\frac{X^{2r}z^{4w}}{3-z^{4w}}<1/2 .
$$
换成 $q$ 或 $1$ 也成立。这里只保证每个有限阶能选同一次读数，完整无限序列由同一个 $g$ 给出。

### 整张矩阵、正反窗口和任意删项

令 $1\le j\le 2w$。每个因子独立任取 $r_i\in\{p,q\}$ 与 $t_i\in\{1,\dots,k\}$，可重复。定义
$$
 W(x)=\prod_{i=1}^j\frac{r_i x+2t_i-k-1}{2}.
$$
$W(g)$ 是两段中任意混选成员的整数乘积。对 $x\ge g$，每个因子正且至多 $px$，导数至多 $p$。由乘积求导
$0<W'(x)\le j p(px)^{j-1}$。记 $\delta=(V_w-s)/s$，则
$$
 0<W(\sqrt{V_w})-W(g)
 \le X^j((1+\delta)^{j/2}-1)
 \le X^{2w}\frac{z^{4w}}{3-z^{4w}}<1/2 .
$$
于是**同一次** $V_w$ 对所有这样的乘积都可向下取整，等价地对每个整数 $N$，
$$
 N\mid W(g)\quad\Longleftrightarrow\quad
 \exists t\in\mathbb Z,\quad 0<W(\sqrt{V_w})-Nt<1/2 .
$$
乘积差上界也有纯代数证明。若 $0\le f_i\le A,\ 0\le g_i-f_i\le B-A$，则
$\prod g_i-\prod f_i\le B^j-A^j$。添入一项后，增量至多为 $(B-A)B^j+A(B^j-A^j)$，归纳即得。这里取 $A=pg,B=p\sqrt{V_w}$，恰为上述幂差。[RayMixedRead](../LeanSmallProblems/Erdos677/RayMixedRead.lean) 采用此法。

空积单独取 1。取 $w\ge k$ 即同时覆盖两段的全部子集，包括中间项、不对称删项、单格的两个端点乘积和任意窗口。任意方向族若要重复使用同一位置，按总次数选择 $w$ 即可。整式只在二次扩张中求值，成对保留正反因子时只需有理运算。恢复原始成员后可逐位计算公因数矩阵、周期损失和最小公倍数。此处恢复的是已有区间所决定的量，任意人为指定的分配矩阵仍需相容性检验。

### 反向判据

给定真实区间、$k\ge4,\ 4Y\ge 2k^2+k,\ p\le4q,\ D_0>0$，取二幂 $w\ge k$、$\eta=sz^{4k}/(3k)$。则碰撞**当且仅当**迭代到 $V_{2w}$ 定义良好且 $V_w,V_{2w}$ 均在 $(s,s+\eta)$ 中。正向已证。反向此时 $F_{8w}$ 是完整展开，记为 $f$。在 $[s,V_w]$ 上，$0<f'\le ab/s^2$ 的证明不依赖碰撞。用切线等式及中值定理，
$$
 |s-f(s)|\le2(1+ab/s^2)\eta .
$$
有 $T_0 s^h(1+ab/s^2)\le BY^k(1+z^2)$，因为 $T_2s^{h-2}\le BY^k S^2/Y^4$。逐素数幂计数，长度 $k$ 中每层承载数减一的正部至多为该层在 $(k-1)!$ 中的贡献，故周期损失整除 $(k-1)!$，从而 $B\le(k-1)!$。于是 (1) 中整数和的绝对值
$$
 T_0s^{h-1}|s-f(s)|<4(k-1)!\,Y^k z^{4k}/(3k)<1 .
$$
最后用 $(k-1)!Y^k z^{4k}\le[128/(1296k)]^k$。因此该和等于零。这个充要条件到了高阶会用到完整系数，并未降低每个具体区间的判等难度。它说明精度怎样随高度改变才足以反推原式。

## 4. 同一尺度的短偏移表

设 $k\ge4$。沿用[长度分母](erdos677-unified.md)中的记号 $L_*=\operatorname{lcm}_i\tau_i,\ C_i=L_*/\tau_i,\ H=\sum C_i^2$。这里的 $H$ 与 §1 的 $S$ 用相反的权。定义
$$
 L_2=\begin{cases}
 \operatorname{lcm}\{\tau_i:3\tau_i<k\}& k\text{ 偶},\\
 \operatorname{lcm}\{\tau_i:2\tau_i<k\}& k\text{ 奇},
 \end{cases}\qquad D_{\rm peak}=L_*/L_2 .
$$
这正是把原长度换成偶数时的 $2\lfloor(k+2)/6\rfloor$、奇数时的 $2\lfloor k/4\rfloor+1$ 后的偏移最小公倍数。它计算每个素数的次高指数，允许最高指数并列。因为任意两种不同偏移的公因数 $\gcd(\tau_i,\tau_j)$ 在短表内，而短表每项 $u$ 都和其另一个倍数同时出现在长表。

因此
$$
 \forall i\ne j,\ D\mid C_iC_j\quad\Longleftrightarrow\quad D\mid D_{\rm peak}.
$$
正向用 [RayPairAuto](../LeanSmallProblems/Erdos677/RayPairAuto.lean) 的无平方因子结论。对短表每个 $u$，利用另一倍数知 $D\mid(L_*/u)^2$，故 $D\mid L_*/u$。反向用 $\gcd(\tau_i,\tau_j)D\mid L_*$ 和 $\operatorname{lcm}(\tau_i,\tau_j)\mid L_*$ 相乘。

置 $V=L_*/\gcd(L_*,g),\ D_{\rm act}=D_{\rm peak}/\gcd(D_{\rm peak},V)$。沿用[联合模数](erdos677-joint-pin.md)的可用性、最大可用因子 $D_\star$ 与 $gt=G=\mathrm{spanCap}$。对真实碰撞、$D\mid D_{\rm peak}$，[RayPeakForce](../LeanSmallProblems/Erdos677/RayPeakForce.lean) 证明
$$
 (D,V)=1\quad\Longleftrightarrow\quad D\text{ 可用且 }(D,t)=1.
$$
由此 $D_{\rm act}\mid D_\star\mid D_{\rm peak}$。在这两个端点之间按整除序取任意 $D$，
$$
 \boxed{ b(g,D)=\frac{(gD)^2}{\gcd((gD)^2,L_*^2H)}
 =\frac{g^2}{\gcd(g^2,L_2^2H)}=:b_\star .} \tag{5}
$$
确实，从 $D_{\rm act}$ 增加的每个素因子均在 $V$ 中，增加的一次指数仍由 $L_*$ 吸收。代入 $D_{\rm peak}$ 即得。联合使用 §3 便可把 $g^2$ 直接换成 $\lfloor U\rfloor$。最大分母等于 1 当且仅当 $g^2\mid L_2^2H$，等价于
$g\mid L_2\prod_\ell\ell^{\lfloor\nu_\ell(H)/2\rfloor}$。若某素数在偏移表仅有一个最高层承载项，则该素数不整除 $H$。这一支的 $g$ 不能吃满该最高层。尚未排除这一支。

## 5. 模数恢复究竟测量哪个差

此节在真实区间上操作，先不假定碰撞。任取 $gt=G,\ t>0$，置 $x=t^2$，用新的多项式变量 $Z$，将
$$
 Bq^\epsilon\prod(q^2G^2-\tau_i^2 Z)-
 Ap^\epsilon\prod(p^2G^2-\tau_i^2 Z)=c_0'F_0(Z)
$$
分解为内容与本原部分。用 $AL_m=BL_n$ 及逐对代入，有
$$
 g^\epsilon c_0' F_0(x)=v(M_n-M_m),\qquad
 v=2^\epsilon(4t^2)^h A L_m,\quad u=g^\epsilon|c_0'| .
$$
设 $Ap^k<Bq^k$，故 $u,v>0$。对任何 $N\ge0$，
$$
 N\mid F_0(x)\quad\Longleftrightarrow\quad
 \frac{uN}{\gcd(uN,v)}\mid M_n-M_m. \tag{6}
$$
这是带权整除的消去公式，$N=0$ 对应精确相等。

现在取 $k\ge2,\ n<m,\ G=\mathrm{spanCap}$。每一组读数用可用 $D$，$0<M\mid S_D,\ (M,x)=(M,R_D)=1,\ N=M^{2^j}>x$。由本原多项式的线性尾项与 [RayLiftFinite](../LeanSmallProblems/Erdos677/RayLiftFinite.lean)，该次读数等于 $x$ 恰好等价于 (6) 左侧。对任意有限族，包括空族，再加一个已知 $E\mid M_n-M_m$，取
$$
 Q=\operatorname{lcm}\left(E,\left\{\frac{uN}{\gcd(uN,v)}\right\}_{\text{各读数}}\right).
$$
**所有读数同时通过当且仅当 $Q\mid M_n-M_m$。** 可以只取 $E=1$。同一输入上无限多个检验若其有限子族的联合正模数无界，只能有 $M_n=M_m$。若有界，则全体最小公倍数已由某个有限子族取得。这里固定的是同一对区间。

在 §1 的截断中用底数 $(pG)^2,(qG)^2$、偏移 $\tau_i^2t^2$、权重 $Ap^\epsilon,Bq^\epsilon$，记所得截断为 $Z_j$。若存在 $r\ge0$ 使
$$
 -vQ<g^\epsilon Z_{2r+1}\le g^\epsilon Z_{2r}<vQ ,
$$
则所有读数通过当且仅当碰撞。理由是 $v(M_n-M_m)$ 夹在中间两个数之间，区间内唯一的 $vQ$ 倍数为零。[RayReadCut](../LeanSmallProblems/Erdos677/RayReadCut.lean) 也覆盖只含指定非零倍数和不含倍数的情形。这与 §3 反向判据共享整数间距原理，所用的余项界、已知模数不同。

## 6. 不能合并掉的条件与独立路线

* [真实区间反例族](erdos677-local-block.md)固定任意奇 $k\ge5$、$A:B=1:2$、共同尺度、上限、互补平方及最大单位块。任给有限提升轮数，存在任意高的真实区间让全部可用块的每个非平凡约数在该精度通过，足够高精度时下一轮最大块失败。方向随精度改变。这些区间违反双侧实数界。故固定轮数的局部排除设想失效，保留 §2–3 的读数后是否仍能造出假阳性尚未确定。
* [公因数位置与倒数和](erdos677-reciprocal-sieve.md)只需单侧整除 $M_m\mid M_n$。令 $\lambda=\log(m/k)$。当 $\lambda\ge2048$ 时，纸笔推出 $m>k^3/(2^{22}\lambda^2)$ 和 $m-n>k^2/(2^{11}\cdot4e\lambda)$。当 $\lambda\ge4096$ 时进一步加强。关键是不同块一旦有短频率，其后所有实际公因数的承载项都在同一个方向。其余块用倒数相位计数。这条路线给出了有明确起点的强化界，渐近阶仍弱于[六频法](erdos677-sums.md)。
* 两者与取整法有直接联系。单侧高度界越强，(3) 中的分母下界就越大。即使固定 $k$，它也按 $q^2Y^6$ 增长。局部构造则说明只放大提升轮数且放任方向改变，无法替代这种约束。高阶相容本身也能在真实等式成立时自动满足，不能当作矛盾。

## 7. 核验、查重和原题对齐

* [RayRound](../LeanSmallProblems/Erdos677/RayRound.lean) 的 three_coefficients 以正系数、前两次综合除法等式、$c_2\ge0$、$3sc_2T_1\le2T_2^2$、$4qg\ge2k^2+k$ 和 $6q^2T_2\le k^3T_1$ 为输入证明 §2 的整数恢复公式。[RayTangent](../LeanSmallProblems/Erdos677/RayTangent.lean) 从给定切线余项、斜率、函数值界及高度后果推出单侧精度、分母、取整和仿射整除。[RayMixedRead](../LeanSmallProblems/Erdos677/RayMixedRead.lean) 从逐因子增量界和幂差精度推出任意有限混选乘积的取整和整除。前文从碰撞验证这些输入及任意阶切线扩展为纸笔。
* [RayShortLcm](../LeanSmallProblems/Erdos677/RayShortLcm.lean)、[RayPeakForce](../LeanSmallProblems/Erdos677/RayPeakForce.lean)、[RayShortBlock](../LeanSmallProblems/Erdos677/RayShortBlock.lean) 覆盖 §4 的核心等式。[RayResidual](../LeanSmallProblems/Erdos677/RayResidual.lean)、RayLiftFinite、[RayReadTransfer](../LeanSmallProblems/Erdos677/RayReadTransfer.lean)、RayReadCut、RayCut 和 [RayScaledCut](../LeanSmallProblems/Erdos677/RayScaledCut.lean) 覆盖 §5 的有限族结论。[RaySieveLock](../LeanSmallProblems/Erdos677/RaySieveLock.lean) 只覆盖短频率确定方向、尾段计数和频率间距。§6 的解析估计及局部构造为纸笔。
* 本轮对照[文献记录](erdos677-literature.md)、本地 formal-conjectures 的 677 陈述、Danesh–Bianchetti 定理 26 和库内交错截断。该定理也用中心配对并对归一化乘积等式构造关于公因数平方的多项式，给出常数项整除。其变量来自两个中心的线性组合。§1 复用了同一奇偶分解，§2–3 则控制前端系数决定的实根误差。已有素数间距结果通过[二次下界](erdos677-low-gap.md)接入。这里没有作原创性认定。
* 真实碰撞给出真实周期系数及高度，继而确定 $s_0=\lfloor U\rfloor$，由 $s_0$ 同时确定中心、短表分母和所有读数。仍需证明每一组 $k,A,B,p,q$ 都在某一步失败。真实系数的重新计算、间距、奇偶、方向、周期、(4) 以及 (5) 的分支均不可随意丢掉。没有给出所有方向的统一排除。
* 下一步优先研究对 $U$ 的有理分母和余数的**联合**限制。若 $U=N/D$ 既约，要求 $0<N-Ds_0<5DS^4/(18q^2Y^6)$，且 $s_0$ 为平方。单位块为 1 时另有 $s_0\mid L_2^2H$。有非平凡单位块时，(6) 与删项模数可合并，但必须给出独立的非零性或精度矛盾。若这些整除只重复原方程，应回到单侧筛，争取使实际方向总数的上界低于必要承载量。高阶计算可作判等证书，优先级低于直接排除。
