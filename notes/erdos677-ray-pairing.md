# Erdős 677 · 实际比例和检验方向为什么指向同一个问题

2026-12-29。接[有理倍带的高度限制](erdos677-rational-height.md)和[用四个方向恢复共同整数](erdos677-rational-fan.md)。用户提出把两条路线看成同一个多变量问题，追查它们共享的结构、各自保留的信息和合用后的闭合能力。下文是据此进行的推导和 Lean 形式化。原始 [#677](https://www.erdosproblems.com/677) 仍未证完。

设 $k\ge1$，$x,y$ 为非负整数，$X=(x,x+k]\cap\mathbb Z$，$Y=(y,y+k]\cap\mathbb Z$，记
$$
 A=\operatorname{lcm} X,\quad B=\operatorname{lcm} Y,\quad G=\gcd(A,B),
 \qquad U=B/G,\quad V=A/G,\quad L=L_k=\operatorname{lcm}(1,\dots,k).
$$
原题还要求 $x+k\le y$，需证 $UV>1$。两种做法都在研究**同一素数幂在两段的最高出现位置**。前者用真实比例控制这些位置，后者从各种线性差反推同一幂层是否真的存在。只恢复 $G$ 还缺少哪部分幂层只在一边出现的信息。

## 1　先保留格子，再比较两种读数

取 $(i,j)\in X\times Y$，记 $g=\gcd(i,j)$，写成 $(i,j)=g(b,a)$，$\gcd(a,b)=1$。实际比例 $a/b$ 由这格决定，检验方向 $u/v$ 可以独立选取。最基本的两个恒等式为
$$
 |ui-vj|=g|ub-va|,\qquad
 \gcd(ui,vj)=g\gcd(ub,va).
$$
若 $u,v$ 互素，后一式的第二因子为 $\gcd(u,a)\gcd(v,b)$。按实际比例合并，令 $C_{a,b}$ 是该线上所有 $g$ 的最小公倍数。下列最小公倍数都只取实际出现的比例。
$$
\begin{aligned}
 D_{u,v}&=\operatorname{lcm}_{i,j}|ui-vj|
         =\operatorname{lcm}_{a,b} C_{a,b}|ub-va|,\\
 W(u,v)&=\gcd(uA,vB)
         =\operatorname{lcm}_{a,b} C_{a,b}\gcd(ub,va),\\
 G&=\operatorname{lcm}_{a,b}C_{a,b},\quad
 A=\operatorname{lcm}_{a,b}bC_{a,b},\quad B=\operatorname{lcm}_{a,b}aC_{a,b}.
\end{aligned}\tag{1}
$$
逐格等式和矩形合并见 [RayBind](../LeanSmallProblems/Erdos677/RayBind.lean)，按直线分组是纸笔推论。这里 $W$ 始终带两个系数，另用 $P=G/L$ 表示除去低层后的共同部分，避免与旧稿中的全表乘积混淆。

若 $u/v$ 恰好是实际比例，$D_{u,v}=0$，这个整数被每个模数整除。高度法利用的恰是使差为零的那些位置。原先的四方向方法允许每个方向独立找格，专门消除由换格产生的误判。若保留同格信息，则可以直接算 $W$。任取 $c,d,s,t$ 满足 $ds=ct+1$，有
$$
 \gcd\bigl(|uc i-vd j|,|us i-vt j|\bigr)=\gcd(ui,vj).
$$
因为系数矩阵可逆且逆矩阵也是整系数。先逐格取公因数，再在矩形上取最小公倍数，就得到 $W(u,v)$。两个方向例如 $(c,d)=(1,1)$ 和 $(s,t)=(2,1)$。缩放后的系数对不一定互素，擅自约分可能改变读数。这里需要逐格的差，不能只拿两个已汇总的 $D$ 代替。

### 删去中心后有一个精确分界

以两个 $q$ 的倍数 $I,J$ 为中心，取整数矩形 $[I-h,I+h]\times[J-t,J+t]$，两侧左端为正，删去中心一格。对任意 $q\ge1$ 和任意 $0\le l<r$，
$$
 \boxed{\quad
 \forall\,u/v\in(l,r)\ \text{既约正分数},\
 \exists\, (i,j)\ne (I,J)\ \text{在矩形内},\quad ui\equiv vj\pmod q
 \quad\Longleftrightarrow\quad q<(h+1)(t+1).\quad} \tag{2}
$$
当 $q$ 小时，给 $[0,h]\times[0,t]$ 中每个整点 $(a,b)$ 按 $ua+vb\bmod q$ 着色。两点同色，取坐标差、翻转第二坐标的符号，再加回中心。反过来用 $(1,h+1)$，中心外的差值相对中心的变动绝对值至多 $(h+1)(t+1)-1$，且不能为零。由 [RationalProfile.lift 和 complete](../LeanSmallProblems/Erdos677/RationalProfile.lean)，可把这个方向移到指定开区间而保持模 $q$ 的全部格子命中。

若 $q>\max(h,t)$，中心本是唯一两坐标都被 $q$ 整除的格子。这时取同格的两个行列式为单位的方向就能检出删除。取 $q=p^e$ 时还可将命中等价地读成最小公倍数被 $q$ 整除。一般合数只主张逐格同余版本。详见 [RayMask.sharp、detect](../LeanSmallProblems/Erdos677/RayMask.lean)。

例如 $k=5,\ X=[19,23],\ Y=[26,30],\ q=7$。删掉 $(21,28)$ 后，所有方向在模 7 上仍分别命中，因为 $7<9$，同格双方向却能检出缺失。取 $h=t=2^n\ge4,\ q=h^2,\ I=(h+1)q,\ J=(h+2)q$ 得到任意大的不相交连续区间实例。这里仅比较某一层的命中与否，未声称删除前后全部整数读数相等。原四方向结论以完整矩形为前提。

## 2　缩放方向可以读到的全部信息

对任意互素正整数 $u,v$，
$$
 \boxed{W(u,v)=G\gcd(u,U)\gcd(v,V).} \tag{3}
$$
约掉 $G$ 后需算 $\gcd(uV,vU)$。按素数分解，$\gcd(u,v)=\gcd(U,V)=1$ 只留下两项交叉公因数。对固定输入，**任意正实开区间中的 $W/G$ 恰好取遍 $UV$ 的全部正因子**。给定 $a\mid U,b\mid V$，把方向 $a/b$ 按模 $UV$ 移入开区间。比较两条坐标轴上的同余命中即可得 $\gcd(u,U)=a,\gcd(v,V)=b$。见 [RayScale](../LeanSmallProblems/Erdos677/RayScale.lean)。该结论允许任意大的方向系数，未保证该方向含真实格子。只约束实数比例的精度无法代替高度法对系数大小的控制。

改用真实格子的既约比 $(a_z,b_z)$。任取一组格子 $E$，要求每行每列至少出现一次。对 $k\ge2$，
$$
 \gcd_{z\in E}W(a_z,b_z)=G,\qquad
 \operatorname{lcm}_{z\in E}W(a_z,b_z)=\operatorname{lcm}(A,B). \tag{4}
$$
上端点来自 $\operatorname{lcm}(i,j)=a_z i=b_z j\mid W(a_z,b_z)\mid\operatorname{lcm}(A,B)$。下端点来自 $G\mid W$ 且 $W$ 同时整除 $jA$ 与 $iB$。两段各自所有项的最大公因数都是 1。沿对角线相邻两格，直接相减已经得到下端点。因此**相等当且仅当任意给定的行列覆盖上的读数为常数**。若取主对角线，原题等价于至少一对相邻读数不同。见 [RayPairing.cover、adjacent、flat_iff](../LeanSmallProblems/Erdos677/RayPairing.lean)。$k=1$ 时两段各有一项，原题由严格顺序成立，不使用下端点公式。

## 3　固定实际比例后，所有缩放高度等式的精确边界

固定一条实际比例 $a/b$，在 $ai=bj$ 上有 $(i,j)=(bg,ag)$。由 [ExactRay.segment](../LeanSmallProblems/Erdos677/ExactRay.lean)，所有这些 $g$ 恰是一个连续区间。取 $H$ 满足
$$
 a(x+k)\le b(y+1)+H,\qquad b(y+k)\le a(x+1)+H.
$$
这就是 $|ai-bj|\le H$ 对整张表成立的端点形式。任给 $u,v\ge1$ 和满足 $u\mid aT,\ v\mid bT$ 的正整数 $T$，记 $S=\gcd(ub,va)$。有
$$
 \boxed{W(u,v)=\operatorname{lcm}\bigl(S C_{a,b},\gcd(W(u,v),T L_H)\bigr).} \tag{5}
$$
在线上，缩放后的格子公因数恰为 $Sg$。在线外，这个公因数整除 $T|ai-bj|$，从而整除 $T L_H$。用式 (1) 合并。最小可用的 $T$ 为
$$
 T_0=\operatorname{lcm}\left(\frac{u}{\gcd(u,a)},\frac{v}{\gcd(v,b)}\right).
$$
若 $u,v$ 互素，$S T_0=uv$。这给出两种极端读法，$(u,v)=(1,1)$ 恢复原来的高度分解，$(u,v)=(a,b)$ 把线上贡献精确放大 $ab$ 倍，两者均可取 $T=1$。最小值公式是直接整除推论。

**判定这族论证能否闭合。** 假设碰撞，则每个互素方向都必须有 $W(u,v)=G$。只在式 (5) 中作此代换，所得整族测试满足
$$
 \boxed{\quad
 \text{该线对全部允许的 }H,u,v,T\text{ 通过代换后的 (5)}
 \ \Longleftrightarrow\ ab C_{a,b}\mid G.\quad} \tag{6}
$$
必要性取 $(u,v,T)=(a,b,1)$。充分性来自 $S\mid ab$ 和无须碰撞就成立的 $G=\operatorname{lcm}(C_{a,b},\gcd(G,L_H))$。因此再增加方向或同时用所有系数规模，也不会从这一族等式中得到第二项独立限制。这里没有把真实的 $W(u,v)=G$ 直接作为检验输入。实际去计算任意 $W$ 属于式 (3) 的另一种任务。

**单线的失败族。** 取 $n\ge1$，$X=\{2n+1,2n+2\}$，$Y=\{4n+2,4n+3\}$。二倍线的 $C=2n+1$，$2C$ 同时整除两段最小公倍数。该线通过全部代换后的检验，且 $A<B$。这族起点无上界，未声称满足全表大小。**所有实际比例**都通过 (6)，则每格的 $\operatorname{lcm}(i,j)$ 都整除 $G$，所以 $A=B$。反向由相等立即成立。见 [RayHeight.joint、collapse、all_iff、one_ray](../LeanSmallProblems/Erdos677/RayHeight.lean)。

有一个更清楚的线外表述。将整条实际比例删去，令剩余各格 $g$ 的最小公倍数为 $N_{a,b}$，空集取 1。由 $G=\operatorname{lcm}(C_{a,b},N_{a,b})$，
$$
 ab C_{a,b}\mid G
 \quad\Longleftrightarrow\quad
 ab\mid N_{a,b}/\gcd(N_{a,b},C_{a,b}). \tag{7}
$$
这条等价是纸笔推论，和[此前的独占层删除公式](erdos677-exclusive.md)相容。它说明要在哪一步找到独立的矛盾。若 $p\mid ab$，线外必须有一格同时带着至少 $p^{v_p(C_{a,b})+v_p(ab)}$。各条线不能自由挑选线外素数幂，它们必须来自同一对起点。对真实格表，找出至少一条线不满足 (7) 仍是原题的全部难点。

**为什么逐素数的严格上升不能直接给全局递降。** 令 $n\ge2$，$X=\{n,n+1\}$，$Y=\{n(n+1),n(n+1)+1\}$。到晚段首项的两条线分别有 $(a,b,C)=(n+1,1,n)$ 和 $(n,1,n+1)$，线上各只有一格。两线单靠对方就能补齐式 (7) 的全部要求。沿第一条线选 $p\mid n+1$，可由第二条线提供这部分增长，在反向选 $p'\mid n$ 又回到第一条。于是即使两条线都通过了整族检验，同一对真实区间也允许换素数后形成二环。这里 $G=n(n+1)$，晚段末项直接失败。若继续用递降，必须把不同列的共同约束或别的全局量纳入，不能要求每一条独立的补足关系都严格推进。此例为纸笔推导。

## 4　从真实分数出发，精确分离重复层

这一节给出不预先输入 $G,A,B$ 的计算。它说明系数本身可以怎样读出缺额。暂取任意两列等长正整数，可有重数。配对 $m$ 是把两列按某个双射配成 $k$ 对。记
$$
 P_m^+=\prod_{(i,j)\in m}\frac{j}{\gcd(i,j)},\qquad
 P_m^-=\prod_{(i,j)\in m}\frac{i}{\gcd(i,j)},\qquad
 D(s,t)=s/\gcd(s,t).
$$
此处 $(i,j)$ 表示配对的两个整数值，重数按位置计。定义 $X_r$ 为至少在 $r$ 个位置出现的全部素数幂的最小公倍数，$Y_r$ 同理。逐素数看，$v_p(X_r)$ 是 $X$ 各项指数中第 $r$ 大的值。特别地 $X_1=A,Y_1=B$。有
$$
 \boxed{\gcd_m P_m^+ = \prod_{r=1}^k D(Y_r,X_r)
 =U\prod_{r=2}^k D(Y_r,X_r).} \tag{8}
$$
反向交换两列。

**为什么配对能消去位置。** 对固定 $p$，把两列各自按 $v_p$ 降序配对。在每一个 $q=p^e$ 层，有 $q$ 的位置都是前缀，两列同时命中数恰达两个计数之小者。故同一配对同时最大化这一素数的全部共同层数。对每个 $p$ 都可以这样做，配对允许依赖 $p$。因此 $\prod_{(i,j)\in m}\gcd(i,j)$ 在全部配对上的最小公倍数是 $\prod_r\gcd(X_r,Y_r)$。它同 $P_m^+$ 的积恒为 $\prod_{j\in Y}j$，取约数格中的对偶就得到 (8)。见 [RaySort](../LeanSmallProblems/Erdos677/RaySort.lean)、[RayCost](../LeanSmallProblems/Erdos677/RayCost.lean) 和此前的 [RepeatBase](../LeanSmallProblems/Erdos677/RepeatBase.lean)。Lean 中用两侧各自的排列表示一个配对，重复列出同一配对不影响结果。

**回到连续区间。** 令 $i^0=\gcd(i,L),\ j^0=\gcd(j,L)$，相同配对下的截断读数记为 $P_m^{0,+},P_m^{0,-}$。截断后第 1 层两边同为 $L$，其余各层不动，因为重复出现的素数幂必整除某个不超过 $k-1$ 的正差。所以
$$
 C_+=\gcd_m P_m^{0,+},\quad C_-=\gcd_m P_m^{0,-},\qquad
 \boxed{\gcd_m P_m^+=U C_+,\qquad\gcd_m P_m^-=V C_-.} \tag{9}
$$
更一般地，任意两列只需有一个正整数同时整除两列的最小公倍数，又被所有重复出现的素数幂整除，就可以用它代替 $L$。这是连续性提供的充分条件。见 [RayInterval.quotient、criterion](../LeanSmallProblems/Erdos677/RayInterval.lean)。

**与原有周期系数的关系。** 取 $n_z(q)=\lfloor(z+k)/q\rfloor-\lfloor z/q\rfloor$，$d=y-x>0$，$Z=x+y+k+1$。有
$$
 v_p(C_+)=\sum_{1\le e,\ p^e\le k}(n_y(p^e)-n_x(p^e))_+,\qquad
 C_+C_-\mid\frac{L}{\gcd(L,\operatorname{lcm}(k,d,Z))}. \tag{10}
$$
对 $q\le k$，两段至少命中一次，故去掉首层不改变差。同一层计数至多相差 1。若 $q$ 整除长度、间距或镜像中心和之一，该差必为 0。Lean 见 [RayLowMatch](../LeanSmallProblems/Erdos677/RayLowMatch.lean) 和 [Period.fixed_layer](../LeanSmallProblems/Erdos677/Period.lean)。

令 $f_x=\prod X/A,\ f_y=\prod Y/B$。由 (9) 或逐层相减，$C_+/C_-=f_y/f_x$。原来按 $f_y/f_x$ 约分的系数会把同一素数在不同幂层上的反向差消掉。此处连约掉的因子也保留了，且未超出原有预算。一个纸笔例子取 $k=13,\ x=6,\ y=6+4(L_{13}/9)$。这里 $L_{13}/9=40040$，$y\equiv2\bmod 9$。两段中的 3 倍数分别有 4、5 个，9 倍数有 2、1 个，其他底数的小幂层全部相同。因此 $C_+=C_-=3$ 而 $f_x=f_y$。改取 $y'=6+L_{13}$ 后，仍有相同的 $f_x,f_y$，但 $C_+=C_-=1$。这证明损耗本身不能恢复发生过的反向差，不声称两组输入的原题真假相反。

## 5　先除还是先合并，配对到底需要几组

现在取任意非空有限配对族 $\mathcal F$，允许重复。设
$$
 w_{ij}=\frac{\gcd(i,j)}{\gcd(i,j,L)},\quad
 M(S)=\prod_{(i,j)\in S} w_{ij},\quad
 E=\bigcup_{m\in\mathcal F}m,\qquad P=M(X\times Y)=G/L.
$$
$w_{ij}$ 即此前[矩阵的高层因子](erdos677-matrix.md)。每对不同格上的 $w$ 互素，每个超过 $k$ 的素数幂在每段至多出现一次。对每组配对，**先在组内做除法**，
$$
 Q_m^+=P_m^+/P_m^{0,+},\quad Q_m^-=P_m^-/P_m^{0,-}.
$$
都是整数。因为
$$
 Q_m^+=\frac{\prod_{j\in Y}j/j^0}{M(m)}
       =\frac{B/L}{M(m)}
       =U M((X\times Y)\setminus m).
$$
正反共用完全相同的漏格因子。由 $w$ 两两互素，合并后仍有
$$
 \boxed{\gcd_{m\in\mathcal F}Q_m^+=U M((X\times Y)\setminus E),\qquad
        \gcd_{m\in\mathcal F}Q_m^-=V M((X\times Y)\setminus E).} \tag{11}
$$
见 [RayFamily](../LeanSmallProblems/Erdos677/RayFamily.lean)，复用 [Signal.full_mass](../LeanSmallProblems/Erdos677/Signal.lean) 和 [Packets](../LeanSmallProblems/Erdos677/Packets.lean)。

* **双侧同组约分。** 只取一组，$Q_m^+/Q_m^-=U/V$，约成最简分数就得到两侧缺额。$A=B$ 等价于该组正反读数相等。任意非空同族的正反公因数约分也一样。[RayBalance](../LeanSmallProblems/Erdos677/RayBalance.lean) 证明这点。只比较比值时，各格的共同部分实际上全部相消，留下的仍是原有的乘积与损耗比。
* **只取单侧的最大公因数，直接输出该侧缺额。** 固定一张表时，式 (11) 准确当且仅当所有 $w_{ij}>1$ 的格子都被覆盖。若要不看起点就保证对所有区间正确，必须覆盖每格。漏掉 $(i,j)$，取大素数 $p>2k$，令 $x=p-i,\ y=2p-j$（此处 $i,j$ 是从 1 开始的位置），可使起点任意高，该格带有 $p$。一组配对只含 $k$ 格，至少需要 $k$ 组，恰好 $k$ 个循环平移就够。[RayCover.price、full、exact、missed、uniform](../LeanSmallProblems/Erdos677/RayCover.lean) 核验。这个下界只约束上述直接输出规则。
* **允许据数据选配对。** 对给定输入，在 $w_{ij}>1$ 的格上连边。若有边，所需组数正好是最大度 $\Delta$。下界看一个最大度顶点，上界用二分图边着色定理，把各颜色的部分匹配补成完美匹配。若无边，任取一组。此段为纸笔推论，使用了标准的 König 二分图边着色定理。下述最坏情形下界不需要该定理。

**即使只检验一侧整除，自适应最坏情形仍需 $k$ 组。** 加强[先前标记构造](erdos677-cuts.md)。给每格指定不同的大素数 $p_{ij}>k$，用中国剩余定理令 $x+i\equiv0\bmod p_{ij}$，并令 $x$ 任意高。求出 $A$。对每个标记素数 $p=p_{ij}$，要求 $y\equiv-j\bmod p^{v_p(A)}$，对 $A$ 的其余素数 $p$，要求 $y\equiv x\bmod p^{v_p(A)}$。再次用中国剩余定理，取 $y\ge x+k$ 任意大。所有 $A$ 的最高层在晚段都出现，故 $A\mid B$，$V=1$，每格却有 $w_{ij}\ge p_{ij}$。任何少于 $k$ 组的配对都漏掉某格，从而输出的反向公因数严格大于 1。该纸笔构造还可取 $y$ 大到使 $\prod Y>(k-1)!A$，故它不证明全表大小条件下的下界。选择同一组读双侧仍只需一组。

### 次序不能随意交换

对同一族 $\mathcal F$，记
$$
 D_m=\prod_{(i,j)\in m}\gcd(i,j),\quad D_m^0=\prod_{(i,j)\in m}\gcd(i,j,L),\quad
 D_*=\operatorname{lcm}_{m\in\mathcal F}D_m,\quad D_*^0=\operatorname{lcm}_{m\in\mathcal F}D_m^0 .
$$
本节的 $D_*$ 只表示配对交积的最小公倍数。若先把各组分别合并，最后除去低层，则
$$
 \frac{\gcd_{m\in\mathcal F} P_m^\pm}{\gcd_{m\in\mathcal F} P_m^{0,\pm}}
   =\left(\gcd_{m\in\mathcal F} Q_m^\pm\right) Z_\mathcal F,\qquad
 Z_\mathcal F=\frac{D_*^0 M(E)}{D_*},\qquad Z_\mathcal F\mid\gcd(D_*^0,M(E)). \tag{12}
$$
因为 $D_m=D_m^0 M(m)$，有 $D_*^0\mid D_*$，$M(E)\mid D_*$，$D_*\mid D_*^0 M(E)$。用式 (8) 的固定乘积对偶即可。见 [RayOrder](../LeanSmallProblems/Erdos677/RayOrder.lean)。这个误差只含不超过 $k$ 的素数，在正反两侧严格相同。当 $\mathcal F$ 是全部配对，逐素数排序能同时优化低层和高层，因此 $Z_\mathcal F=1$。只保证覆盖全表仍可能有 $Z_\mathcal F>1$。

**真实区间的反例。** $X=[2,4],Y=[12,14]$，$k=3$，$A=12,B=1092$，$U=91,V=1$。用全部循环平移。看模 2 即可，无须逐一计算配对。若要不损失最高的 2 幂层，必须把 4 与 12 相配。该平移把 2 与 13 相配，损失一个低层。若不这样配，最高层必损失。平移为零时，奇偶完全对应，低层无损，最高层恰损失一个。因此 $v_2(Z_\mathcal F)=1$。又 $M(E)=G/L=2$，所以 $Z_\mathcal F=2$。两种次序在单侧分别给出 $91$ 与 $182$，反向给出 $1$ 与 $2$。两侧相除都给出 $91/1$。这是单侧恢复的误差，不能据此断定双向判别也错。

## 6　同一族循环配对还能怎样利用起点信息

另一个问题是用部分完整行积、列积恢复起点。以下是受关于共用位置的交流启发得到的可变配对版本。取 $R_i=\prod_j w_{ij}$，$S_j=\prod_i w_{ij}$，各自总积为 $P$。**事先指定任意非零循环间隔 $t$，允许按读数再选平移。** 在模 $k$ 的位置中，必有 $d,i$ 使
$$
 (R_iR_{i+t})^k\ge P^2,\qquad (S_{i+d}S_{i+t+d})^k\ge P^2. \tag{13}
$$
把全部 $R_iR_{i+t}$ 乘起来得 $P^2$，故有一个不低于几何平均。对列同理，两个选中位置的差给出 $d$。行列总积不同时也能各用各的总积。[RayTwin](../LeanSmallProblems/Erdos677/RayTwin.lean) 核验了选择和整数高度内的唯一性。

若 $\prod Y\le N=(k-1)!G$ 且 $G>(k-1)!L^2$，则 $P^2>N$ 且 $x^k,y^k<N$。每个 $R_i$ 整除对应早段项，每个 $S_j$ 整除对应晚段项。两个不同行积互素，两个不同列积互素，故以上两对位置的**整排行积和列积**及 $G$ 在此高度内唯一确定两个起点。这里使用的是所选的四个边际乘积，两个交点的数值一般不足。这个选择允许改变配对，未证明事先指定一个配对仍只需两处。

有一点对闭合性尤其重要。真实行列取自同一对输入时，各组正确重建的起点必定一致。不同组返回矛盾的代表，可以排除一张抽象候选表，但不能仅凭重建的唯一性证明每张真实表都出现矛盾。

## 7　复盘与证明状态

* 真实比例记录哪条线的差为零以及线上全部公因数，检验方向记录哪条线的差被某个模数整除。同格与跨格的量词差由 (2) 量化。任意窄开区间可以有全部缩放读数，实际系数的大小仍控制 (5) 的代价。
* 用同一组数据保留两个方向，可以完全消去 (11) 的漏格因子和 (12) 的额外误差。这个好处同时解释了为什么它不自动产生矛盾。约分后没有剩下新的跨位置关系。恢复目标值的算法有限终止，不能据此推出目标值从不等于 1。
* 对高度法与方向法的这类合用，(6) 和 (7) 给出明确分界。一个可检验的后续目标是排除同一对起点上所有实际比例都能从其他比例补足 $ab$ 的可能性。需用共享的连续位置关系打破整除，单独加方向、给每个配对的代价做下界、或比较从同一真实输入正确还原的起点都没有给出这一步。区间条件中的全表大小仍不足以据本稿断定候选为空。

文中标明的 Lean 核心结论使用仓库自写陈述。按比例的有限分组、$T_0$ 的最小性、式 (7) 的约分、低层相消例子、循环配对次序反例、图的最大度表述、自适应下界的中国剩余构造以及式 (13) 对具体边际的代入是纸笔部分。没有新增数值搜索。此前的四方向结论只用于对照，不需要外部有效 abc 界、算术张量几何或新的未证猜想。

**核验记录。** 本轮 14 个新增模块共 107 条定理与引理。统一入口 `LeanSmallProblems.Erdos677.All` 构建通过。通过 `lmcp` 调用 `lean_diagnostic_messages`，各文件和统一入口的诊断均完整返回，均无诊断项。三批会话在返回结果后各有异步事件循环关闭提示，独立 Lake 构建不受影响。逐条 `#print axioms` 得 106 条仅用标准三公理，1 条无公理。没有一条依赖 `sorryAx`。基础文件中的原猜想仍有占位证明。
