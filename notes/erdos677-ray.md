# Erdős 677 的分母反解与统一计数

[Lean 提交](https://github.com/WSGMReallyAi/lean-small-problems/commit/99775dd0524a3659ba5dd724d3dad642382fc5f0) · [上轮两列判据](erdos677-root-compatibility.md) · [整次幂分支的纸笔上界](erdos677-fractional-tail.md)

## 1. 本轮回答什么问题

设 $k\ge3$，$m,n\in\mathbb N$，$m\ge n+k$。写 $M_a=\operatorname{lcm}_{1\le i\le k}(a+i)$，$P_a=\prod_{i=1}^k(a+i)$，$\ell_a=P_a/M_a$，$L_j=\operatorname{lcm}(1,\ldots,j)$，$A:B$ 是 $\ell_n:\ell_m$ 的最简正整数比。称 $M_m=M_n$ 为碰撞，等价于 $AP_m=BP_n$。引入

$$
x=2m+k+1=pg,\qquad y=2n+k+1=qg,\qquad
g=\gcd(x,y),\qquad K=k-1,\quad C=k^2-1 .
$$

下文 **$q$ 专指约分后的中心分母**。起点同余的模数改记 $Q$。问题是固定长度以后，能否只给同余类与一个正整数就恢复覆盖全部高度的候选，以及同时放开很多分母后，会剩下多少比例。

* 对任意 $Q$ 满足 $L_{k-1}\mid Q,\ Q\ge18K^4$，固定 $a,b\bmod Q$ 和 $q>0$，最多有一对碰撞起点。只需整数二分、取余及整数平方根即可确定唯一待检点，无须预先猜测高度带、近似分母或整数根符号。
* 当 $y\ge3K^2$，甚至只给 $k,A,B,q$ 就能恢复唯一待检点，起点剩余类也可以省掉。
* 固定 $k,A,B$，对任意 $T\ge1,H\ge1$，考虑 $T\le q<2T,\ g\ge H$。满足必要幂界的不同既约比例个数，及此范围内真实碰撞的起点对数，都不超过

$$
1+\left\lfloor\frac{8K^2}{H^2}\right\rfloor+
\left\lfloor\frac{4K^2}{H^2}\right\rfloor.
$$

特别地，$H=1$ 时上界为 $12K^2+1$，$H^2>8K^2$ 时上界为 $1$。对幂界候选计数的是比例，同一比例可以有许多尚未核验乘积的尺度。对真实碰撞直接计数起点对。上述结论已用 Lean 证明。

**局限。** 分母仍然无界，每一段内至多一组也允许有第一组。本轮没有证明所有分母都失败。长度 $1,2$ 已有独立证明。

## 2. 为什么暂时离开相邻系数

[ReciprocalScale](../LeanSmallProblems/Erdos677/ReciprocalScale.lean) 的一般结论适用于任意非空有限族。给定正整数 $H_0$，若每个 $x_iw_i=H_0$，则

$$
H_0=\operatorname{lcm}_i(x_i)\,\gcd_i(w_i).
$$

因此相邻等式 $(m+i)a_i=(m+i+1)a_{i+1}$ 强制 $a_i=tM_m/(m+i)$，其中 $t=\gcd_i a_i$。另一侧的尺度记作 $s$。若两侧有同一公共乘积，则

$$
t=\gamma M_n/\gcd(M_m,M_n),\qquad
s=\gamma M_m/\gcd(M_m,M_n),\qquad\gamma=\gcd(t,s).
$$

对任意两段，取 $H_0=\operatorname{lcm}(M_m,M_n)$ 即可令全部相邻关系成立，且 $\gamma=1$。真实删一项系数又满足 $t=A\ell_m=B\ell_n=s$。一旦要求同一公共乘积且 $t=s$，正好回到碰撞。只用相邻关系和 $\gamma=1$ 不能替代两侧各自的尺度条件。

据此改从连续乘积的对称配对寻找可以在等式检验前使用的严格界。另一路对系数比有有理整次根的分支形成了[独立的起点上界](erdos677-fractional-tail.md)，尚未形式化。

## 3. 从弦线界得到严格的平方区间

先允许 $x=pg,\ y=qg$ 未完全约分。固定 $A,B$，令 $\lambda=(B/A)^{2/k}$，$\mu=C/3$，$a_i=(2i-k-1)^2$，$W=x^2-y^2,\ F=y^2-K^2$。若 $AP_m=BP_n$，则 $\lambda$ 是 $1+W/(y^2-a_i)$ 的几何平均值，且 $\sum_i a_i=k\mu$。由 [RatioGap.adj_ratio_strict](../LeanSmallProblems/Erdos677/AdjustedRatio.lean) 与本轮 [RatioGap.chord_bound](../LeanSmallProblems/Erdos677/ChordBound.lean) 得

$$
1+\frac{W}{y^2-\mu}
<\lambda\le1+\frac{W(F+\mu)}{y^2 F}.
$$

前者用配对乘积的严格均值比较。后者将凸函数在 $[0,K^2]$ 上用端点连线控制，

$$
\frac1{y^2-a_i}\le\frac{F+a_i}{y^2 F},
$$

再用算术平均控制几何平均。由此 $\lambda q^2>p^2$。记

$$
R=\frac{\mu(\lambda-1)}{\lambda q^2-p^2}.
$$

左界给 $g^2>R$。右界给 $(\lambda q^2-p^2)(y^2-K^2)\le\mu(p^2-q^2)$。合起来得到

$$
0<q^2(g^2-R)\le K^2-\mu=\frac{2(k-1)(k-2)}{3}.
$$

程序完全不用实根。令 $t_0$ 为满足下面两条件的最小自然数，

$$
3q^2 t>C,\qquad
A^2(3p^2t-C)^k < B^2(3q^2t-C)^k .
$$

对真解，这两个条件同时成立等价于 $t>R$，故严格上端的整数化形式为

$$
\boxed{0\le 3(y^2-q^2t_0)<2(k-1)(k-2).}
$$

[RaySearch](../LeanSmallProblems/Erdos677/RaySearch.lean) 证明了比较条件的单调性和二分查找的正确性。若 $0<q\le p$ 且 $A^2(p^2)^k<B^2(q^2)^k$，则 $1+kCB^2(q^2)^k$ 是有效右端。[RayBound](../LeanSmallProblems/Erdos677/RayBound.lean) 直接在自然数中证明严格区间。若 $3q^2\ge2(k-1)(k-2)$，则 $g^2=t_0$。因此 $t_0$ 非平方即可排除该比例和这组系数的所有尺度。

## 4. 恢复过程不需要高度带

**给定比例。** 已知 $m\equiv a,\ n\equiv b\bmod L_{k-1}$，可由周期性确定 $A,B$。`onRay` 记录区间分离、同余和中心表示，`recover` 另以碰撞为假设。由于 $(k-1)(k-2)\le L_{k-1}$，上节区间中最多有一个 $y^2$ 满足

$$
y^2\equiv (2b+k+1)^2\bmod L_{k-1}.
$$

[RayRecovery](../LeanSmallProblems/Erdos677/RayRecovery.lean) 从 $q^2 t_0$ 向上取第一个符合剩余类的整数，称为目标数。碰撞时目标数必须为 $y^2$，于是 $g=y/q$，起点随即确定。目标数非平方、除不尽、中心奇偶不对等都会使反解失败。整数开方和整除在程序中取下整，所以必须回验解出的点。

**只给分母。** 由碰撞得 $p\le4q$。若 $qg^2\ge3K^2$，则

$$
A^2(p^2)^k<B^2(q^2)^k\le A^2((p+1)^2)^k.
$$

右端利用 $(p+1)^2\le(2p+1)(2q+1)$ 及 $(2q+1)K^2\le(qg)^2$，配合原始中心幂界即可。[RayNumerator](../LeanSmallProblems/Erdos677/RayNumerator.lean) 用二分找出 $p=\lceil q(B/A)^{1/k}\rceil-1$。严格号保留了恰为整数时的情形。

[RaySolve](../LeanSmallProblems/Erdos677/RaySolve.lean) 只用输入判断何时调用这个算法。给定 $Q$ 如第 1 节，$y_0=2(b\bmod Q)+k+1,\ x_0=2a+k+1$。有 $y_0\le y$ 且 $qx_0\equiv py_0\bmod 2Q$。

* 若 $4q y_0<2Q$，则 $py_0<2Q$，所以 $p=(qx_0\bmod 2Q)/y_0$。
* 否则 $36K^4\le2Q\le4qy_0\le4y^2$，得到 $qg^2\ge y\ge3K^2$，可以用上述二分。

[RayHigh](../LeanSmallProblems/Erdos677/RayHigh.lean) 再去掉高处的剩余类。当 $y\ge3K^2$ 时，$3q^2(2g-1)\ge2(k-1)(k-2)$，从而 $(g-1)^2<t_0\le g^2$。所以 $g=1+\lfloor\sqrt{t_0-1}\rfloor$，给定 $k,A,B,q$ 即可反解。

**接回整数根和两列检验。** 对任意可接受根 $z$，先解码为起点，再取这对起点的剩余类和分母。若本轮反解到另一个位置，RaySolve 中的 `root_reject` 证明每对相邻列都有失败格。反解一致时仍须检查剩余类、中心分母、幂界和两列检验。`passes_iff` 证明它们联合成立当且仅当该标签下存在真实碰撞。`all_denominators` 允许固定任何一对相邻列，量化 $a,b<Q$ 和 $q>0$ 即覆盖全部起点。


## 5. 整段分母一起计数

[RayCount](../LeanSmallProblems/Erdos677/RayCount.lean) 的计数只需幂界，甚至可在反解之前使用。对固定的 $A,B,k,T,H>0$，保留 $T\le q<2T,\ q\le p\le4q,\ \gcd(p,q)=1$ 且

$$
A^2(pH)^{2k}\le B^2(qH)^{2k},\qquad
B^2\big((qH)^2-K^2\big)_+^k\le A^2(pH)^{2k}
$$

的比例。下标 $+$ 表示负数取零。任一满足原始幂界且 $g\ge H$ 的候选，尺度由 $g$ 降到 $H$ 后仍满足这些不等式。两组这样的比例交叉比较给出

$$
\big((p'q)^2-(pq')^2\big)H^2\le (p')^2K^2.
$$

当 $q'\le c q$ 且 $p'q>pq'$ 时，分解平方差并用 $p'\le4q'$ 得 $(p'q-pq')H^2\le4cK^2$。差非正时同样成立。若集合非空，取分母最小的 $(p_0,q_0)$，两个方向分别用 $c=1,2$，便有

$$
-\left\lfloor4K^2/H^2\right\rfloor\le p q_0-p_0q
\le\left\lfloor8K^2/H^2\right\rfloor.
$$

中间的整数区分所有比例。若两值相同，约去与 $q_0$ 互素的 $p_0$，得到 $q\equiv q'\bmod q_0$。两分母之差的绝对值严格小于 $T\le q_0$，故分母相同，继而分子也相同。这就证明了第 1 节的计数界。

进一步，固定 $A,B$ 的两次碰撞有相同的连续乘积比。[RatioGap.strict](../LeanSmallProblems/Erdos677/RatioGap.lean) 说明 $k\ge2$ 时若 $n$ 严格增大，中心比例必严格增大。若 $n$ 相同且比例相同，$m$ 也相同。因此 `collision_count` 可以直接数不同起点对，完全不要求起点同余。

## 6. 联合逼近两种比例

[RayConvergent](../LeanSmallProblems/Erdos677/RayConvergent.lean) 采用 Mathlib 的 `Real.exists_rat_eq_convergent`。写 $\xi=\sqrt\lambda$，令

$$
X=3x^2,\quad T'=3y^2,\quad Y=T'-C,\quad
D_2=\gcd(X-C,Y),\quad p_2=(X-C)/D_2,\quad q_2=Y/D_2 .
$$

碰撞使两组比例同时从下方逼近，且在所有高度满足

$$
0< q^2(\xi-p/q)\le \frac{3K^2}{g^2},\qquad
0<q_2^2(\lambda-p_2/q_2)\le \frac{60K^4}{D_2^2}.
$$

**证明。** 由原始系数界 $1<\xi\le4$。第 3 节的上界给 $(\lambda-1)(y^2-K^2)\le x^2-y^2$，下界给 $x/y<\xi$。从而

$$
y^2(\xi-x/y)\le\frac{(\xi^2-1)K^2}{\xi+x/y}\le3K^2.
$$

对第二式，设 $a=3K^2-C,\ F'=T'-3K^2,\ E=\lambda Y-(X-C)$，则 $Y=F'+a$。将第 3 节的两界清分母，得到

$$
E>0,\qquad E(F'+C)\le(\lambda-1)Ca.
$$

利用 $0\le a\le2K^2$ 及 $Ca\le(3K^2)^2/4$，得 $CaY=CaF'+Ca^2\le4K^4(F'+C)$。故 $EY\le60K^4$。两式分别除以 $g^2,D_2^2$ 即得结论。

勒让德定理给出两条各自适用的推论，两者的公因数条件可同时使用。

* $g^2>6K^2$ 时，$p/q$ 必为 $\xi$ 的连分数渐近分数。
* $D_2^2>120K^4$ 时，$p_2/q_2$ 必为 $\lambda$ 的连分数渐近分数。$D_2\ge11K^2$ 已足够。

以上误差与渐近分数结论均已由 Lean 从碰撞推出。下面讨论去掉这两个公因数条件的方向，仅作纸笔推导。

### 6.1 小公因数时的有界系数表示

碰撞时 $\lambda$ 无理。否则由素因子指数，$B/A$ 是有理数的 $e$ 次幂，其中 $e=k/\gcd(k,2)$。$A,B$ 互素，$B>A$，由 $AB\mid L_{k-1}$ 可得 $2^e\le k-1$。但 $2^k>(k-1)^2$ 对 $k\ge3$ 成立（$k=3,4$ 直接成立，之后相邻平方的比小于二），矛盾。于是 $\xi$ 也无理。

对任意正无理数 $\alpha$，设既约 $P/R$ 满足 $R>0$ 且 $|\alpha-P/R|\le c/R^2$，记渐近分数为 $a_j/b_j$，取最后一个 $b_j\le R$，并置 $(a_{-1},b_{-1})=(1,0)$。由渐近分数误差界得

$$
|P b_j-R a_j|< c b_j/R+R/b_{j+1}\le c+1.
$$

若行列式为零，既约性给出该渐近分数本身。否则分两种情况。

* 当 $R\le2c b_j$ 时，相邻渐近分数的行列式为 $\pm1$，所以 $(P,R)=u(a_j,b_j)+v(a_{j-1},b_{j-1})$，其中 $u,v$ 为整数。上式给 $|v|\le c+1$，从第二坐标得 $|u|\le 2c+|v|\le3c+1$。
* 当 $R>2c b_j$ 时，非零行列式的绝对值至少为一，故 $R/b_{j+1}>1/2$。改用 $j,j+1$ 作基底，另一个行列式满足 $|P b_{j+1}-R a_{j+1}|<c b_{j+1}/R+R/b_{j+2}<2c+1$。

取 $c=3K^2,60K^4$，两种比例都可由相邻渐近分数的两个整数系数表示，四个系数的范围仅依赖于 $k$。**渐近分数下标依然无界**。两组下标必须服从同一对中心给出的等式

$$
D_2p_2+C=3g^2p^2,\qquad D_2q_2+C=3g^2q^2.
$$

因此 $D_2\mid C(p^2-q^2)$，$\gcd(g^2,D_2)\mid C$，$\gcd(q,D_2q_2)=\gcd(q,C)$。这些限制不允许把两组比例各自独立选好后直接拼接。

### 6.2 下一个部分商还要落在一个区间里

令 $t_i=3(2i-k-1)^2$。由二次和四次幂和公式，它们的均值为 $C$，方差为 $V=4(k^2-1)(k^2-4)/5$。函数 $f(t)=\log((X-t)/(T'-t))$ 在 $0\le t\le3K^2$ 上满足

$$
f''(t)\ge (T')^{-2}-X^{-2}>0.
$$

因为 $\log\lambda$ 是 $f(t_i)$ 的平均值，在 $C$ 处作二阶下界并用 $\exp(w)>1+w$（$w>0$），可得

$$
EY>L:=\tfrac12 V Y (X-C)\big((T')^{-2}-X^{-2}\big)>0.
$$

如果 $p_2/q_2$ 是渐近分数，下一部分商为 $d$，则渐近分数误差倒数 $D_2^2/(EY)$ 等于下一完全商加上前一分母与本分母之比。故

$$
\frac{D_2^2}{60K^4}-2<d<\frac{D_2^2}{L}.
$$

这一约束只在已知为渐近分数时使用。它能在下一部分商越界时排除该点，但尚无理由断言每个点都越界。

## 7. 将两个公因数放入同一个整除式

[RayShift](../LeanSmallProblems/Erdos677/RayShift.lean) 允许在同一对起点上指定任意整数 $a,b$ 和任意非零公因数 $D$，满足

$$
ax^2-b=Du,\qquad ay^2-b=Dv .
$$

取 $f_i=b-a(2i-k-1)^2$，令 $s$ 为其中零的个数，$R_{a,b}=\prod_{f_i\ne0}f_i$。则

$$
\boxed{D\mid (B^2v^s-A^2u^s)R_{a,b}.}
$$

这是 `shifted_dvd`。配对给出 $\prod_i(Du+f_i)=(4a)^kP_m^2$，右侧同理。用碰撞等式相乘后，两边先约去 $D^s$，再模 $D$ 化简非零常数项的乘积。`extract_shift` 对任意有限因子族成立。若两组参数 $(a,b),(a',b')$ 各给出 $D,D'$，由 `shared_shift` 得 $\gcd(D,D')\mid ab'-a'b$。

* 取 $(a,b)=(1,0)$，$D=g^2$，$(u,v)=(p^2,q^2)$。此时偶数长度 $s=0$，奇数长度 $s=1$。
* 取 $(a,b)=(3,C)$，$D=D_2$，$(u,v)=(p_2,q_2)$。一般有 $s=0$，若 $k^2-3(2i-k-1)^2=1$ 有对应指标，则 $s=2$。这时仍保留 $B^2q_2^2-A^2p_2^2>0$，因为 $p_2/q_2<\lambda<B/A$。
* 在 $s=0$ 的情形，$D$ 整除固定非零整数 $(B^2-A^2)R_{a,b}$。在 $s>0$ 的两个特例里，约去公共幂使检验继续有效，右端仍依赖对应的既约比例。由两个平移的行列式重新得到 $\gcd(g^2,D_2)\mid C$。

后面三个具体代入是一般定理的纸笔推论。所有平移都来自同一个乘积等式，不能把平移数量当作独立约束的数量。固定 $k,A,B$，若 $s=0$，可先用固定整数的因子限制公因数，再代入第 6 节的渐近分数条件。这样做允许在只有一组潜在碰撞时排除不合格的点。

## 8. 阶段复盘与验证范围

* **相邻系数。** 第 2 节已构造出满足相邻关系和联合互素的自由解。继续此方向需要引入各自的真实尺度。
* **整次幂。** [分数次幂余项](erdos677-fractional-tail.md) 给出这一分支的严格正整数及显式上界。它依赖系数比具有有理的 $e$ 次根，$e\ge2$ 且 $e\mid k$，未覆盖一般系数比。
* **联合逼近。** 第 3–7 节适用于任意碰撞。建议下一步直接研究两个相邻渐近分数基底中的四个有界系数。目标是证明任意下标只要满足两条中心等式、平移整除和真实周期损失，恢复点就会在任一指定相邻列对里漏掉至少一个整除条件。先检验能否用第 6.2 节的双侧估计和第 7 节的因子限制，排除某一整类下标。若只得到从一个真解到另一个真解的间距，仍允许首例，应重新评估方向。

**核验。** [分母反解与计数](https://github.com/WSGMReallyAi/lean-small-problems/commit/99775dd0524a3659ba5dd724d3dad642382fc5f0)、[连分数](https://github.com/WSGMReallyAi/lean-small-problems/commit/5eef68d74181abaa8375718b52867826bdb4b2a3)、[平移整除](https://github.com/WSGMReallyAi/lean-small-problems/commit/ffd4597b7aadae47cacb64976f8da12c4cb27a78) 共 11 个新 Lean 模块及统一入口均经过 `lake build LeanSmallProblems.Erdos677.All` 和 Lean MCP `lean_diagnostic_messages`，最终诊断完整且为空。61 条新公开定理的 `#print axioms` 只出现标准公理。原题的 `erdos_677` 仍保留 `sorry`，新增结果未依赖它。MCP 客户端在输出完整结果后清理时报告事件循环关闭。未运行候选枚举。独立代理只读复核了 RayBound、RayRecovery、分数次幂余项和第 6 节主要纸笔估计，未独立重建全套模块。第 6.1、6.2 节尚未形式化。
