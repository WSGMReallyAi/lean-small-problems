# Erdős 677 的平移整除、任意删项与有限素数上的实现

接续[分母反解第 7 节](erdos677-ray.md)和[有符号根及窗口](erdos677-root-compatibility.md)。第 2 节的双向结论及第 3 节式 (5) 已由 [DeletionExact](../LeanSmallProblems/Erdos677/DeletionExact.lean) 和 [RayReducedGap](../LeanSmallProblems/Erdos677/RayReducedGap.lean) 形式化，另见[约化尺度](../LeanSmallProblems/Erdos677/RayReduced.lean)。第 1 节的平移压缩、第 2 节的逐素数局部传递、第 3 节的阶数估计与第 4 节的局部构造仍为纸笔结果。

取 $k\ge3$、整数 $m\ge n+k$、$n\ge0$，记
$$
 \begin{aligned}
 P_a&=\prod_{i=1}^k(a+i), &M_a&=\operatorname{lcm}_{1\le i\le k}(a+i),
 &\ell_a&=P_a/M_a,\\
 x&=2m+k+1, &y&=2n+k+1,
 &d&=m-n,\quad R=m+n+k+1.
 \end{aligned}
$$
故 $x=R+d,\ y=R-d$。令 $A:B=\ell_n:\ell_m$ 为最简正整数比，$L=L_{k-1}=\operatorname{lcm}(1,\ldots,k-1)$。由[周期和重复层](erdos677-exclusive.md)有 $AB\mid L$，且 $m,n\bmod L$ 固定了 $A,B$。进一步令
$$
 \gamma=A\ell_m=B\ell_n,\quad G=\gcd(M_m,M_n),\quad
 V=M_m/G,\quad U=M_n/G,\quad C=\gamma G,\quad\Delta_0=|V-U|.
$$
于是 $AP_m=CV,\ BP_n=CU,\ C=\gcd(AP_m,BP_n)$，且 $\gcd(U,V)=1$。碰撞等价于 $\Delta_0=0$。以下压缩都在检验碰撞之前成立。

* 所有整数平移的检验归结为一个模数 $\mathcal L_0\mid dR$ 对 $U^2-V^2$ 的整除。
* 固定阶数 $j\ge0$，两个方向的全部删项检验归结为 $\operatorname{lcm}(d,R)^{j+1}\mid\Delta_0$。每个方向任选两个相邻位置作单项检验就已足够。$j\ge1$ 时联合检验蕴含上述所有平移检验。
* 低阶检验还能限制中心公因数，进而减少高处判定碰撞所需的阶数。另一方面，固定任意有限批素数，即使要求它们的全部平移条件和任意给定有限阶的删项同余同时成立，仍可以在每个 $A\ne B$ 的周期类内构造出局部通过的分离区间。构造没有保证通过高度界。

## 1. 任意平移的精确模数

置
$$
 X=x^2,\quad Y=y^2,\quad Z=X-Y=4dR,\quad
 t_i=(2i-k-1)^2,\quad H(T)=\prod_{i=1}^k(T-t_i).
$$
这里 $X$ 专指平方，其他笔记中有时把本页的 $R$ 记作 $X$。由
$Y-t_i=4(n+i)(n+k+1-i)$ 及右段同式，
$$
 \Delta=B^2 H(Y)-A^2H(X)=4^k C^2(U^2-V^2).
$$

### 单次检验

按 [RayShift.shifted_dvd](../LeanSmallProblems/Erdos677/RayShift.lean)，允许任意 $a,b\in\mathbb Z$ 和任意非零整数 $D$ 满足
$$
 aX-b=Du,\qquad aY-b=Dv,\qquad u,v\in\mathbb Z.
$$
写 $f_i=b-at_i$，$s=\#\{i:f_i=0\}$，$F_*=\prod_{f_i\ne0}f_i$。我们把该引理的整除结论当作一次待检条件。对任意起点都有
$$
 \boxed{\quad D\mid (B^2 v^s-A^2 u^s)F_*
 \quad\Longleftrightarrow\quad
 D^{s+1}\mid a^k\Delta.\quad} \tag{1}
$$
事实上，$a(X-t_i)=Du+f_i$，另一边同理。先提出 $s$ 个零常数项，
$$
 a^k\Delta=D^s\left[
 B^2 v^s\prod_{f_i\ne0}(Dv+f_i)-
 A^2 u^s\prod_{f_i\ne0}(Du+f_i)\right].
$$
括号内模 $D$ 就是 (1) 左侧的被除数，消去非零 $D^s$ 得到双向结论。这里无须 $D>0$、$a>0$ 或 $u,v$ 非零，采用空积及零次幂为 $1$ 的约定。$a=0$ 时右侧自动成立，包括 $b=0$、$s=k$ 的情形。

### 全部检验

让 $t$ 取不同的 $t_i$，记 $s_t=\#\{i:t_i=t\}$，$g_t=\gcd(Z,Y-t)$。所有 $Y-t$ 都为正。设
$$
 \mathcal L=\operatorname{lcm}\left(Z,\ \operatorname{lcm}_{t}g_t^{\,s_t+1}\right).
$$
则
$$
 \boxed{\quad\text{所有平移均通过}\quad\Longleftrightarrow\quad \mathcal L\mid\Delta.\quad} \tag{2}
$$
去掉自动成立的 $a=0$ 后分两种情形。

1. 若 $s=0$，由 $D\mid aZ$ 可知 $Z\mid\Delta$ 就足够。反向取 $a=1,b=Y,D=Z$，此时 $s=0$，因为 $Y>\max_i t_i$。这里允许 $v=0$。
2. 若 $s>0$，必有 $b=at$，且 $s=s_t$。此时 $D\mid a g_t$。每个平方偏移最多出现两次，故 $s_t+1\le3\le k$。条件 $g_t^{s_t+1}\mid\Delta$ 通过 (1) 已经足够。反向取 $a=1,b=t,D=g_t$。

这也说明小长度为什么需要另行处理。$k=1,2$ 时只有一个 $t$，且 $s_t=k$。对每个正整数 $a$ 取 $b=at,D=a g_t$，(1) 要求 $a g_t^{k+1}\mid\Delta$。任意 $a$ 都成立就强迫 $\Delta=0$，反向显然。这里用到了允许非既约 $(a,b)$。

### 约去全表共有因子

定义
$$
 \mathcal L_0=\frac{\mathcal L}{\gcd(\mathcal L,4^k C^2)}.
$$
有
$$
 \boxed{\quad\mathcal L_0\mid dR,\qquad
 \text{所有平移均通过}\quad\Longleftrightarrow\quad
 \mathcal L_0\mid U^2-V^2.\quad} \tag{3}
$$
双向性直接由 (2) 约分。为证第一个整除，取 $t=t_i$，写
$$
 h_t=\gcd\big(dR,(n+i)(n+k+1-i)\big),\qquad g_t=4h_t .
$$
因为两段相应的配对乘积之差为 $dR$，$h_t$ 在两边都整除这个乘积。其在 $P_m^2,P_n^2$ 中各出现至少 $s_t$ 次，这由 $\prod_i(n+i)(n+k+1-i)=P_n^2$ 及右段同式得到。故 $h_t^{s_t}\mid C^2$。再用 $h_t\mid dR$ 和 $s_t+1\le k$，得 $g_t^{s_t+1}\mid4^k C^2dR$。$Z$ 也整除这个数，因而 $\mathcal L\mid4^k C^2dR$，约去最大公因数即得。注意 (3) 检验的是平方差，不能直接改成 $\mathcal L_0\mid\Delta_0$。

## 2. 给定阶数的全部删项条件

取一个方向 $(D,\varepsilon)=(d,1)$ 或 $(R,-1)$。写 $y_i=n+i,\ x_i=D+\varepsilon y_i$，所以 $x_i$ 分别为 $m+i$ 或 $m+k+1-i$。对任意保留集 $S\subseteq[1,k]$，取
$$
 a=A\prod_{i\notin S}x_i,\quad b=B\prod_{i\notin S}y_i,\quad
 g_S=\gcd(a,b),\qquad Q_S=D/\gcd\left(D,\operatorname{lcm}_{i\in S}y_i\right).
$$
令 $\mathcal T_D(S,j)$ 表示 [SignedDeletion.test](../LeanSmallProblems/Erdos677/SignedDeletion.lean) 的全部条件，阶数 $j$ 对应指数 $j+1$。对每个 $1\le i<k$ 有
$$
 \boxed{\quad
 [\forall S,\ \mathcal T_D(S,j)]
 \ \Longleftrightarrow\
 \mathcal T_D(\{i\},j)\land\mathcal T_D(\{i+1\},j)
 \ \Longleftrightarrow\ D^{j+1}\mid\Delta_0.\quad} \tag{4}
$$

**必要性。** 第一项到第二项直接成立。对每个素数 $p\mid D$，相邻两个 $y$ 至少有一个不被 $p$ 整除，选中相应单点 $S$。其 $x$ 也不被 $p$ 整除。于是 $\nu_p(g_S)=\nu_p(C)$ 且 $\nu_p(Q_S)=\nu_p(D)$。由 [SignedDeletion.test_strong](../LeanSmallProblems/Erdos677/SignedDeletion.lean) 得
$$
 g_S Q_S^{j+1}\mid |AP_m-BP_n|=C\Delta_0.
$$
逐素数消去 $\nu_p(C)$ 即可。这是 [DeletionCover.normalized_dvd](../LeanSmallProblems/Erdos677/DeletionCover.lean) 的覆盖论证，在两个方向通用。任意保留集族只要对每个 $p\mid D$ 有一组的所有 $y_i$ 都不被 $p$ 整除，便可用相同论证替换第二项。

**充分性。** 设 $N=D^{j+1}\mid U-V$。$\gcd(U,V)=1$ 保证 $U,V$ 模 $N$ 都可逆。改用全表系数 $\widehat A=AU,\ \widehat B=BV$，则 $\widehat A P_m=\widehat B P_n$ 精确成立。[SignedDeletion.valid](../LeanSmallProblems/Erdos677/SignedDeletion.lean) 对新系数给出全部检验。下面证明这些检验能传回旧系数。

对任意 $S$，写 $a'=a/g_S,\ b'=b/g_S$。新尾系数为 $aU,bV$，新公因数为 $g_S w$，其中 $w=\gcd(a'U,b'V)$。有 $w\mid UV$，因为 $w$ 整除 $a'UV$ 与 $b'UV$，且 $\gcd(a',b')=1$。故 $w$ 模 $N$ 可逆，且
$$
 (\widehat a',\widehat b')=(a'U/w,b'V/w)
 \equiv (U/w)(a',b')\pmod N .
$$
上式右边的除法表示乘模逆元。若 $N=1$，所有约化的模数均为 $1$，结论直接成立。

具体地，先将检验中含 $g_S$ 的整除和最大公因数等式同时约去 $g_S$，新系数一侧则约去 $g_Sw$。此后用到的模数只有 $Q_S,Q_S^{j+1}$ 及删一项后的 $Q_{S\setminus\{i\}}$，全都整除 $N$。系数差及约分后的截断同余两侧都同乘可逆标量，故同余、整除和精确最大公因数保持不变。精度值只依赖 $S,y,D,\varepsilon,j$。未约分同余由约分同余乘回 $g_S$ 得到。最后的大小条件是正数的最大公因数不超过该正数，已由精确等式推出。这样覆盖了检验的全部分量，包括空集，得到 (4)。

若只知 $p^{(j+1)\nu_p(D)}\mid U-V$，同一证明在该素数幂下成立，即得到全部同余、整除与最大公因数等式的 $p$ 部分。若 $p\nmid D$，约去 $g_S$ 后各模数的 $p$ 部分都是 $1$，无需假定 $U,V$ 是该处单位。这个局部结论不单独断言实数大小比较。

**合并两方向。** 记 $Q=\operatorname{lcm}(d,R)$。由 (4)，正反两方向在同一阶 $j$ 全部通过恰好是 $Q^{j+1}\mid\Delta_0$。因 $dR\mid Q^2$，$j\ge1$ 时已经蕴含 (3)。若 $\gcd(d,R)=1$，则 $j=0$ 也够。由此可知在固定候选上，无限增加平方平移参数无法继续加强已通过的一阶正反检验。

## 3. 中心公因数与较低阶的判定

令 $g=\gcd(x,y)$，$x=gp,\ y=gq$。记 $h=\lfloor k/2\rfloor,\ \varepsilon=k-2h$，$\tau_i=k+1-2i$（$1\le i\le h$），$T=\operatorname{lcm}_i\tau_i$，所以 $T\mid L$。只要 $R^2\mid\Delta_0$，便有
$$
 \boxed{\quad g^2\mid T^2\big(Bq^\varepsilon-Ap^\varepsilon\big).\quad} \tag{5}
$$
这只要求反向相邻两单点通过一阶检验。[RayParity](../LeanSmallProblems/Erdos677/RayParity.lean) 在碰撞下用未平方的配对乘积得到 $\prod_i\tau_i^2$ 因子。这里用赋值将它缩成 $T^2$，并在精确碰撞前使用。

写 $F(z)=\prod_{i=1}^h(z^2-\tau_i^2)$，则 $2^kP_m=x^\varepsilon F(x)$，另一边同理。固定素数 $\lambda$，记 $a=\nu_\lambda(g),\ b=\nu_\lambda(T)$。若 $a\le b$ 已足够。否则每个 $x/\tau_i$、$y/\tau_i$ 的赋值至少为 $a-b$，故在分母与 $\lambda$ 互素的有理数中有
$$
 F(x)/F(0)\equiv F(y)/F(0)\equiv1\pmod{\lambda^{2(a-b)}}.
$$
因 $2^k C=\gcd(2^k AP_m,2^k BP_n)$，上述两个单位关系保证 $2^kC/(g^\varepsilon F(0))$ 的赋值非负。又 $g\mid2R$，若 $\lambda=2$ 且 $a>0$，则 $k$ 为奇数，每个 $\tau_i$ 都是偶数，故 $b\ge1$。因此一律有 $\nu_\lambda(R)\ge a-b$。在恒等式
$$
 A p^\varepsilon \frac{F(x)}{F(0)}
 - B q^\varepsilon \frac{F(y)}{F(0)}
 = \frac{2^kC}{g^\varepsilon F(0)}(V-U)
$$
中取模 $\lambda^{2(a-b)}$ 得证。没有把可能含 $\lambda$ 的 $F(0)$ 当作单位约去。

### 应用到幂界候选

另设 $k\ge10$，候选满足[跨带相容性第 1 节](erdos677-root-compatibility.md)的全部必要幂界 $\mathcal E$。写 $K=k-1,\ \xi=(B/A)^{1/k}$，则
$$
 1<x/y\le\xi\le4,\qquad
 x/y\ge\xi\sqrt{1-K^2/y^2},\qquad
 \Delta_0<R^{k-4}.
$$
最后一项由 [AdjustedGap](../LeanSmallProblems/Erdos677/AdjustedGap.lean) 与 [PrecisionSaving](../LeanSmallProblems/Erdos677/PrecisionSaving.lean) 给出。故对任何 $j\ge0$，若 $Q^{j+1}\ge R^{k-4}$，正反联合通过就与碰撞等价。

进一步假设 $j\ge1$ 并通过两方向检验。由 $B>A$ 和 $p/q=x/y\le\xi<B/A$，(5) 的右侧严格正。偶数长度给 $g^2\le L^2(B-A)< L^3$，奇数长度给 $g^3\le T^2(By-Ax)< L^3R$。若
$$
 R^2\ge50 k L K^2,
$$
则 $y\ge2R/5$，$y^2\ge8kLK^2$。又 $\xi-1=(B/A-1)/\sum_{i=0}^{k-1}\xi^i\ge1/(kB)$，所以
$$
 x/y\ge \xi-4K^2/y^2\ge 1+1/(2kL),\qquad
 d/R=\frac{x-y}{x+y}\ge1/(10kL).
$$
由 $\gcd(d,R)\mid g$ 可得
$$
 Q=\frac{dR}{\gcd(d,R)}\ge\frac{R^\alpha}{C_k},
 \quad
 (\alpha,C_k)=
 \begin{cases}
 (2,10k L^{5/2}) & k\ \text{为偶数},\\
 (5/3,10k L^2) & k\ \text{为奇数}.
 \end{cases}
$$
因此取 $s=j+1\ge2$ 满足
$$
 s>(k-4)/\alpha,\qquad R^{\alpha s-(k-4)}\ge C_k^s
$$
并保留上面的 $R^2$ 下界，即能用这四个单项检验判定碰撞。高处的充分指数分别是严格大于 $(k-4)/2$ 和 $3(k-4)/5$ 的整数。最初用 (5) 控制 $g$ 需要 $j\ge1$，不能把它直接用于零阶。小高度仍可用按实际 $Q$ 计算的判据或原有整段上界。判定所需的阶数下降不意味着每个候选都失败。

## 4. 在任意给定有限批素数上同时实现

固定任意起点类 $m_0,n_0\bmod L$，用该类的真实系数 $A,B$，要求 $A\ne B$。取任意有限素数集 $\Sigma$。对每个 $\lambda\in\Sigma$ 独立给定
$$
 e=\nu_\lambda(L),\qquad t>e,\qquad w\ge1,\qquad j_*\ge0.
$$
其中 $t,w,j_*$ 为整数，可随素数改变。在 $[1,k]$ 中任选 $i,j$ 满足
$$
 \lambda^e\mid m_0+i,\qquad \lambda^e\mid n_0+j.
$$
总能选到，因为 $\lambda^e\le k-1$。则存在任意大的分离起点 $m,n$，保持所给周期类，同时对每个 $\lambda\in\Sigma$ 满足以下条件。

1. 两段唯一达到最高赋值 $t$ 的成员分别是 $m+i,n+j$。两段在 $\lambda$ 上的最小公倍数指数相同。
2. $\lambda^w\mid U-V$。所有平方平移检验在 $\lambda$ 上通过。两个方向的所有删项检验在阶数 $0\le j'\le j_*$ 的同余、整除及精确最大公因数等式也都在 $\lambda$ 上通过。

这里说一个整除式在 $\lambda$ 上通过，指被除数的 $\lambda$ 赋值不低于除数的赋值，零的赋值取 $+\infty$。条件逐素数同时成立，不涉及 $\Sigma$ 之外的素数。下面的证明只需有限模算术。

### 最高项与真实周期系数

固定一个 $\lambda$，写 $m=-i+\lambda^t u,\ n=-j+\lambda^t v$，其中 $u,v$ 均为 $\lambda$ 单位。对 $l\ne i$，由于 $0<|l-i|\le k-1$，有
$$
 \nu_\lambda(m+l)=\nu_\lambda(l-i)\le e<t.
$$
另一段同理。令
$$
 T_i=\prod_{l\ne i}(l-i)=(-1)^{i-1}(i-1)!(k-i)! .
$$
于是 $\nu_\lambda(P_m)=t+\nu_\lambda(T_i)$、$\nu_\lambda(M_m)=t$，所以 $\nu_\lambda(\ell_m)=\nu_\lambda(T_i)$。这些赋值适用于所给周期类。事实上，$\lambda^t$ 条件与原来的模 $\lambda^e$ 剩余类相容，可以先与 $L$ 的其余素数幂条件合并，取正起点计算。损耗 $\ell_m$ 在模 $L$ 下不变，因而也可直接在原类读取。由 $\gamma=A\ell_m=B\ell_n$ 立得
$$
 c_\lambda:=\nu_\lambda(AT_i)=\nu_\lambda(BT_j)=\nu_\lambda(\gamma),
 \qquad \nu_\lambda(C)=c_\lambda+t.
$$
这一步只用到了真实损耗系数和指定的两个最高项，没有使用碰撞。

### 任意有限精度的单位同余

令
$$
 \psi_i(z)=z\prod_{l\ne i}\left(1+\frac{\lambda^t z}{l-i}\right),\qquad
 a_i=AT_i/\lambda^{c_\lambda},\qquad b_j=BT_j/\lambda^{c_\lambda}.
$$
$a_i,b_j$ 都是单位。每个分母先约去 $\lambda$ 幂，$\psi_i(z)-z$ 的所有系数都在 $\lambda\mathbb Z_{(\lambda)}$ 中，$\mathbb Z_{(\lambda)}$ 表示分母与 $\lambda$ 互素的有理数。于是对整数 $z,z'$，
$$
 \psi_i(z)-\psi_i(z')=(z-z')(1+\lambda H(z,z')),
 \qquad H\in\mathbb Z_{(\lambda)}[z,z'] .
$$
所以 $\psi_i$ 保持差的赋值，在每个模 $\lambda^s$ 的有限剩余类环上都是单射，因而是置换，并把单位映到单位。任取单位 $v$，可唯一解出单位 $u\bmod\lambda^s$，使
$$
 a_i\psi_i(u)\equiv b_j\psi_j(v)\pmod{\lambda^s}. \tag{6}
$$
两端乘回 $\lambda^{c_\lambda+t}$ 恰为 $AP_m,BP_n$，所以 (6) 等价于 $\lambda^s\mid V-U$。只需固定 $m,n\bmod\lambda^{t+s}$ 就能保留此结果。

### 消除模数 $dR$ 依赖于起点的问题

要让任意平移条件在 $\lambda$ 上通过，不能假定事先给定的 $s$ 会超过 $\nu_\lambda(dR)$。定义两个只依赖给定数据的整数
$$
 \begin{aligned}
 a_d&=\begin{cases}
 \nu_\lambda(j-i)& i\ne j,\\
 t+\nu_\lambda(B-A)& i=j,
 \end{cases}\\
 a_R&=\begin{cases}
 \nu_\lambda(k+1-i-j)&i+j\ne k+1,\\
 t+\nu_\lambda(A-(-1)^k B)&i+j=k+1.
 \end{cases}
 \end{aligned} \tag{7}
$$
因为 $A,B$ 正且不同，所有赋值都有限。取 $s>\max(a_d,a_R)$。若 $i\ne j$，则 $d=j-i+\lambda^t(u-v)$，首项赋值至多为 $e<t$，故 $\nu_\lambda(d)=a_d$。若 $i+j\ne k+1$，同理由 $R=k+1-i-j+\lambda^t(u+v)$ 得到 $\nu_\lambda(R)=a_R$。

若 $i=j$，由 $\nu_\lambda(AT_i)=\nu_\lambda(BT_j)$ 与互素性知 $\lambda\nmid AB$。将 (6) 除以单位 $a_i$，得到
$$
 \psi_i(u)-\psi_i(v)\equiv
 (B/A-1)\psi_i(v)\pmod{\lambda^s}.
$$
右侧的赋值为 $\nu_\lambda(B-A)<s$。由保持差赋值的性质，$\nu_\lambda(u-v)$ 精确等于这个数，故仍有 $\nu_\lambda(d)=a_d$。

若 $i+j=k+1$，则 $T_j=(-1)^{k-1}T_i$ 且 $\psi_j(v)=-\psi_i(-v)$。仍有 $\lambda\nmid AB$，这次得到
$$
 \psi_i(u)-\psi_i(-v)\equiv
 \big((-1)^k B/A-1\big)\psi_i(-v)\pmod{\lambda^s}.
$$
同理 $\nu_\lambda(u+v)=\nu_\lambda(A-(-1)^kB)$，故 $\nu_\lambda(R)=a_R$。若两种对齐同时出现，两个等式来自同一个 (6)，对 $\lambda=2$ 也无需另作除法。

现在取
$$
 s>\max\{a_d,a_R,w,(j_*+1)(a_d+a_R)\}.
$$
于是 $\nu_\lambda(U-V)\ge s>\nu_\lambda(dR)$，由 (3) 所有平移在该素数上均通过。由第 2 节的局部传递，两个方向所要求的各阶删项同余及最大公因数等式也在该素数上通过。

### 合并和局限

各素数上选择 (6) 的解后，将模 $\lambda^{t+s}$ 的两组剩余类与原周期类合并。对每个 $\lambda\mid L$，更高精度的条件已保持模 $\lambda^e$ 的指定余数，所以可分别对两个起点应用中国剩余定理。先取任意大的 $n$，再取足够大的 $m$。例如还可令 $m>4(n+k)$，这样 $x>4y$，明确违反必要幂界。故本节构造给出真实区间上的局部相容性，**没有构造满足高度界的反例**。

与[旧的矩阵实现](erdos677-wide.md)第 2 节相比，这里允许小素数的高层同时命中两段，并能预先给出有限批素数的精确承载位置和高度。旧构造还控制其余格子的公因数，本节没有这个保证。有限素数集的选择必须先于最终起点，不能事后取成新产生的所有素因子。要排除首个候选，仍需把随起点变化的素因子与高度、乘积大小或真实分配进一步联系起来。
