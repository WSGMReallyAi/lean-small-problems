# Erdős 677 的整数根、跨带相容性与两列判据

2026-12-26 · [Lean 提交](https://github.com/WSGMReallyAi/lean-small-problems/commit/d7cce92844e39f17f9accbb0dd08f991614eb0bf) · [上轮单候选定理](erdos677-band-conic.md) · [统一入口](../LeanSmallProblems/Erdos677/All.lean)

本轮证明了两件不同的事。第一，两个各自在本带内通过幂界的候选，在定量条件下必须还原出同一对起点。第二，固定任何一对相邻列后，检查其中 $2(k-1)$ 个格子的零阶整除，等价于检查全部窗口。两条结论都在检验原乘积等式前有用。**尚未证明每个候选必空或至少一格失败。**

## 1. 先区分共同覆盖、各有候选与碰撞

设 $k\ge2$，$m,n\in\mathbb N$，$m\ge n+k$。记 $P_a=\prod_{i=1}^k(a+i)$，$M_a=M(a,k)=\operatorname{lcm}_{1\le i\le k}(a+i)$，$\ell_a=P_a/M_a$，$L_j=M(0,j)$。设

$$
A=\ell_n/\gcd(\ell_n,\ell_m),\quad B=\ell_m/\gcd(\ell_n,\ell_m),\qquad
G=\gcd(M_m,M_n),\quad V=M_m/G,\quad U=M_n/G,\quad\Delta_0=|V-U|.
$$

于是 $AP_m:BP_n=V:U$。碰撞等价于 $\Delta_0=0$。两倍中心和两个方向的步长为

$$
x=2m+k+1,\quad y=2n+k+1,\quad d=m-n,\quad X=m+n+k+1.
$$

一次观测 $p$ 包含剩余类 $a,b$、合法模数 $L_{k-1}\mid q,\ q\ge29k^2$、正整数带参数 $N$ 和两组合法近似。它覆盖 $(m,n)$ 要求上述间隔、$m\equiv a,\ n\equiv b\bmod q$ 及 $kN\le y\le2kN$。系数 $A,B$ 可直接由 $b,a$ 算出。令 $\xi=(B/A)^{1/k}$，两组近似满足

$$
1\le v\le N,\quad |u-v\xi|\le1/(N+1),\qquad
1\le s\le16N^2,\quad |r-s\xi^2|\le1/(16N^2+1).
$$

**两个范围是否真的有共同点。** 令 $g=\gcd(q,q')$。必须有 $a\equiv a',\ b\equiv b'\pmod g$。设 $n_*$ 是满足两组 $b$ 同余且不小于 $\lfloor(\max(kN,kN')-k)/2\rfloor$ 的最小非负整数。还须且只须

$$
2n_*+k+1\le \min(2kN,2kN').
$$

这一步由中国剩余定理给出，$m$ 没有上界，可沿公共周期上移到 $n_*+k$ 以上。实高度带相交只要求 $N\le2N',\ N'\le2N$。见 [CrossPeriod.frames_iff](../LeanSmallProblems/Erdos677/CrossPeriod.lean)。

**候选的加强。** 令 $K=k-1,\ T(t)=3t^2-k^2+1,\ H=4(y^2-K^2)^2,\ F=K^4$。在上轮候选上再要求二次修正幂界。下列条件合称 $\mathcal E(m,n)$，只含真实起点和周期系数。

$$
B^2\le16^kA^2,\qquad
B^2(y^2-K^2)^k\le A^2(x^2)^k\le B^2(y^2)^k,
$$

$$
A^2T(x)^k\le B^2T(y)^k,\qquad
B^2(T(y)H)^k\le A^2\big(T(x)(H+F)\big)^k.
$$

碰撞满足这些条件。[UniversalProbe](../LeanSmallProblems/Erdos677/UniversalProbe.lean) 的 $\texttt{accepts_iff}$ 证明，对**每组**合法近似都有

$$
p\text{ 接受 }(m,n)\quad\Longleftrightarrow\quad
p\text{ 覆盖 }(m,n)\ \land\ \mathcal E(m,n).
$$

正向取定义中的幂界。反向用这些界直接证明一次、二次近似误差落入同余确定的范围，因此能恢复同一截距与二次常数。这里没有用 $AP_m=BP_n$。任意非空观测族逐项取合取也成立，指标集无需有限。一个点一旦满足 $\mathcal E$，继续换覆盖它的合法近似，都会接受该点。这排除了仅靠多次换参来淘汰该点的推理。

## 2. 两个分别存在的候选能隔多远

令两观测的剩余类在 $g$ 下相容，且各有接受点。用撇号指第二点。置

$$
c=\gcd(x,y),\quad c'=\gcd(x',y'),\quad
J=g\operatorname{lcm}(c,c').
$$

[RootSpacing 中的 Observation.root_spacing](../LeanSmallProblems/Erdos677/RootSpacing.lean) 给出与高度带相交无关的结论。若起点对不同，必有

$$
\boxed{\quad 2K^2\max(y,y')>J\min(y,y').\quad}
$$

证明分三步。

1. 周期系数相同。坐标差是 $2g$ 的倍数，所以 $x'y-xy'=(x'-x)y-x(y'-y)$ 是 $2gc$ 的倍数。换一端展开又是 $2gc'$ 的倍数，故 $2J\mid x'y-xy'$，无须假定 $g,c,c'$ 互素。
2. 若 $x'y>xy'$，原始幂界给出 $(x'y)^2\le(xy')^2+x'^2K^2$ 和 $x'\le4y'$。于是 $2Jx'y<(x'y)^2-(xy')^2\le x'^2K^2$，故 $Jy<2K^2y'$。另一方向交换两点。
3. 若斜率相同且 $n<n'$，[ScaleRigidity.scale_height](../LeanSmallProblems/Erdos677/ScaleRigidity.lean) 从两端二次修正幂界推出 $3y'\le4K^2$。但 $n'\ge n+g$，又 $K(K-1)\le g$，因为最后两个正的连续因子互素，$K=1$ 时左侧为零。故 $3y'\ge3(2g+k+1)>4K^2$。所以同斜率时相容的任意合法模数都只能给出相同位置。

两带相交时有 $\max(y,y')\le4\min(y,y')$，所以 $J\ge8K^2$ 足够。若要在求根前检查，可用 $g\ge8K^2$。当 $k\ge11$，$L_{k-1}\ge2^{k-1}\ge8K^2$，此条件自动成立。这个充分阈值没有声称最优。对任意 $k\ge2$ 也可选取带有足够大公共因子的模数族。

[OverlapRigidity](../LeanSmallProblems/Erdos677/OverlapRigidity.lean) 进一步证明，满足剩余类、带相交及 $g$ 门槛的两观测，已知第一点后，第二组有候选恰好等价于它覆盖第一点。若第一点末端检验失败，则第二组整个覆盖范围也无碰撞，即使它没有覆盖第一点。对由这类边连通的任意观测族，每组各有候选就推出全族共用同一点。链上若有两带分离，至少一个观测无候选。真实碰撞只要求覆盖它的观测有候选，不能要求整条任意延长的链都有候选。

## 3. 有符号根及其精确同余

在 $N>1$ 时，从剩余类按[上轮公式](erdos677-band-conic.md) 算出 $E,C$，有 $uy-vx=E,\ ry^2-sx^2=C>0$。记

$$
D=rv^2-su^2,\qquad z=rvy-sux,\qquad z^2=srE^2+DC.
$$

[RootRead](../LeanSmallProblems/Erdos677/RootRead.lean) 使用 $x=f_x(z)/e,\ y=f_y(z)/e$。

* 若 $D\ne0$，取 $(e,f_x,f_y)=(D,uz-rvE,vz-suE)$。
* 若 $D=0$，取 $p_0=2suE\ne0,\ t=sE^2+v^2C$，用 $(vp_0,ut-p_0E,vt)$。
* 若 $N=1$，以 $z=0$ 为标记，分母取 $1$，直接取两个标准代表元的中心。这里不套用二次方程。

可接受根须解码后通过候选条件，再编码仍给原有符号根。因而整除、奇偶和符号都得到核实。每个观测至多一个这样的根。对任意另一个周期 $q_0$，精确同余为

$$
f_x(z)\equiv e(2a_0+k+1),\qquad f_y(z)\equiv e(2b_0+k+1)\pmod{2eq_0}.
$$

分母和模数一起保留，避免误用逆元。另一覆盖观测若 $N'>1$，其根满足

$$
ez'=r'v'f_y(z)-s'u'f_x(z),\quad eE'=u'f_y(z)-v'f_x(z),\quad
e^2C'=r'f_y(z)^2-s'f_x(z)^2.
$$

[RootTransport](../LeanSmallProblems/Erdos677/RootTransport.lean) 还给出任意指标族的同时反解。比较同一系数比的两组合法近似，若带相交，则 $|u'v-uv'|\le2,\ |rs'-r's|\le4$，同一 $N$ 下两者都至多 $1$。不能假设存在两组不平行近似，也不能把 $z'=z$ 当作相容条件。

## 4. 一个根恢复公因数和任意删项条件

在 $N>1$ 时，令 $g_0=\gcd(u,v)$，取 $\alpha u+\beta v=g_0$，记 $t_0=\alpha x+\beta y$。若 $D\ne0$，则 $Dt_0=g_0z-(rv\alpha+su\beta)E$。退化时由上节一次式求 $t_0$。由于两行 $(\alpha,\beta),(-v/g_0,u/g_0)$ 组成行列式为 $1$ 的整数矩阵，对任意整数偏移 $i,j$ 有

$$
\gcd(x+i,y+j)=
\gcd\left(t_0+\alpha i+\beta j,\frac{E+uj-vi}{g_0}\right).
$$

零偏移给 $c$。令 $\delta_i=2i-k-1$，则 $h_{ij}=\gcd(m+i,n+j)=\gcd(x+\delta_i,y+\delta_j)/2$。若同一点有两条一次式且一次行列式绝对值为 $1$，可取两个平移截距的公因数直接恢复平移中心公因数。绝对值为 $2$ 时结果至多多一个因子 $2$。见 [PrimitiveRoot](../LeanSmallProblems/Erdos677/PrimitiveRoot.lean)。

[RootMatrix](../LeanSmallProblems/Erdos677/RootMatrix.lean) 证明切换覆盖同一点的观测后，中心公因数与全表 $h_{ij}$ 都不变。任意正项子矩形的格子最小公倍数等于该行集与列集各自最小公倍数的公因数。碰撞等价于每行恢复 $m+i$ 且每列恢复 $n+j$。

对任意保留集 $S\subseteq[1,k]$，正反窗口商为

$$
Q_+(S)=\frac{d}{\operatorname{lcm}_{i\in S}h_{ii}},\qquad
Q_-(S)=\frac{X}{\operatorname{lcm}_{i\in S}h_{k+1-i,i}}.
$$

空集最小公倍数取 $1$。两个分母也分别等于 $d,X$ 与 $\operatorname{lcm}_{i\in S}(n+i)$ 的公因数。正向取 $x_i=m+i,\ \varepsilon=1$，反向取 $x_i=m+k+1-i,\ \varepsilon=-1$，记 $y_i=n+i$。删掉的项进入系数

$$
a_S=A\prod_{i\notin S}x_i,\qquad b_S=B\prod_{i\notin S}y_i,\qquad
g_S=\gcd(a_S,b_S).
$$

[SignedDeletion](../LeanSmallProblems/Erdos677/SignedDeletion.lean) 的检验包括 $g_SQ_\varepsilon(S)\mid|\varepsilon^{|S|}b_S-a_S|$、逐项删除的精确公因数、任意阶截断同余及约分版本。通过第 $j$ 阶检验推出

$$
g_S Q_\varepsilon(S)^{j+1}\mid |AP_m-BP_n|.
$$

[RootWindows 中的 Observation.joint_windows_iff](../LeanSmallProblems/Erdos677/RootWindows.lean) 把周期同余、以上全部集合与阶数的正反检验、原有配对窗口及奇长中心界合并为 $\operatorname{joint}_p(z)$。若 $k=2h+1,\ h>0$，中心界为

$$
h_{h+1,h+1}^3 Q_+([1,k])Q_-([1,k])< L_h^2(B-A)(n+h+1).
$$

对可接受根，$\operatorname{joint}_p(z)$ 与碰撞等价。这个等价包含全部窗口。给定子族是否足够，需要另证。

## 5. 两种互补的有限判据

### 两个相邻反向单格，阶数只依赖长度

设一族保留集对 $X$ 的每个素因子 $\lambda$ 都有一组，其中各个 $n+i$ 均不被 $\lambda$ 整除。若该族都通过反向第 $j$ 阶检验，[DeletionCover.normalized_dvd](../LeanSmallProblems/Erdos677/DeletionCover.lean) 给出 $X^{j+1}\mid\Delta_0$。此处要用约分后的同余恢复每个素数的完整幂次，不能在上一节的整除中直接约去全表公因数。任意两个相邻单点集都满足这个覆盖条件。

[AdjustedGap](../LeanSmallProblems/Erdos677/AdjustedGap.lean) 从 $\mathcal E$ 推出

$$
2(H+F)\Delta_0\le kF\max(U,V).
$$

具体地，两侧的比值平方都至多为 $(1+F/H)^k$，再用 $(1-t)^{k/2}\ge1-kt/2$。由 [PrecisionSaving](../LeanSmallProblems/Erdos677/PrecisionSaving.lean) 的 $X^4\le50(H+F)$、$k!\max(U,V)\le P_m<X^k$ 及 $k\ge10$ 时 $50kK^4\le k!$，取

$$
j_k=\begin{cases}k-5&k\ge10,\\ k-1&2\le k<10.\end{cases}
\qquad\Delta_0<X^{j_k+1}.
$$

所以任意相邻两个反向单点集都通过第 $j_k$ 阶检验，等价于 $\operatorname{joint}_p(z)$。若失败，[RootTerminal 中的 Observation.common_prime](../LeanSmallProblems/Erdos677/RootTerminal.lean) 保证存在**同一个** $\lambda\mid X$，使所有覆盖该点的观测中，避开 $n+i\equiv0\bmod\lambda$ 的非空保留集都在这一阶失败。

[RootObstruction 中的 Observation.obstruction_iff](../LeanSmallProblems/Erdos677/RootObstruction.lean) 给出反向。这样的素数只须把所有通过的单点限制在 $n+i\equiv0\bmod\lambda$，就能排除碰撞，因为 $\lambda$ 不会同时整除两个连续整数。允许没有通过的单点。对这些通过的单点，$\lambda\mid h_{k+1-i,i}$，在 $N>1$ 时还有

$$
2\lambda\mid E+(u+v)\delta_i,\qquad
2\lambda\mid z+(rv+su)\delta_i.
$$

这里的素数来自失败假设。若要反过来攻克原题，须独立给出对每个可接受根都有效的素数或另一项必败证据。

### 任意相邻两列，只用零阶

重新从原始区间出发。任意格 $(i,j)$ 取 $w=m+i,\ t=n+j$，定义

$$
a_i=A\prod_{s\ne i}(m+s),\quad b_j=B\prod_{s\ne j}(n+s),\quad
c_{ij}=\gcd(a_i,b_j),\qquad Q_{ij}=\frac{w+t}{h_{ij}}.
$$

[CellCancellation](../LeanSmallProblems/Erdos677/CellCancellation.lean) 与 [ThinTest.exact_cell](../LeanSmallProblems/Erdos677/ThinTest.lean) 无须碰撞或幂界就给出

$$
\boxed{\quad Q_{ij}\mid a_i/c_{ij}+b_j/c_{ij}\quad\Longleftrightarrow\quad Q_{ij}\mid\Delta_0.\quad}
$$

证明时，分别将 $(w,t)$ 和 $(a_i,b_j)$ 约分成 $(w',t')$ 和 $(a',b')$。有 $\gcd(w'a',t'b')\mid w't'$，故与 $w'+t'$ 互素。两乘积之比依旧为 $V:U$。在模 $w'+t'$ 下用 $t'\equiv-w'$ 即得等价。更一般地，对整数 $\alpha,\beta$ 和与二者各自互素的正模数 $Q$，若 $Q\mid\alpha w'+\beta t'$，则 $Q\mid\beta a'+\alpha b'$ 当且仅当 $Q\mid\Delta_0$。

任意格集的全部检验可以取模数的最小公倍数合并。固定 $0\le b\le k-2$，取

$$
\mathcal T_b=\{(i,b+2),(i+1,b+1):1\le i\le k-1\}.
$$

每对格子的和都是 $D_i=m+n+b+i+2$。如果两格模数都整除同一整数 $W$，就有 $D_i\mid(n+b+2)W$ 和 $D_i\mid(n+b+1)W$，相减得 $D_i\mid W$。因此 [ThinCover.twin_lcm](../LeanSmallProblems/Erdos677/ThinCover.lean) 平移后给出

$$
\operatorname{lcm}_{(i,j)\in\mathcal T_b} Q_{ij}=M(m+n+b+2,k-1).
$$

[ThinSize.strict_pred_from](../LeanSmallProblems/Erdos677/ThinSize.lean) 证明，在 $\mathcal E$ 下对所有 $a>m$ 都有 $\Delta_0<M(a,k-1)$。其关键是

$$
(m+1)K^3<2(H+F),\qquad
k!\max(U,V)\le P_m\le(m+1)(k-2)!\,M(a,k-1).
$$

将它们代入上面的差值界，约去 $k!=kK(k-2)!$ 即得。因此对于可接受根，

$$
\boxed{\quad
\mathcal T_b\text{ 全通过}\ \Longleftrightarrow\ \Delta_0=0\
\Longleftrightarrow\ \operatorname{joint}_p(z).
\quad}
$$

这一步在任意高度成立。去掉 $\mathcal E$ 后，$k\ge3$ 时在 $\mathcal T_b$ 上补 $(k,b+2),(k-1,b+3)$，$b+3\le k$，得到 $2k$ 格和长度 $k$ 的模数区间，此时 $\Delta_0<M(m+n+b+2,k)$ 无条件成立。零阶检验仍用其余项构成的系数，未把问题化成两个单独数字的比较。

## 6. 复盘和下一步

[ThinTest.all_twin](../LeanSmallProblems/Erdos677/ThinTest.lean) 对任意 $k\ge2$ 固定一个合法 $q$，再固定一对相邻列。该长度的原猜想等价于对每组模 $q$ 的观测及每个可接受根，$\mathcal T_b$ 中至少有一格不通过。$k=1$ 已有独立证明。失败会跨所有覆盖同一点的观测传递，每对相邻列都出现失败，但具体失败格可以不同。这里没有把任意高度化成有限多带。

本轮比较了换近似、提高同一窗口的阶数、平移到多条反对角线三条路线。第一条给出了间隔和排除范围，重复换参保留 $\mathcal E$ 上的点。第二条压缩了阶数，但共同素数的存在还依赖失败。第三条独立证明了两列合并的精确模数。继续增加同类格子只会加强对 $\Delta_0$ 的整除，零仍通过每个模数。即便取贝祖权重使 $\beta a'+\alpha b'=1$，碰撞时恰有 $(a',b')=(t',w')$，权重同时把拟用的模数降到了 $1$。

下一步应当利用相邻格系数共享同一段乘积这一限制。一个具体目标是固定 $b=0$，直接从 $a_i(m+i)=a_{i+1}(m+i+1)$、$b_1(n+1)=b_2(n+2)$ 和周期损耗，控制每个 $D_i$ 的素数幂在两套约分系数中的分配，找出至少一个不能通过的整除。若推导只得到 $D_i\mid\Delta_0$，它就仍在重复本轮等价式。尚无对任意长度的必败证明，不能据此判断猜想已接近解决。

## 7. 核验范围

新增 22 个模块并调整 3 个证明文件及统一入口。Lean MCP 的 `lean_diagnostic_messages` 对这 26 个文件均返回完整、无超时、空诊断。客户端在返回结果并退出清理时另报 `Event loop is closed`。运行 `lake build LeanSmallProblems.Erdos677.All` 成功。对本轮 25 个证明文件的 237 条公开定理和引理逐条 `#print axioms`，其中 209 条在新增模块中。依赖仅涉及 `propext`、`Classical.choice`、`Quot.sound`。没有数值枚举。原题文件的主定理仍含 `sorry`，这些证明未依赖它。
