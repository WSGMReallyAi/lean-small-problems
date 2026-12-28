# Erdős 677 的逐格精度、幂次方向和多项式下界

2026-12-28。记 $k>0$，$M_m=\operatorname{lcm}(m+1,\ldots,m+k)$，$P_m=\prod_{i=1}^k(m+i)$，$L=\operatorname{lcm}(1,\ldots,k)$，$F=(k-1)!$。起点为非负整数。记
$$
 G=\gcd(M_m,M_n),\quad V=M_m/G,\quad U=M_n/G,\quad \Delta_0=|V-U|.
$$

**证明范围。** §§1–3 的有限公式不依赖外部猜想。它们给出不相等时通过各阶检验的严格限制，也解释了为何单纯继续升阶不能排除真碰撞。§4 的数域次数、方向误差与 §6 的有限乘积下界同样无条件。§§5–7 的渐近分离结论是以外部雅可比估计 (J) 为前提的纸笔推导。§8 列出本地 Lean 的范围。原题仍开放。

## 1. 所有格的读数在同一条射线上

取 $1\le i,j\le k$，$z=(i,j)$。定义
$$
 x=m+i,\quad y=n+j,\quad g=\gcd(x,y),\quad x'=x/g,\quad y'=y/g,
 \quad u_z=g/\gcd(g,L),\quad D_z=L/\gcd(g,L).
$$
这里的 $u_z$ 即以往的 $U_{ij}$，$D_z$ 是需要清掉的分母，二者互素。设
$$
 \tau_m=\frac{M_m}{k\binom{m+k}{k}},\quad
 C_i=\binom{k-1}{i-1},\quad R_i=\binom{x-1}{i-1}\binom{x+k-i}{k-i},\quad r_i=M_m/x .
$$
另一段记为 $\tau_n,C_j,R'_j,r'_j$。由 [Cross.scale](../LeanSmallProblems/Erdos677/Gcd.lean)，$\tau_m$ 是 $L$ 的正因子。也可用 $\tau_m=F/(P_m/M_m)$ 及[周期损耗](../LeanSmallProblems/Erdos677/Period.lean)从起点剩余类读取。二项式恒等式给 $\tau_mR_i=C_i r_i$。把 $\tau_m C_j,\tau_n C_i$ 这两个数同时除以其最大公因数，得到互素正整数 $a_z,b_z$。写
$$
 A_z=a_z R_i x',\qquad B_z=b_z R'_j y',\qquad c_z=\gcd(A_z,B_z).
$$
则
$$
 \boxed{(A_z,B_z)=c_z(V,U),\qquad \gcd(c_z,u_z)=1.}                  \tag{1}
$$
第一式由 $a_zR_i r'_j=b_zR'_j r_i$ 与 $x r_i=M_m,\ y r'_j=M_n$ 直接得到。

对任一素数 $p$，若 $p\nmid r_i$，则 $x$ 已在这一段取到 $p$ 的最高幂，此时 $p\nmid R_i$。看左侧或右侧二项式的一步递推 $d B_{\rm new}=B_{\rm old}(x\pm d)$。若首次出现 $p\mid B_{\rm new}$，则 $p^{1+v_p(d)}\mid x\pm d$。因为 $x\pm d\mid M_m=xr_i$，该幂也整除 $x$，故整除 $d$，矛盾。若另有 $p\nmid r'_j$，由交叉等式及本原性得到 $p\nmid a_zb_z$，再由 $\gcd(x',y')=1$ 得 $p\nmid c_z$。对 $p\mid u_z$，有 $p^{v_p(g)}>k$，两段中各只有当前位置能被该幂整除，满足两侧的最高幂条件。这就证明了 (1)。

**不丢掉小素数。** 任取格集 $S\subseteq [k]^2$，若每个素数 $p$ 都有某个 $z\in S$ 满足 $p\nmid r_i r'_j$，则 $\gcd_{z\in S}c_z=1$。整表必满足这个条件，允许不同素数选不同格。对任意 $d\in\mathbb N$ 和任意满足 $f(cx,cy)=c^d f(x,y)$ 的非负整数值函数，
$$
 \boxed{\gcd_{z\in S} f(A_z,B_z)=f(V,U).}                             \tag{2}
$$
分别取坐标函数、绝对差、任意整数齐次式的绝对值即可。取坐标函数后甚至无需逐格求 $c_z$。覆盖条件是充分条件，对单个读数直接取最简比也可读回 $V/U$。这里精确恢复用的是完整读数，以下只用截断读数时限制在 $u_z$ 的幂的因子上。

## 2. 左右两侧共用一个截断次数

固定格，简写 $u=u_z,\ D=D_z$，置 $b_d=(L/d)x'$。由 $gD=uL$，有 $d u b_d=D x$。定义整数多项式
$$
 B_{m,i}(T)=
 \prod_{d=1}^{i-1}(-D+b_d T)\prod_{d=1}^{k-i}(D+b_d T),
 \qquad B_{m,i}(u)=D^{k-1}R_i .
$$
对任意 $h\ge0$ 令 $[B]_{<h}$ 保留总次数小于 $h$ 的项。乘一次因子 $c+b_d T$ 时，新值为 $c[B]_{<h}(u)+u b_d[B]_{<h-1}(u)$，第零阶恒取零。以常数 $1$ 起步，左侧的各阶输出直接作为右侧的各阶输入。这是 [PeakJet.side](../LeanSmallProblems/Erdos677/PeakJet.lean) 的整数递推。
$$
 J_{m,z,h}=a_z x'[B_{m,i}]_{<h}(u),\qquad
 J_{n,z,h}=b_z y'[B_{n,j}]_{<h}(u).
$$
对任意 $t\mid u^h$，两者分别同余于 $D^{k-1}A_z,D^{k-1}B_z$。消去 $D^{k-1}c_z$ 得
$$
 \boxed{J_{m,z,h}\equiv J_{n,z,h}\pmod t\quad\Longleftrightarrow\quad t\mid\Delta_0.} \tag{3}
$$
这把[本原线性方向](erdos677-cell-directions.md)的一阶必要条件推广到任意阶和任意实际区间对。$h=1$ 只读带符号的 $a_z x', b_z y'$，符号为 $(-1)^{i-1},(-1)^{j-1}$。$h\ge k$ 已读取完整乘积。模数可含小素数的高层。此处从一开始就在每个格上约分，不需要再从模数中除去[旧行列式](erdos677-joint-height.md)的周期倍数，也没有假设旧倍数和全表乘积互素。

## 3. 在不相等时，究竟有多少精度能通过

任取 $S\subseteq [k]^2$，任意逐格阶数 $h_z$，任意 $t_z\mid u_z^{h_z}$。不同格的 $u_z$ 两两互素，令 $Q=\prod_{z\in S}t_z$。由 (3)
$$
 \boxed{\text{全部通过}\quad\Longleftrightarrow\quad
 Q\mid\Delta_0\quad\Longleftrightarrow\quad GQ\mid |M_m-M_n|.}          \tag{4}
$$
这不要求区间有次序，允许空集和零阶。若 $n+k<m$，还可同时接入[任意高度判据 §3](erdos677-joint-height.md)中另一格集、共同尺度、正反窗口和素数表的合法检验。总模数恰为 $\operatorname{lcm}(Q,Q_*)$，同一层不能算两次。

全表同阶且 $t_z=u_z^h$ 时，由 [MatrixLaw.mass_rect](../LeanSmallProblems/Erdos677/Matrix.lean) 和 $L\mid G$ 得 $L\prod_z u_z=G$。所以
$$
 \boxed{\text{全表通过第 }h\text{ 阶}\quad\Longleftrightarrow\quad
        G^{h+1}\mid L^h|M_m-M_n|.}                                    \tag{5}
$$
若 $M_m\ne M_n$，通过意味着 $GQ\le |M_m-M_n|<M_*=\max(M_m,M_n)$。特别是 $G^{h+1}\ge L^h M_*$ 时，全表第 $h$ 阶通过等价于真实相等。若 $n+k\le m$ 且 $P_m\le H_0 FG$，沿用 [HeightProbe.dist_lt](../LeanSmallProblems/Erdos677/ProbeMod.lean)，通过还要求 $kQ<H_0 L$。单向真整除 $M_m\mid M_n,\ M_m\ne M_n$ 时可取 $H_0=1$。

**失败的总量。** 取固定 $h\ge1$，用 $S$ 收集所有通过 $u_z^h$ 的格。若不相等，则
$$
 \sum_{z\notin S}\log u_z >
 \log(G/L)-\frac1h\log(M_*/G).
$$
沿 $k\to\infty$，若 $\log L=o(\log M_*)$ 且 $\log G/\log M_*\to\gamma$，则失败部分占 $\log M_*$ 的下极限至少为 $\max(0,\gamma-(1-\gamma)/h)$。单向真整除时甚至有 $\sum_{z\in S}\log u_z<\log(L/k)/h$。这些对数推论是 (4) 的纸笔换算。

**限制。** 当 $M_m=M_n$，所有模数都整除零。式 (4) 的严格高度比较只能用于非零差。本节揭示升阶后重复观测的对象，无法单凭它推出原题。下文改用一个能独立证明非零的数。

## 4. 方向的精确次数障碍

以下取 $m\ge n+k$，只要求 $M_m\mid M_n$。由 [Packets.small_ratio](../LeanSmallProblems/Erdos677/Packets.lean) 可取
$$
 0<A<B,\qquad B\mid L,\qquad A P_m=B P_n,\qquad \xi=(B/A)^{1/k}.
$$
系数允许未约分。因为 $B\le L\le 4^k$，有 $1<\xi\le4$。夹住两端的乘积得 $|m-\xi n|\le4k$。在 $H=\log m$ 满足 $H/k\to\infty$ 时，$n\asymp m$ 且 $|m/n-\xi|\le\exp(-H+o(H))$。

取任意正整数 $t$，写 $t/k=s/e$ 为既约比。设 $E$ 是次数 $D'$ 的数域。若 $\alpha\in E$ 满足 $A^s\alpha^e=B^s$，对任意 $v_p(B)\ge v_p(A)$ 取范数再取 $p$ 进赋值，得
$$
 e\,v_p(N_{E/\mathbb Q}\alpha)=sD'(v_p(B)-v_p(A)),
 \qquad e\mid D'(v_p(B)-v_p(A)).
$$
由于 $B\nmid A$，某个净赋值严格为正，且不超过 $\lfloor\log_2 k\rfloor$。所以
$$
 \boxed{e>D'\lfloor\log_2 k\rfloor
   \quad\Longrightarrow\quad A^s\alpha^e\ne B^s.}                      \tag{6}
$$
这把[原有范数论证](erdos677-subspace-read.md)从 $t=1$ 推到约分后的任意幂。同样，只要有一处净赋值不满足对应的整除式就足够。

接下来用到的复数不等式也不含外部输入。若 $|\alpha-\xi^t|\le1$，令
$$
 \theta=A^s\alpha^e/B^s=(\alpha/\xi^t)^e .
$$
由于 $\xi^t\ge1$，逐次相乘估计误差有
$$
 |\theta-1|\le 10^e|\alpha-\xi^t| .                                    \tag{7}
$$
[PeakPower.transfer](../LeanSmallProblems/Erdos677/PeakPower.lean) 在复数中证明 (7)。放大代价只取决于 $e$，不随 $\xi^t$ 的大小上升。

## 5. 只用两个对数微分的外部桥梁

**以下引入 (J)。** 这里直接使用[外部接口和绝对值约定](erdos677-jacobian-bridge.md#2-外部命题-j-的精确接口)。固定 $D$。取任意随指标变化的数域 $E$，$[E:\mathbb Q]\le D$，取 $\theta\in E\setminus\{0,1\}$。记 $d_E=\log|\operatorname{Disc}E|/[E:\mathbb Q]$，$h$ 为绝对对数高度，
$$
 N_E(\theta)=\sum_{v\nmid\infty,\ |\theta|_v\ne1} w_v\operatorname{step}_v .
$$
当 $H\to\infty$，若 $h(\theta)=O(H)$，则 (J) 蕴含
$$
\begin{split}
 &\sum_{v\mid\infty} w_v\log^+\left|\frac{\theta}{\theta-1}\right|_v\\
 &\quad+\sum_{\substack{v\nmid\infty\\|\theta-1|_v<1}}
      w_v\left(\log\frac1{|\theta-1|_v}-\operatorname{step}_v\right)
 \ \le\ N_E(\theta)+d_E+o(H).                                         \tag{8}
\end{split}
$$
两项均非负。第二项中仅一次出现的素理想贡献为零。这里 $\log^+ x=\max(0,\log x)$。

**证明。** 反设沿某子列左边超过 $N_E(\theta)+d_E+cH$，其中 $c>0$ 固定。固定的非零有理多项式只有有限多个复根。若其中任一多项式在无限多个 $\theta$ 处为零，则相应高度有界，左边也有界，因为由乘积公式它不超过 $h(\theta/(\theta-1))$。因此把 $\mathbb Q(T)$ 在 $\theta$ 上代入，分母为零时随意补值，每个固定有理式都最终合法，域运算分别最终成立，且高度为 $O_f(H)$。取非主超滤，满足 (J) 的求值假设。基取 $d\log T$，只给两个单分量元组 $T,T-1$，其行列式分别是 $1,T/(T-1)$。

在无穷处选择收益较大者。在 $|\theta-1|_v<1$ 的有限处选第二个，此时 $|\theta|_v=1$，扣除一步。在其余有限处选第一个，总代价恰为 $N_E(\theta)$。对 (J) 取精度 $c/2$ 即矛盾。这一论证允许每处各自选择，元组族从始至终只有两个。

**用于幂次方向。** 设 $k\to\infty,\ H/k\to\infty$，$t/k=s/e$，固定 $D,C>0$，并要求
$$
 e>D\lfloor\log_2 k\rfloor,\qquad s\log B\le C H,\qquad
 [\mathbb Q(\alpha):\mathbb Q]\le D,\qquad e\,h(\alpha)\le C H .         \tag{9}
$$
所有复嵌入和所有这些数据一致地满足
$$
 \boxed{\qquad \log^+\frac1{|\alpha-\xi^t|}=o(H).\qquad}                \tag{10}
$$
这里 $t$ 可以增长。这个结论只要求 $0<A<B,\ B\mid L$ 和 (9)，不依赖碰撞本身。

反设误差至多 $\exp(-cH)$。$\alpha=0$ 显然不可能。取 $E=\mathbb Q(\alpha)$，由 (6) 知 $\theta\ne1$，(7) 给 $|\theta-1|\le\exp(-cH+o(H))$。所以 (8) 的第一项至少为 $(cH-o(H))/D$。另一方面
$$
 h(\theta)\le e h(\alpha)+s\log B=O(H),\qquad
 N_E(\theta)\le 2h(\alpha)+\log(AB)=o(H).
$$
第二个界来自非单位处的支撑包含关系。每个 $\alpha$ 的非单位处至少有一步，由 $\alpha$ 与 $1/\alpha$ 的高度支付。$A,B$ 的有理素数在上方合计每个至多付 $\log p$，幂次 $s$ 不改变支撑。又 $e\to\infty$，$k=o(H)$。最后，$d_E=O_D(1+h(\alpha))=o(H)$。为核对这一点，设 $\alpha$ 的本原最小多项式首项为 $a>0$，则 $a\alpha$ 为代数整数，$\log a\le D h(\alpha)$，各共轭的对数正部至多 $D h(\alpha)$。用 $a\alpha$ 的幂基判别式控制域判别式即得。现在 (8) 导出矛盾。

**直接范数估计能到哪里。** 仍取满足 (6) 的方向，若 $|\alpha-\xi^t|\le1$，对 $\theta-1\ne0$ 用乘积公式得
$$
 -\log|\alpha-\xi^t|
 \le e\log10+D\bigl(e h(\alpha)+s\log B+\log 2\bigr).
$$
这是无条件的，因为任一指定嵌入的权重至少 $1/D$，并且 $h(\theta-1)\le h(\theta)+\log2$。在 $e h(\alpha)+s\log B=o(H)$ 时已经足够。外部估计给出的实质增量是把这个输入放宽到 $O(H)$，结论仍是 $o(H)$。例如 $t=1$、固定次数且多项式系数为 $k^{O(1)}$ 时，从 $H/(k\log k)\to\infty$ 放宽到 $H\ge c k\log k$。

**为何次数合法。** $\xi$ 的次数可以趋于无穷，但只在选定的复嵌入比较距离。输入 (J) 的是 $\mathbb Q(\alpha)$ 中的 $\theta$，从未把 $\xi$ 添入数域。原有[有理迹方法](erdos677-moving-degenerate.md)使用了二次结构。这一处直接使用两项微分，对任意固定次数都有效。

## 6. 起点对上多项式的统一下界

**有限步骤。** 取 $0\le2\delta\le1$，$|w-\xi^t|\le\delta$，非零整数多项式 $P$。若对 $P$ 的每个复根 $\alpha$ 都有
$$
 |A^s\alpha^e/B^s-1|\ \ge\ 2\delta\,10^e ,
$$
则 $|P(w)|\ge\delta^{\deg P}$。否则有根满足 $|w-\alpha|<\delta$，由 (7) 矛盾。按重数乘回各根的距离，首项系数绝对值至少为一。因而对任意复数 $u,v$，
$$
 |uP(w)+v|\ge |u|\delta^{\deg P}-|v|.                                 \tag{11}
$$
[PeakPolynomial.lower 和 with_tail](../LeanSmallProblems/Erdos677/PeakPolynomial.lean) 验证了这一步，包含重根与常数多项式。

**渐近定理，以 (J) 为前提。** 假设 $M_m\mid M_n,\ m\ge n+k,\ k\to\infty,\ H=\log m,\ H/k\to\infty$。固定 $D,C$，令 $F_0\in\mathbb Z[X,Y]\setminus\{0\}$ 随数据改变，总次数 $d=o(H)$。假设最高次齐次部分为
$$
 (F_0)_d(X,Y)=X^aY^{d-a}P((X/Y)^t),\qquad
 0\le a,\quad a+t\deg P\le d,\quad \deg P\le D .
$$
要求 $t\ge1,\ t=o(H)$，$t/k=s/e$ 既约，且
$$
 e>D\lfloor\log_2 k\rfloor,\qquad s\log B\le CH,\qquad
 e\log\|F_0\|_\infty\le CH ,
$$
其中范数为系数最大绝对值。所有低次部分的单项式均可使用。则
$$
 \boxed{\qquad \log|F_0(m,n)|=dH+o(H).\qquad}                          \tag{12}
$$
特别是最终不会取零。误差使用 $H$ 归一化，即使 $d$ 增长也一样。

**证明。** 令 $w=(m/n)^t$。由 §4 及 $t=o(H)$ 得 $|w-\xi^t|\le10^t |m/n-\xi|\le\exp(-H+o(H))$。$P$ 的各根 $\alpha$ 次数至多 $D$，又 $h(\alpha)\le\log\|P\|_\infty+O_D(1)$。例如用本原最小多项式的 Mahler 测度不超过 $P$ 的 Mahler 测度，后者至多其系数一范数。故 $e h(\alpha)=O(H)$。对非零根，上节的 (8) 已证明 $\log^+(1/|\theta-1|)=o(H)$，零根处 $|\theta-1|=1$。

固定任意充分小的 $\epsilon>0$，取 $\delta=\exp(-\epsilon H)$，由于 $e\le k=o(H)$，最终所有根同时满足 (11) 的条件。主项前的 $u=m^a n^{d-a}$ 满足 $\log u=dH+O(d)=dH+o(H)$。低次部分 $v$ 至多有 $(d+1)^2$ 项，每项绝对值至多 $\exp((d-1)H+o(H))$。由 (11) 取 $\epsilon D<1/2$，再令 $\epsilon$ 任意小可得下界。总和的三角不等式给出上界。

**两个直接应用。**

* 取 $t=1$。对所有固定次数上界、$\log\|F_0\|_\infty=O(H/k)$ 的非零整式，(12) 成立。在 $H\ge c k\log(2k)$、$c>0$ 固定时，允许任意 $k^{O(1)}$ 系数。因此若能在真实候选上构造一个这样的式子，甚至只需 $|F_0(m,n)|\le m^{d-\epsilon}$ 而无需精确为零，就能排除该候选。在双倍中心 $2m+k+1,2n+k+1$ 上的固定次数小系数关系，代回起点仍为 $k^{O(1)}$，也在此列。
* 取 $t\mid k$，则 $s=1,\ e=k/t$。在 $k/t>D\lfloor\log_2 k\rfloor$ 时，允许最高次部分的指数间隔随 $k$ 增长，同时允许 $\log\|F_0\|_\infty=O(tH/k)$。这两个放宽使用同一个约分后的分母。最高次部分的项数受限，低次部分仍可稠密。

**不能直接去掉条件。** 若 $t=k$，$P(Z)=AZ-B$ 在 $Z=\xi^k$ 处确实为零。此时 $e=1$，(6) 不适用。对满足 §4 的数据，$F_0=AX^k-BY^k$ 在 $(m,n)$ 上的绝对值至多 $\exp((k-1)H+o(H))$，由 $|m-\xi n|\le4k$ 和幂差分解直接可得。原乘积方程恰好含有这种最高次部分。这个例子说明代入已有方程会遇到精确重合，未声称存在任何真碰撞。

## 7. 直接复用已有的二次式，绕开分支讨论

[第三极小值 §1](erdos677-curve-step.md) 已对严格五系数候选给出如下纸笔结论。取 $P_*=\max(1,1/\lambda_3)$，$\xi=(B/A)^{1/k}$，$1<\xi\le4$，$Y$ 为较小的双倍中心。若 $P_*\le Y$，有**非零**整系数多项式 $\mathcal P$ 满足
$$
 \deg\mathcal P\le2,\quad \|\mathcal P\|_1\ll k^{12}P_*^2,\qquad
 |\mathcal P(\xi^2+\xi^{-2})|\ll k^{14}P_*^2/Y^2.
$$
不需要按对偶整数 $D,K$ 是否为零另作分析。直接取
$$
 Q(Z)=Z^2\mathcal P(Z+Z^{-1}).
$$
这是次数至多四的非零整数多项式，系数一范数至多 $4\|\mathcal P\|_1$。非零性也可看最高项。取 $H=\log Y$。若沿某子列 $H\ge c k\log(kP_*)$，则 $P_*\le Y,\ H/k\to\infty$。在 (9) 中取 $t=2$，$e=k/\gcd(k,2)$，$s=2/\gcd(k,2)$。各根次数至多四，$e h(\alpha)=O(k\log(kP_*))=O(H)$。由 (10) 对每个根估计再乘回，$|Q(\xi^2)|\ge\exp(-o(H))$。而上界为 $\exp(-2H+o(H))$，矛盾。因此在 (J) 下，
$$
 \boxed{\log Y=o\bigl(k\log(kP_*)\bigr).}
$$
这重新得到[原有有理迹估计](erdos677-moving-degenerate.md)的结论，省去先化到 Pell 方程、判定两个平方读数是否退化和构造四个标记的步骤。两条证明的独有信息不同。旧方法还提供具体有理二次曲线和平方类，新方法只用一个小值，对任意固定次数的方向读数都适用。没有将同一极小值界计为新排除范围。

**回到原题。** 高度 $H\ge c k\log k$ 下，(12) 给出比固定二次读数更普遍的必要条件。它能直接排除任何额外满足上述小值条件的真实候选，也说明仅提高截断阶数不会强迫这种小值。旧的[单格界](erdos677-four-jets.md)在 $H/k\to\infty$ 已经无条件给出 $\max_z\log g_z=o(H)$，无需为它引入 (J)。在所有高度上，(4) 中真实相等仍然对应 $\Delta_0=0$。尤其尚未从原题条件得到 (12) 的反向小值，且 $H=O(k)$ 时 (8) 的代价可与 $H$ 同阶。

下一步可以检验真实区间的多个同余是否共同给出一个整因子。目标是将一个**非零**有界次数整数多项式除以该因子，把系数对数降至 $O(H/k)$，同时保留 $|F_0(m,n)|\le m^{d-\epsilon}$。须同时核对除因子前后的系数、值和最高次部分。直接取原乘积差遭遇 §6 的精确重合，直接取格行列式则受[第三极小值的反向例子](erdos677-cell-projection.md)限制，不能假设辅助向量在每个带都短到所需程度。

## 8. 核验和来源

| 模块 | 无条件核验的部分 |
| --- | --- |
| [PeakUnit](../LeanSmallProblems/Erdos677/PeakUnit.lean) | 10 条，包括本原化、共线性、单位与完整读数的任意子模数 |
| [PeakCover](../LeanSmallProblems/Erdos677/PeakCover.lean) | 6 条，包括小素数、任意最高幂覆盖、所有齐次读数 |
| [PeakJet](../LeanSmallProblems/Erdos677/PeakJet.lean) | 6 条，包括总次数截断与逐格等价式 |
| [PeakFamily](../LeanSmallProblems/Erdos677/PeakFamily.lean) | 8 条，包括合并、整除、严格上限、全表幂次判据 |
| [PeakSlope](../LeanSmallProblems/Erdos677/PeakSlope.lean) | 7 条，包括数域范数、单向整除方向与复数幂差 |
| [PeakPower](../LeanSmallProblems/Erdos677/PeakPower.lean) | 6 条，包括约分后的精确次数障碍和误差传递 |
| [PeakPolynomial](../LeanSmallProblems/Erdos677/PeakPolynomial.lean) | 4 条，包括显式根距离输入下的乘积和低次余项界 |

共 47 条公开定理，逐条打印只出现 `propext`、`Classical.choice`、`Quot.sound`。`lake build LeanSmallProblems.Erdos677.All` 通过。两次 Lean MCP 检查分别覆盖五个和两个模块及各自的汇总文件，均返回完整空诊断。两次客户端均在收到所有响应后退出时报告 Python 事件循环已关闭。未修改原题的证明占位。

本轮复查 [openai/math 固定版本的 (J) 定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticJacobian/HeightCriterion.lean#L41-L74) 和[组装位置](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/RationalReduction.lean#L26-L31)。上游以有理数雅可比界、算术极限定理、对数微分等距和张量界装配有界次数雅可比界，详见[原有审计](erdos677-openai-audit.md)。本地未重新构建上游、未独立打印其公理，也未导入合成算术上同调。式 (8) 的数域估计、(10)、(12)、§7 的渐近推导及先前的对偶格估计未在本地形式化。

本轮用 alphaXiv 和网页检索复查 677、区间最小公倍数同余及一致 abc 与幂次逼近。未找到已核实的全文证明覆盖本页组合结论。式 (8) 也是截断 abc 型估计的一种直接用法，不主张优先权。已有间距和相关独立工作的对照见[文献记录](erdos677-literature.md)及[上轮多区间对照](erdos677-translates.md)。
