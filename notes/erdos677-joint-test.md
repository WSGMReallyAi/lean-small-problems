# Erdős 677　把双侧真实导数平方同时放在一个整数上

以下是纸笔构造。核心问题是，真实窗口的最高素数幂位置与来自它自身的平方，能否被同一个整数同时保留。记 $P=P_k$，$M_x=\operatorname{lcm}(x+1,\ldots,x+k)$，$f_x=P(x)/M_x$，$R_x=P'(x)/f_x$，$L=L_k$。考虑 $0\le x,\ y\ge x+k$，令 $B/A=f_y/f_x>1$ 既约，$J=B f_x=A f_y$。取
$$
 G=\gcd(M_x,M_y),\quad \Omega=G/L,\quad a=M_x/G,\quad b=M_y/G.
$$
实际同值要求 $a=b=1$，此时 $z=BP(x)=AP(y)=J M_x=J M_y$。下面先暂时放宽两项等式为同余，再精确追踪重新加入高度限制会发生什么。

## 1　无需同值的大平方，及一个含全部指定位置的实现定理

固定任意素数长度 $k\ge3$，任意允许的两组损耗相位 $x_0,y_0\bmod L$，仅要求 $f_{x_0}<f_{y_0}$。取任意有限素数集 $\Sigma$ 包含全部 $p\le k$，每个素数指定同一格 $(i_p,j_p)$ 和阶数 $a_p>l_p=v_p L$，要求 $p^{l_p}\mid x_0+i_p,y_0+j_p$。可在每个格附加一个不同的大素数。任取 $h\ge1$ 和仅含 $\Sigma$ 中素数的整数 $D\ge1$。

存在任意高的真实不交窗口满足
$$
\begin{gathered}
 x\equiv x_0,\quad y\equiv y_0\pmod L,
 \qquad v_p(x+i_p)=v_p(y+j_p)=a_p\quad(p\in\Sigma),\\
 G=\prod_{p\in\Sigma}p^{a_p},\quad
 D\Omega^h\mid b-a,\qquad
 0<M_y/M_x-1=x^{-2+o(1)},\\
 \gcd(R_x,R_y)=1,\qquad
 \gcd(R_xR_y,M_xM_y)=1.
\end{gathered}                                                     \tag{1}
$$
其中 $k$ 和预先指定的数据固定后再取高度。最后一行是在[原联合秩构造](erdos677-joint-rank.md)第 5–6 节上新增的，下一节给出证明。

对于这些窗口，记 $z_x=J M_x$，$z_y=J M_y$。存在同一个正整数 $z$ 和 $T=z/J$ 满足
$$
 \begin{gathered}
 M_x,M_y\mid T,\quad
 v_pT=\max(v_p M_x,v_p M_y)\quad(p\mid M_xM_y),\\
 T/M_x\equiv1\pmod {D\Omega^h R_x^2},\qquad
 T/M_y\equiv1\pmod {D\Omega^h R_y^2},\\
 R_x^2\mid N_{F_B^*}(z),\qquad R_y^2\mid N_{F_A^*}(z),\qquad
 (R_xR_y)^2\mid N_{F_B^*F_A^*}(z).
 \end{gathered}                                                   \tag{2}
$$
$F_B^*,F_A^*$ 及 $N$ 见[临界值配对](erdos677-critical-pairs.md)。这里确实保留两个来自真实窗口的整个导数因子，甚至原有的全部共同最高位置在 $T$ 中没有丢失或升高。**没有**让 $T$ 的每个素数幂都同时出现在两段。否则 $M_x,M_y\mid T$ 将直接恢复原始同值。这一构造不声称有 $z=BP(x)=AP(y)$。

先固定数据，令 $H=\log(y+1)$。可以使
$$
 (3k-2)H-O_{\rm data}(1)\le\log z\le (6k-4)H+o_{\rm data}(H).
                                                                    \tag{3}
$$
然后让素数 $k$ 趋于无穷，每个长度可分别选取任意有限数据与精度，再把 $H$ 选得足够高。得到 $H/\log k\to\infty$、$\log(R_x R_y)\sim2kH$，故在 (1)–(2) 上任何固定 $\epsilon>0$ 的 $\log(R_xR_y)\le(2-\epsilon)kH$ 都失败。这里的 $H$ 是窗口高度，不能把 $\log z$ 当成 $kH$。

## 2　加强二维筛，导数与成员的全部交叉公因数

沿用[原构造](erdos677-joint-rank.md)中公式 (13) 的单位提升，先解出两起点在 $p^{a_p+s_p}$ 下的剩余类，$s_p=v_p D+h(a_p-l_p)$。我们要求的正是
$$
 M_x/p^{a_p}\equiv M_y/p^{a_p}\pmod {p^{s_p}}.
$$
由于所有小素数都在 $\Sigma$，两侧各有一个唯一最高位置。相应的 $R_x=\sum_i M_x/(x+i)$ 在该素数处恰有一项是单位，故为单位，$R_y$ 同理。

置 $U(X)=P(X)P'(X)$，$d=2k-1$。对每个 $p\notin\Sigma$ 只需避免 $U(x)\equiv U(y)\equiv0\bmod p$。注意 $p>k$ 时 $P$ 的根均为单根，所以同侧 $P,P'$ 自动互素于该处。取 $P_0=100d^2$，对 $p\le P_0$ 且 $p\notin\Sigma$，选两侧都非根的类。此处不能只用 $\deg U<p$，因为 $k<p\le2k-1$ 时不成立。可取 $x\equiv y\equiv t\bmod p$，其中 $t$ 是 $P$ 的非根且 $P'(t)\ne0$，如果存在。若不存在，则该素数必须在 $\Sigma$ 中另行处理。实际上 $p=k+1$ 不是素数，因为 $k$ 为奇素数；对每个 $p\ge k+2$，若 $P'$ 在所有 $t=0,\ldots,p-k-1$ 消失，则
$$
 0=\frac{P'(1)}{P(1)}-\frac{P'(0)}{P(0)}
 =\frac1{k+1}-1\not\equiv0\pmod p.
$$
因此总有可选类。以中国剩余定理合并成模 $Q$ 的剩余类。

照原构造 (15)–(16) 取连分数相邻逼近形成的行列式为一的格点方框，写成
$$
 x=X+Q(ri+qj),\qquad y=Y+Q(si+pj),\qquad
 0\le i,j<S,\quad |rp-qs|=1 .
$$
交换两个坐标方向无妨，取 $p,q$ 为较大收敛分数的正分子、分母，其余系数 $O_k(q)$。令 $S=\lceil C_k\log q/\log\log q\rceil$，常数稍后增大。整个方框仍落在所需同余类，$x,y\asymp_{\rm data} q S$ 且 $y+c-\xi(x+c)\asymp_{\rm data} S/q>0$，其中 $c=(k+1)/2,\ \xi=(B/A)^{1/k}$。所以 $0<M_y/M_x-1=x^{-2+o(1)}$，用 $P(t)=(t+c)^k(1+O_k(t^{-2}))$ 即得。

对 $P_0<\ell\le S$ 且 $\ell\nmid Q$ 的素数，模 $\ell$ 下两坐标变换可逆，至多 $d^2$ 对禁止类，故共禁
$$
 \le4 d^2 S^2\sum_{n>P_0} n^{-2}< S^2/10 .
$$
若 $\ell>S$，固定 $i$ 对 $j$ 消元。两个 $j$ 多项式 $U(x),U(y)$ 的结式 $K_i$ 除至多 $d^2$ 个 $i$ 外均为非零整数。因为每对复根 $\alpha,\beta$ 要求 $x=\alpha,y=\beta$，方框的仿射变换可逆，所以至多确定一个 $i$。丢掉例外行至多损失 $d^2 S$。余下各行的 $\log|K_i|\le C'_k\log q$，由 $2d$ 阶行列式及系数大小即得，$C'_k$ 在 $q$ 充分大后只依赖 $k$。每个可能的 $\ell$ 整除 $K_i$，每行至多 $C'_k\log q/\log S$ 个这种素数。又 $p,q$ 互素，至少一个 $j$ 方向在模 $\ell$ 下可逆，$U$ 的首项为 $k$，故每个素数至多禁 $d$ 个 $j$。取 $C_k$ 充分大，损失少于 $S^2/3$。剩下的格点给出 (1)。此处完全没有逐个枚举模数。

## 3　共同整数的构造与反向高度障碍

因为 $k$ 为素数，$P'$ 的倒数多项式在 $k$ 处 Eisenstein，故全部临界点在一个共轭轨道。$B>A$ 使两组临界值不交，参见[归一化导数](erdos677-transfer-boundary.md)。特别是 $F_B^*=F_B$、$F_A^*=F_A$。由该处全导数的证明，分别有
$$
 R_x^2\mid N_{F_B}(z_x),\qquad R_y^2\mid N_{F_A}(z_y)
$$
且只需各自的真实 $M_x$ 和 $M_y$。现在令 $T=Gab t$，取
$$
 bt\equiv1\pmod {R_x^2},\quad at\equiv1\pmod {R_y^2},\qquad
 bt\equiv at\equiv1\pmod {D\Omega^h}.
$$
因为 $a,b$ 互素且 $D\Omega^h\mid b-a$，最后两项相容。由 (1)，这三组模数两两互素，且对应乘数均为单位。故解为模 $W=D\Omega^h R_x^2R_y^2$ 的一类。还可取 $t$ 与 $M_xM_y$ 互素，且 $t\le W\exp(o_{\rm data}(H))$。事实上在这个类的连续 $N$ 项中对 $p\mid M_xM_y,p\nmid W$ 筛掉一类。容斥下界为 $N\prod_p(1-1/p)-2^w\ge N 2^{-w}-2^w$，$w$ 为这些素数个数。因 $w!\le M_xM_y$ 且 $k$ 固定，有 $w=o(H)$，取 $N=2\cdot4^w$ 即可。于是 $z=JT$ 满足前两行 (2)。

若 $p\mid R_x$，则 $p\nmid z_x$，且 $z\equiv z_x\bmod R_x^2$。本原整式 $F_B$ 在 $p$ 处的系数至少一个是单位，故 $F_B(zX)$ 和 $F_B(z_xX)$ 的内容均为单位。代入同余后便保留整个 $R_x^2$。同理保留 $R_y^2$，Gauss 引理给乘积版本。取 $H$ 足够大时各取值非零。这就证明 (2)。

固定数据令高度趋于无穷，有 $\log M_x,\log M_y=kH+O_{\rm data}(1)$，$\log R_x,\log R_y=(k-1)H+O_{\rm data}(1)$，代入 $W$ 给 (3) 的上限。又 $b>1$ 及 $bt\equiv1\bmod R_x^2$ 给 $bt\ge1+R_x^2$，由 $z=J M_x bt$ 即得下限。

## 4　精确恢复与闭合性

对任何正整数 $T$ 以及任一实际窗口 $x$，有
$$
 M_x\mid T,\quad T/M_x\equiv 1\pmod{R_x^2},\quad
 T<M_x(1+R_x^2)
 \quad\Longrightarrow\quad T=M_x .
$$
两个窗口同时使用，若两边均通过此严格高度上限，则 $T=M_x=M_y$。这给完全保留导数平方所在原始剩余类时的恢复判据。仅有 $R_x^2\mid N_{F_B}(JT)$ 并不保证 $T/M_x\equiv1\bmod R_x^2$，因为同一个多项式可以有别的根类。不能偷换成这一更强的精度。

(1)–(3) 排除了不限制共同整数高度、只控制已有共同素数幂和两份大平方的一类闭合方案。缺口有两个。第一，构造中的 $\log G/(kH)$ 可趋于零，未获得两段全部最高幂的共同覆盖。第二，辅助 $z$ 高于真点的自然尺度。补入精确的全部覆盖或原始根类下的自然高度，会直接恢复同值，不能仅由恢复公式推出矛盾。因此下一步应留意能否在较弱信息下约束共同整数的高度，例如只保留一部分原始平方根类与一部分共同位置，而不预设每个素数幂均命中。
