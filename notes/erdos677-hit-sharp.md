# Erdős #677 · 每个长度的最小缺额、二倍位置和第二项

2026-12-29。接[同一起点的所有长度](erdos677-hit-density.md)。用户提出把长度、位置和相位的变化放在同一对真实区间上考察。交流中提出的逐长度极值问题、最大共同素数分带及二倍构造启发了本篇。这里给出独立推导，特别处理最大共同素数恰在临界带时的退化。下文不主张首创性。

## 1　问题和结论

令 $x,y$ 为非负整数，$k\ge2$ 为整数，$x+k\le y$。记
$$
 I_z(k)=(z,z+k]\cap\mathbb N,\quad M_z(k)=\operatorname{lcm}I_z(k),\quad L_k=M_0(k),
 \quad G=\gcd(M_x(k),M_y(k)),\quad
 U=M_y(k)/G,\quad V=M_x(k)/G.
$$
默认长度为 $k$。原题的反例要求 $U=V=1$。我们考察固定一个起点后，另一个起点能让晚段对数缺额多小。记
$$
 E(z,k)=\min_{y\ge z+k}\log U(z,y,k),\qquad
 F(z,k)=\min_{0\le x\le z-k}\log U(x,z,k).
$$
$F$ 只在 $k\le z$ 定义。两处都是自然对数，$U$ 为正整数保证第一个最小值也取得。定义
$$
 b_E=\lfloor k/2\rfloor,\qquad
 b_F=k-\left(\lfloor(z+k)/2\rfloor-\lfloor z/2\rfloor\right).
$$

**定理 1（纸笔，依赖 §4、§5 引用的短区间定理）。** 预先任给 $h(X)\to\infty$，允许任意慢。对整数 $X\to\infty$，删去 $[X,2X)$ 中 $o(X)$ 个起点 $z$ 后，以下结论同时适用于所有其余起点、两个方向和所有有定义的 $k\ge\max(2,h(X))$。若只取 $k\ge X^{3/4}$，无须删去任何起点。每个 $o(k)$ 都指除以 $k$ 后趋于零。

当 $z/k\to\infty$ 时，有
$$
 \boxed{\begin{aligned}
 E(z,k)&=b_E\log(z/k)+\tfrac12(1+\gamma)k+o(k),\\
 F(z,k)&=b_F\log(z/k)+\tfrac12(1+\gamma-\log 2)k+o(k),
 \end{aligned}} \tag{1}
$$
其中 $\gamma$ 为欧拉常数。若 $k$ 极慢增长，不能把 $b_E,b_F$ 都换成 $k/2$。例如固定早起点且 $k$ 为奇数，去掉取整就会多算 $\frac12\log(z/k)$。

令 $T=\#\{A\in I_x:2A\in I_y\}$，按所固定的方向取 $b=b_E$ 或 $b_F$，$T_*=k-b$，$\lambda=(y-2x)/k$。对上述短段，任取合法的另一端，记相应最小值为 $D$。则
$$
 \boxed{\log U-D=o(k)\quad\Longleftrightarrow\quad
  (T_*-T)\log(z/k)=o(k)\quad\text{且}\quad
   \operatorname{dist}(\lambda,\{0,1\})=o(1).} \tag{2}
$$
这同时约束整数个数和连续位置。仅要求差为 $o(k\log(z/k))$ 时，精确条件降为 $\operatorname{dist}(\lambda,[0,1])=o(1)$。若 $k=O(\log(z/k))$，达到 (2) 必须最终取到 $T=T_*$。未断言所有满足 (2) 的对侧起点都精确取到最小值。

**定理 2（全部长度的同一表达式，纸笔）。** 对 $s\ge0,\ t\ge s+1$，记
$$
 \Omega_s=\bigcup_{d\ge1}\left((s/d,(s+1)/d]\cap(1,\infty)\right),\qquad
 \Phi(s,t)=|\Omega_t\setminus\Omega_s| .
$$
这里 $|\cdot|$ 表示长度。令 $f_E(s)=\min_{t\ge s+1}\Phi(s,t)$ 及 $f_F(t)=\min_{0\le s\le t-1}\Phi(s,t)$。两个函数在每个紧区间均可由有限多个分段仿射函数求出。沿用定理 1 的量词，取 $\log^+ r=\max(0,\log r)$，则
$$
 \boxed{D(z,k)= k f_D(z/k)+(b_D-k/2)\log^+(z/k)+o(k),\quad D=E,F.} \tag{3}
$$
无需预设 $z/k$ 的极限。尤其
$$
 \Phi(s,t)\ge1,\qquad
 \Phi(s,t)=1\iff s\le1,\quad s+1\le t\le 2s+1. \tag{4}
$$
故 $f_E(s)=1$ 恰在 $0\le s\le1$，$f_F(t)=1$ 恰在 $1\le t\le3$。这给出了[前篇定理 D](erdos677-hit-density.md)中达到极限值 $1$ 的全部有界比例。若某一列候选在上述范围内且 $\log U/k\to1$，归一化起点对 $(x/k,y/k)$ 必须趋近 (4) 的闭区域，反向也成立。短段由 (1) 排除。固定早起点时，缺额有界的每项对数及 $x/k$ 有界迫使 $y/k$ 有界，见 §2。

**范围。** 定理 1、2 的渐近部分和对极值的拼接尚未在 Lean 中形式化。有限算术的核验见 §9。这里没有排除密度零的异常起点，也没有将“每个固定长度只有有限候选”用于交换量词。

## 2　任意有理方向的精确分解

设 $u\ge v\ge1$ 互素，
$$
 a=\max(\lfloor x/v\rfloor,\lfloor y/u\rfloor),\quad
 T_{u,v}=\big[\min(\lfloor(x+k)/v\rfloor,\lfloor(y+k)/u\rfloor)-a\big]_+,
 \qquad S=M_a(T_{u,v}).
$$
空段最小公倍数为 $1$。这是同时使 $vr\in I_x,\ ur\in I_y$ 的全部 $r$，所以 $S\mid G$，$T_{u,v}\le k/u+1$。有精确等式
$$
 G=\operatorname{lcm}\left(S,\gcd(G,L_B)\right),\qquad B=|ux-vy|+uk .\tag{5}
$$
事实上每个共同素数幂 $q$ 都整除某个 $A\in I_x,C\in I_y$。若 $q>B$，由 $|uA-vC|\le B$ 得 $uA=vC$，于是 $(A,C)=(vr,ur)$，$q\mid\gcd(A,C)=r$。其余素数幂由 $L_B$ 接收。只要该方向命中一次，就可取 $B=2uk$。故
$$
 U S\mid M_y,\qquad M_y\mid U S L_{2uk}
 \quad(T_{u,v}>0).
$$
以上没有统计假设。特别注意不能把任意合数对 $G$ 的整除提升成对一格的整除。

令 $P_w(n)=\prod_{i=1}^n(w+i)$。由 [Cross.scale](../LeanSmallProblems/Erdos677/Gcd.lean) 对 $n>0$ 有
$$
 (n-1)!\,M_w(n)=P_w(n)c,\qquad c\mid L_n,\quad 1\le c\le4^n .
$$
因此若 $z=x$，
$$
 \log U\ge \log V+k\log(y/(x+k))-k\log4 . \tag{6}
$$
以下短段令 $R=X/k\to\infty$，$X\le z<2X$，$z$ 为指定的一端。若固定的 $u,v$ 命中，则 $x,y,a\asymp_u X$，由阶乘估计及 $T_{u,v}\log(k/T_{u,v})=O(k)$，得到
$$
 \log U=(k-T_{u,v})\log R+O_u(k). \tag{7}
$$
下文还用到任意 $u$ 的一个统一上界。令 $m=T_{u,v}>0$。若固定晚端或 $y\le C X$ 则 $a+m\le(y+k)/u=O_C(X/u)$，更一般地因 $S$ 中每个 $r$ 也不超过指定侧项，始终有 $a+m\le 3X$。因此
$$
 \log S\le m\log(C_1 X/m),\qquad
 \text{若 }y=O(X)\text{ 则可换成 }m\log(C_2 X/(um)).
$$
对于 $y$ 可以远大于 $X$ 的情形，后面直接使用第一个界。

## 3　临界带内的三次命中

取 $\delta=1/256,\ c=\delta/2$，设
$$
 Q=\sqrt{ky}\,R^{-\delta},\qquad
 \log U\le (1/2+c)k\log R .\tag{8}
$$
当 $z=x$ 时 (6) 给出 $y\le12X R^{1/2+c}$，故无论指定哪端都有 $X\le y\le X^{8/5}$（充分大时）。$Q\ge kR^{1/2-\delta}>k$。对每个 $p>Q$ 且 $p\mid G$ 的素数，选出唯一的一对倍数 $A=x+i,C=y+j$，记斜率 $C/A=u/v$ 为既约分数。因为 $x+k\le y$，有 $u>v$。

### 3.1　很短的段

断言在 $k\le X^{1/50}$ 的整个范围，除去 $O(X^{0.98})$ 个指定起点，至多有两个这样的方向。这里仅需要 $y\le X^{8/5}$、$R\to\infty$，不依赖乘性函数。

若出现三个不同方向，取对应的三个不同素数 $p_i$，其中 $p_1$ 最小。记
$$
 D_{ij}=A_i C_j-A_j C_i=h_{ij}p_i p_j,\qquad
 0<|D_{ij}|\le(k-1)(x+y+2k)\le 4ky .
$$
故 $0<|h_{ij}|\le4R^{2\delta}$，$p_1\le2\sqrt{ky}\le2X^{0.81}$。循环和 $H=D_{12}+D_{23}+D_{31}$ 中两个起点均消去，只依赖六个偏移。直接相乘得
$$
 (h_{23}p_2+h_{31}p_1)(h_{23}p_3+h_{12}p_1)
   =h_{23}H+h_{31}h_{12}p_1^2 . \tag{9}
$$
两因子均非零。例如第一个为零则 $p_2\mid h_{31}p_1$，不可能，因为 $0<|h_{31}|<p_2$。即使 $H=0$ 也可用此式。固定偏移、$h_{12},h_{23},h_{31},p_1$ 后，右边是绝对值为 $X^{O(1)}$ 的非零整数，每个带符号因子确定 $p_2,p_3$。因子数为 $X^{o(1)}$，只需经典初等界 $\tau(n)\ll_\varepsilon n^\varepsilon$（大素数直接用 $e+1\le 2^e$，有限小素数吸收常数）。

三个模数之积大于 $Q^3\ge y^{3/2} X^{-3\delta}>y$。对每个被编码的对象均如此，所以即使不同候选允许不同的 $y,k$，两端都只能是各自三个同余的唯一最小非负代表。所有允许长度的六个偏移一并取至 $X^{1/50}$，不用再乘长度数。两端并起来至多
$$
 O\big(X^{0.81+6/50+6\delta+o(1)}\big)=O(X^{0.98})
$$
个。实际用到的是三个不同方向，未要求三点不在一条仿射直线上。

### 3.2　其余长度

互异的 $v/u=A/C$ 落在 $[(x-k)_+/y,(x+k)/y]$，$u\le (y+k)/Q$。若分母至多 $N$，乘 $N^2$ 后向下取整不会把两个不同的既约分数合并。故方向数
$$
 \ll 1+ky/Q^2\ll R^{2\delta}.
$$
分母 $u<\sqrt{y/(2k)}$ 的方向至多一个。其余每个方向命中至多 $k\sqrt{2/R}+1$ 个位置。

### 3.3　没有小分子方向时的代价

沿任一序列，若所有命中方向的最小 $u$ 趋于无穷（空集取无穷），则
$$
 \sum_{p>Q,\ p\mid G}\log p=o(k\log R).\tag{10}
$$
对 $k\le X^{1/50}$ 使用 §3.1 的好集和 $k/u+1=o(k)$。对 $X^{1/50}<k\le X^{3/4}$，§3.2 中除一个方向外，总位置数至多 $O(R^{2\delta}(k/\sqrt R+1))=o(k)$，余下一个方向亦为 $o(k)$。每个位置的不同素数乘积不超过指定端对应的项，至多 $3X$，而 $\log X=O(\log R)$。

当 $k>X^{3/4}$ 时，$\log R$ 可能增长很慢。由 (8) 有 $u\le2y/Q\ll R^{3/4+c/2+\delta}\ll R$，故 $k/u\to\infty$。每个方向上的这些素数都整除该方向的 $S$，其对数和由 §2 末尾的第一个界至多为 $O((k/u)\log R)$，这里用 $m\le2k/u$ 和 $m\log(C_1 X/m)$ 在所需范围单调。由 §3.2，所有方向的 $\sum 1/u\le o(1)+O(R^{2\delta-1/2})=o(1)$，得 (10)。

## 4　多数起点的素数总量与分界处的方向

对 (8) 所需的 $Q$，在定理 1 的共同好集上有
$$
 \sum_{p>Q,\ p\mid M_z}\log p\ \ge\ k\log(X/Q)-o(k\log R). \tag{11}
$$
若 $Q\ge X$ 直接成立。

**$k\le X^{3/4}$。** 这时 $\log R\ge\frac14\log X$。对任意固定 $0<a\le1$ 设
$$
 W_a(n)=\frac{1}{\log X}\sum_{X^a<p\le X,\ p\mid n}\log p .
$$
$n\le5X$ 时 $0\le W_a(n)\le2$。按素数整除计数，使用 $\sum_{p\le t}\log p/p=\log t+O(1)$ 和 $\sum_{p\le X}\log p=O(X)$，在 $[X,2X]$ 与 $[2X,4X]$ 上均值均为 $1-a+o(1)$。对固定小 $\eta>0$，$f=\exp(-\eta W_a)$ 为取值于 $[0,1]$ 的乘性函数，且 $(1-f)/\eta=W_a+O(\eta)$ 在所需范围一致成立。

用 [Matomäki–Radziwiłł，Multiplicative functions in short intervals，定理 1](https://arxiv.org/abs/1501.04585v4) 于 $H=\lfloor\sqrt{\min(h(X),X)}\rfloor$。原文允许函数随 $X$ 变化。固定 $\eta$ 后先取任意小的固定容差，再令 $X$ 足够大。定理把短窗均值转回相应长段均值，除去 $o(X)$ 个窗起点。端点开闭差 $O(1/H)$。让精度逐级趋零，得到 $W_a$ 的 $H$ 窗均值在其余窗上为 $1-a+o(1)$。

若坏窗起点集为 $B$，使某个 $[z,z+k)$ 含至少 $\epsilon k$ 个坏窗的 $z$ 至多 $|B|/\epsilon$ 个。每个这样的 $z$ 只选一个见证区间，从左到右贪心取不交组，每次删去的起点数至多为该区间长度。取 $\epsilon\to0$ 足够慢。把各窗平均后相加，与原段和仅差 $O(H)=o(k)$，故结论同时对所有所需 $k$ 成立。此处使用的是[前篇](erdos677-hit-density.md)的覆盖论证。

由 $Q\ge\sqrt{kX}R^{-\delta}\ge X^{1/2-\delta}$，可对 $[0.4,1]$ 用固定有限网格，从上夹住 $\log Q/\log X$。先逐精度取有限并，再慢速加密，仍只有 $o(X)$ 个坏起点。因为 $Q>k$，每个素数最多命中一次，得到 (11)。好集与对侧起点无关。

**$k\ge X^{3/4}$。** 无须删去起点。对 $d\le X/Q\le R^{1/2+\delta}$，取素数
$$
 z/d<p\le(z+k)/d .
$$
都有 $p>Q>k$，不同 $d$ 的素数不重复。这里 $d\le X^{(1/2+\delta)/4}$，故 $k/d\ge X^{0.62}$ 而 $(z/d)^{3/5}\ll X^{0.6}$。用 [Guth–Maynard，New large value estimates for Dirichlet polynomials，推论 1.3](https://arxiv.org/abs/2405.20552)。其区间长度范围为 $a^{17/30+\epsilon}\le b\le a^{0.99}$。把上述区间切成长度 $\lceil (z/d)^{3/5}\rceil$ 的块，对所有整块固定 $0<\epsilon<1/30$，尾块相对损失一致为 $o(1)$。每块乘素数对数后得权重至少为块长的 $1-o(1)$。故总和至少
$$
 (1-o(1))k\sum_{d\le X/Q}1/d\ \ge\ k\log(X/Q)-o(k\log R),
$$
其中 $\log(X/Q)=O(\log R)$。

**强迫二倍命中。** 令 $D_z=V$（指定早端）或 $D_z=U$（指定晚端）。若沿某列满足 (8) 却没有二倍命中，先取子列使最小 $u$ 趋于无穷或保持有界。前者由 (10)、(11) 及未共同出现的素数都整除 $D_z$ 得到
$$
 \log D_z\ge k\log(X/Q)-o(k\log R).
$$
(6) 给出 $\log U\ge\log D_z+k\log(y/X)-O(k)$，指定晚端时因 $y<2X$ 也成立。代入 $Q$ 后
$$
 \log U\ge (1/2+\delta)k\log R+\tfrac{k}{2}\log(y/X)-o(k\log R),
$$
与 (8) 冲突。若最小 $u$ 有界，再抽出固定 $u,v$。由 (7) 与 $T_{u,v}\le k/u+1$，$u\ge3$ 时下界的首项系数至少 $2/3-o(1)$。只剩 $u=2,v=1$。由此得到统一分离不等式
$$
 T=0\quad\Longrightarrow\quad \log U>(1/2+1/512)k\log R .\tag{12}
$$
此式只在本节好集及 $R\to\infty$ 下断言。没有用到 $U=V$ 或者相等反例特有的条件。

**代价降到 $O(k)$。** 固定早端时取 $y=2z+1$，固定晚端时取 $x=\lfloor z/2\rfloor$，短段时都合法。这两种选择都达到上述 $T_*$，其他选择不可能更大。[HitDouble](../LeanSmallProblems/Erdos677/HitDouble.lean) 给出整数公式。于是 (7)、(12) 表明最小值为 $b\log(z/k)+O(k)$。当 $T>0$ 时
$$
 |2T+\operatorname{dist}(y,[2x,2x+k])-k|\le1,
$$
故得到 (2) 下方较粗精度的充要条件。只要距离最小值为 $O(k)$，就有 $T_*-T=O(k/\log R)$，$\lambda$ 的全部聚点都在 $[0,1]$。

## 5　同一起点对所有平移的素数相位

下面仍取 $k\to\infty,\ R\to\infty$。对固定 $0<a<b<\infty$，有弱收敛
$$
 \frac1k \sum_{ak<p\le bk}\log p\ \delta_{(p/k,\{z/(2p)\})}
 \ \longrightarrow\ dw\,d\theta \quad\text{于 }[a,b]\times(\mathbb R/\mathbb Z). \tag{13}
$$
使用与定理 1 相同的好集，必要时再删去 $o(X)$ 个起点。指定任一有限批区间、频率后再做对角选取，足以对全部有理端点区间、全部整数频率同时成立。由素数定理与三角多项式逼近，检验每个这样的子区间上的非零整数频率 $l$ 即可。记 $e(r)=\exp(2\pi\mathrm i r)$。

**较短段的初等二次均值。** 对 $h(X)/2\le K\le 2X^{3/4}$，考虑素数 $p\in (aK,bK]$。固定 $l\ne0$，当 $K$ 足够大时各频率 $l/(2p)$ 模一之间的距离至少为 $c_{a,b,l}|p-q|/K^2$。展平方，用几何级数估计非对角和，并对每个 $p$ 使用 $\sum_{q\ne p}1/|p-q|\ll\log K$，得
$$
 \frac1X\sum_{X\le z<2X}\left|
 \frac1K\sum_{aK<p\le bK}\log p\,e(lz/(2p))\right|^2
 \ll_{a,b,l} \frac{\log K}{K}+\frac{K\log^2 K}{X}.
$$
具体地 $\sum \log p=O(K)$，对角线多一因子 $\log K$，非对角每行的带权和为 $O(K^2\log^2 K)$。取固定比值 $1+\epsilon$ 的几何网格，由切比雪夫不等式，所有节点的异常比例之和趋零，因为前一项从小端求和，后一项从大端求和。网格之间相位本身不变，只有两端素数和归一化变化，由素数定理损失 $O_{a,b}(\epsilon)+o(1)$。按精度作对角选取即可。没有对每个整数 $k$ 的坏集直接求和。

**较长段的确定性证明。** $k\ge X^{3/4}$ 时将 $(ak,bk]$ 切为长度 $\lceil k^{3/5}\rceil$ 的块。块内相位变化 $O_{a,b,l}(Xk^{-7/5})=o(1)$。仍用 §4 的 Guth–Maynard 推论，每个整块素数对数权重为其长度的 $1+o(1)$ 倍，尾块即使按每个整数计一次也只有 $O(k^{3/5}\log k)=o(k)$。所求归一化和与
$$
 \int_a^b e(lz/(2kw))\,dw
$$
相差 $o(1)$。分部积分给出 $O_{a,b,l}(k/z)=o(1)$。这一步不需要任何例外起点。

**为何可以在看到 $z$ 后选平移。** 取任意候选序列使 $\lambda\to\lambda_0\in[0,1]$。以 $w=p/k$，$\theta=\{z/(2p)\}$ 表示，则
$$
 x/p\equiv
 \begin{cases}2\theta&z=x,\\ \theta-\lambda/(2w)&z=y\end{cases}\pmod1,\qquad
 y/p\equiv2x/p+\lambda/w\pmod1.
$$
对 $a_0=\max(x,\lfloor y/2\rfloor)$，有 $a_0/p=x/p+\max(0,\lambda/2)/w+O(1/p)$。在固定的 $w$ 紧区间上，相位指标的边界只含有限条测度为零的曲线，参数收敛时可用这些曲线的任意小邻域夹逼。具体地，把下文所有取整写为有界实数的取整，去掉其极限自变量取整数的点以及 $w$ 的有限个端点，其余紧集上整数判定最终不变。故 (13) 对这些随候选移动的判据仍适用。每个单独的 $x/p,y/p,a_0/p$ 模一均匀，但它们之间保留上述确定关系，不能视为独立。

## 6　二倍方向的线性项

仍沿任意 $\lambda\to\lambda_0\in[0,1]$ 的序列，有 $T/k\to1/2$，$S=M_{a_0}(T)$。本节对数均保留 $T$ 的整数值作主项系数。

### 6.1　单段的重复层

对长度 $n$、起点 $b$ 记 $N_q=\lfloor(b+n)/q\rfloor-\lfloor b/q\rfloor$。由阶乘的逐层赋值得精确式
$$
 \log M_b(n)-\log {b+n\choose n}
 =\sum_{q=p^e\le n}\big(1+\lfloor n/q\rfloor-N_q\big)\log p .
$$
括号为零或一。大于 $n$ 的层最多出现一次，完全抵消。对 $(b,n)=(y,k)$ 或 $(a_0,T)$，$q$ 为高次幂的总权重 $O(\sqrt k\log^2 k)=o(k)$。$p<\epsilon k$ 的贡献为 $O(\epsilon k)$。其余素数由 (13) 计算。若 $n/k\to \alpha>0$，相位均匀时 $N_p$ 的均值为 $\alpha/w$，故上式除以 $k$ 的极限为
$$
 \int_0^\alpha(1-\{\alpha/w\})\,dw
 =\alpha\int_0^1(1-\{1/w\})\,dw=\alpha\gamma .
$$
最后一式可按 $1/(j+1)<w\le1/j$ 求和，得到调和和与对数之差。由 Stirling 公式及 $k=o(X)$，
$$
 \log M_y=k\log(y/k)+(1+\gamma)k+o(k),\qquad
 \log S=T\log(y/k)+(1+\gamma)T+o(k).
$$
第二式用 $a_0/(y/2)\to1$、$2T/k\to1$，只替换对数内的比例。

### 6.2　共同部分超过 $S$ 的层

$S\mid G$，且由 (5) 只须检查 $q\le4k$。同样可舍去高次幂与很小的素数。对 $p\le k$ 两段必都命中，$S$ 缺这一层的极限权重除以 $k$ 为
$$
 \int_{1/2}^1\left(1-\frac{1}{2w}\right)dw=\frac{1-\log2}{2}.
$$
对 $p>k$，早段若命中，记偏移 $r=(A-x)/k\in(0,1]$，令 $w=p/k>1$。对固定 $w$，按 (13) 该偏移在 $(0,1]$ 的无条件密度为 $1/w$，其余概率为不命中。其晚段匹配要求
$$
 \lambda<2r+jw\le \lambda+1,\qquad j\in\mathbb Z .
$$
$j=0$ 正是 $S$ 中已有的层。对 $\lambda_0\in[0,1]$，除零测边界外，其余只有 $j=\pm1$。两者不会重复，分别给出长度 $(1+\lambda_0-w)_+/2$、$(2-\lambda_0-w)_+/2$。这也解释了在 $\lambda\in[0,1]$ 时 [HitDouble.extra](../LeanSmallProblems/Erdos677/HitDouble.lean) 中的两个偏移。即使从外侧逼近端点，上述极限仍由 §5 的夹逼成立。总计
$$
 \begin{aligned}
 k^{-1}\log(G/S)&=H(\lambda_0)+o(1),\\
 H(l)&=\frac{1-\log2}{2}
 +\int_1^2\frac{(1+l-w)_++(2-l-w)_+}{2w}\,dw\\
 &=\frac{(1+l)\log(1+l)+(2-l)\log(2-l)-\log2}{2}.
 \end{aligned}
$$
$H$ 在 $[0,1]$ 上严格凸，端点同为 $(\log2)/2$，内部严格更小。因此
$$
 \log U=(k-T)\log(y/k)+\tfrac12(1+\gamma)k-kH(\lambda_0)+o(k). \tag{14}
$$

### 6.3　极小值与所有近极小值

固定早端时 $\log(y/k)=\log(z/k)+\log2+o(1)$，固定晚端时两者相等。§4 的两个具体选择使 $T=T_*$ 且 $\lambda\to0$，所以 (14) 给出 (1) 的上界。任一极小点已由 §4 限制到 $T/k\to1/2$ 和 $\lambda$ 的聚点在 $[0,1]$。每条收敛子列上 (14) 减去 (1) 的预期值为
$$
 (T_*-T)\log(z/k)+k\left(\tfrac12\log2-H(\lambda_0)\right)+o(k).
$$
两项非负，故得下界。对任何差为 $o(k)$ 的候选，上述两项都必须为 $o(k)$。反过来，(2) 右侧成立时可直接沿每条收敛子列使用 (14)。这证明了 (1)、(2)，也说明平移至二倍带中点一般有严格的线性代价，不能只记录偶数个数。

## 7　比例有限时的连续极值与拼接

先固定 $C$，在 $0\le x/k<y/k\le C$、$x+k\le y$ 上一致有
$$
 \log U=k\,\Phi(x/k,y/k)+o_C(k).\tag{15}
$$
两段都含每个 $q\le k$ 的倍数。所有高次素数幂权重合计 $o_C(k)$。对 $p>k$，$p\mid M_x$ 恰当 $p/k\in\Omega_{x/k}$，晚端同理。相关区间端点有界、数目有界，素数定理的加权形式给出 (15)，对移动的端点同样一致。此处即使两个区间的比例不收敛也成立。

$\Omega_s$ 在 $1$ 以上的各段内部不交，因为步长大于一时至多一个倍数。令 $A(s)=|\Omega_s|$，则
$$
 A(s)=\sum_{d\le s}\frac1d+
 \left[\frac{s+1}{\lfloor s\rfloor+1}-1\right]_+ .
$$
从而 $A(s)\to\infty$，$\Phi(s,t)\ge A(t)-A(s)$。故 $s$ 有界时，早端问题的极小点 $t$ 落在有界范围，可用 $t=s+1$ 的值给出截断。整数问题中相应的截断由 $U\le L_{x+2k}$ 的试探值和 (6) 给出。晚端本来就有界。固定比例上界后，只涉及有限多条仿射端点，按其全序划分后 $\Phi$ 分片仿射且连续。沿各片取区间端点即可求两个极小值，截断可用调和和的下界有效选择。因而将连续候选向合法一侧舍入到间隔 $1/k$，只引起 $o(1)$ 的归一化误差。于是有界比例时 (3) 成立。

**等号区。** 一次倍数 $(t,t+1]$ 总是独有，贡献 $1$。若 $s\le1,\ t\le2s+1$，任意 $w>1$ 满足 $t<dw\le t+1,\ d\ge2$，则 $s<w\le(t+1)/2\le s+1$，早段覆盖。若越界，以下至少一个开区间非空，其中每一点都额外贡献，见 [HitPlateau](../LeanSmallProblems/Erdos677/HitPlateau.lean)：

* $t>2s+1$ 时，取 $\max(s+1,t/2)<w<(t+1)/2$。
* 否则 $s>1$。若 $t<2s$，取 $t/2<w<\min(s,(t+1)/2)$。
* 剩下 $s>1,\ 2s\le t\le2s+1$，取 $\max(t/3,(s+1)/2)<w<\min(s,(t+1)/3)$。非空用到 $2s+1<3s$。

后两种均有 $w<s$ 而 $2w>s+1$。这证明 (4)，结合紧性得到 §1 的取等和稳定性结论。

**无穷端的拼接。** 有
$$
 f_E(s)=\tfrac12\log s+(1+\gamma)/2+o(1),\qquad
 f_F(s)=\tfrac12\log s+(1+\gamma-\log2)/2+o(1)\qquad(s\to\infty).
$$
这一步无需假定 (15) 在无界比例上一致。对任意 $s_j\to\infty$，逐个固定 $s_j$，以 $z_j=\lfloor s_j k_j\rfloor$。先按有界比例结论取 $k_j$ 充分大，使两个归一化极值距相应 $f_D(s_j)$ 都小于 $1/j$，并使 $k_j\ge z_j^{3/4}$、$\log(s_j)/k_j\le1/j$。令 $X_j=z_j$，现在对这**同一列**应用 (1) 的无例外版本，得到上述两式。最后任取违反 (3) 一致性的序列，抽出 $z/k$ 有界或趋于无穷的子列，分别与 (15) 的极值结论或 (1) 矛盾。这里使用的是子列法和长段确定性，未将两个迭代极限直接交换。

## 8　回到全称问题

* **已经闭合的子问题。** (5) 是任意高度、任意合法长度的恒等式。(12) 在所述范围把所有对侧起点分成有二倍命中与有固定主项差距两类；(14) 在前一类求出第二项，连续极值处理其余长度。它们回答了“典型起点上要损失多少、在哪里达到”的问题。§3.1 给出的幂节省只针对三方向事件，不能套到整个例外集。
* **仍缺哪一步。** 设有 $U=1$、$k\to\infty$、$X/k\to\infty$ 的候选。由 (6) 有 $y=O(X)$。由 (7) 得所有命中方向的最小分子趋于无穷。若 $k>X^{1/50}$，则不论起点如何，§3.2、§3.3 已使共同大素数权重为 $o(k\log R)$。此时若指定晚端，该段的全部大素数权重也只有 $o(k\log R)$；指定早端时用 $V\le4^k$，仍然成立。更短的段则需同时处理 (9) 允许的罕见三方向。仅知几乎所有起点满足 (11)，无法否定异常稀少但非空的集合。固定有界 $k$ 也没有由此排尽。
* **对方法的检验。** [已有光滑构造](erdos677-position.md)说明，拿去真实的共同整除关系，不能指望纯粹由连续性在每一段取得 (11)。[全表重数分析](erdos677-grid-balance.md)进一步说明，保留格子同时命中但只用普通多项式的满额重数，能读出的联合信息也有限。要排除余下的起点，应直接研究多个素数幂分居不同格时，整行的精确乘积能否同时来自相差一的真实整数，并把这种信息接到非零性或实际取值的上界。未找到无条件的递降机制。
* **来源。** 参考[前篇文献及验证记录](erdos677-hit-density.md)及[Kapre 的对齐方法](erdos677-alignment.md)。短区间结果在 §4、§5 给出原文和所需范围。另经 alphaXiv 检索到的分离与固定六项工作，检索摘要未给出这里的统一极值或全部起点排除，本文也不调用其中的计算。一次 Exa 检索因额度不足未返回结果。查重有限，未以此作原创性判断。

## 9　核验记录

* [ExactRay](../LeanSmallProblems/Erdos677/ExactRay.lean) 的 segment、bound、decompose、hit、price 验证有理方向的区间、个数及共同部分精确分解。
* [HitTriple](../LeanSmallProblems/Erdos677/HitTriple.lean) 的 translate、code、encode、decode、recover 验证带符号因子的生成、非零性与还原，包含循环和为零的情形。[HitDirections](../LeanSmallProblems/Erdos677/HitDirections.lean) 的 locate、count、small 验证方向定位、总数及至多一个小分母。
* [HitDouble](../LeanSmallProblems/Erdos677/HitDouble.lean) 验证两种奇偶修正、距离及 $2x\le y\le 2x+k$ 时超出二倍部分的共同素数幂判据。[HitPlateau](../LeanSmallProblems/Erdos677/HitPlateau.lean) 的 witness、iff_extra 验证 (4) 所需实区间的严格分离及覆盖逻辑。
* 本页五个模块与 [GridBalance](../LeanSmallProblems/Erdos677/GridBalance.lean) 一起由 [All](../LeanSmallProblems/Erdos677/All.lean) 导入。独立运行 `lake build LeanSmallProblems.Erdos677.All` 通过。Lean MCP 的 `lean_diagnostic_messages` 分两批共九次，包含复查及总入口，均完整、未超时且诊断项为空。客户端在各批结束清理时另报 `Event loop is closed`。逐条检查新增 44 条引理和定理，41 条只用 Lean 的三个标准公理，3 条只用 `propext`，均无 `sorryAx`。原题文件第 64 行的开放声明仍有占位。
* 方向计数到幂节省的组合、因子数估计、(10) 以后所有渐近分析、素数相位、连续极值以及定理 1、2 的完整证明均属纸笔。未进行候选枚举或复跑交流中的小范围计算。
