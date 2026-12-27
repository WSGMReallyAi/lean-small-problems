# 单点上大于段长的素数如何分配

本页为纸笔推导。令 $k\to\infty$，$m\ge n+k$，$n\ge0$ 为整数，
$$
 I_x=(x,x+k],\quad M_x=\operatorname{lcm}_{i=1}^k(x+i),\qquad
 C_x=\binom{x+k}k,\quad L=\log k,\quad L_j=\operatorname{lcm}(1,\ldots,j).
$$
对 $k<p\le kR$ 的素数，记 $h_x(p)=\mathbf1_{p\mid M_x}$，它也等于 $\mathbf1_{p\mid C_x}$。定义
$$
 W_x=\sum h_x(p)\log p,\qquad W_{mn}=\sum h_m(p)h_n(p)\log p .
$$
这三个和只观察同一个实际点。无需逐次极小值、第二个碰撞或预设周期系数。

## 1. 大素数的共同部分恰由最大交长给出

固定 $0<\epsilon\le1$，先要求 $n\ge k^{1+\epsilon}$。取下列任意一种范围。

* 固定 $P\ge2$，$m\le k^P$。存在只依赖 $\epsilon,P$ 的 $\delta>0$，可取 $R=k^\delta$。
* 固定 $r>0$，$R=L^r$。存在 $c_r>0$，可取
  $m\le\exp(c_r L^{3/2}/\sqrt{\log L})$。

对每对互素正整数 $1\le a\le b$，定义
$$
 \ell_{a,b}=\frac1k\operatorname{len}
 \left((m/b,(m+k)/b]\cap(n/a,(n+k)/a]\right),\qquad
 \kappa=\sup_{a,b}\ell_{a,b}.
$$
这里将整数段当成实区间求长度。$\ell_{1,1}=0$，其余交长至多 $1/b\le1/2$。正的上确界一定取到。

**定理**　在上述范围内，一致地有
$$
 \boxed{\frac{W_m}{k\log R}=1+o(1),\qquad
 \frac{W_n}{k\log R}=1+o(1),\qquad
 \frac{W_{mn}}{k\log R}=\kappa+o(1).}                         \tag{1}
$$
因此两侧独有素数的权重各为 $(1-\kappa+o(1))k\log R$。常数 $1/2$ 可取到，例如 $m=2n$ 时 $\ell_{1,2}=1/2$。若 $m/n\to1$，则 $\kappa\to0$，因为任意固定 $a<b$ 最终都没有交长，剩下的大分母方向可用 $1/b$ 控制。

[周期损耗 §3](erdos677-real-loss.md)给出了 $p<k$ 的固定比例窗口极限。[交长筛](erdos677-low-gap.md)用全部方向的交长和给出高度下界。[六频比较](erdos677-sums.md)用 $p$ 略大于 $2k$ 的窄窗排除单向整除。这里对 $p/k$ 趋于无穷的稀疏命中保留相对精度，可以辨认唯一有主项的方向，并把单侧缺失量的对数从常数乘 $k$ 提至 $k\log R$ 的量级。没有增大已排除实际碰撞的高度量级。

## 2. 所需的统一频率估计

记 $e(x)=\exp(2\pi \mathrm i x)$，$H=\lceil R^3\rceil$。两种范围内均可选择 $Q_0$ 满足
$$
 H Q_0=o(k^{1+\epsilon}),\qquad
 \log(Q_0/k)=O(\log R),\qquad Q_0/k\to\infty .
$$
只要 $Q_0\le |Q|\le 2Hm$，对每个 $k\le Z\le kR$、每个部分区间 $J\subset[Z,2Z]$，有
$$
 \left|\sum_{p\in J}(\log p)e(Q/p)\right|\ll Z R^{-10}.          \tag{2}
$$

**对数幂窗口。** 取 $Q_0=kL^{30r+60}$。在[六频比较 §3](erdos677-sums.md)所引 [Suzuki 引理 7](https://arxiv.org/pdf/1811.02556v2#page=14)中取参数 $A>20r+40$。缩小 $c_r$ 使 $\log Z\ge B_A(\log |Q|)^{2/3}(\log\log |Q|)^{1/3}$。该引理和分部求和使 (2) 左侧除以 $Z$ 后至多为常数乘
$$
 L\big((\log |Q|)^{5-A}+\sqrt{Z/|Q|}(\log |Q|)^5\big).
$$
第一项用 $\log|Q|\ge L$，第二项用 $\log |Q|\ll L^{3/2}$ 和 $Z/|Q|\le L^{-29r-60}$，即得 (2)。

**幂次窗口。** 取 $Q_0=k^{1+\epsilon/4}$。先令 $0<\delta<\epsilon/32$，则 $Z^\eta\le |Q|/Z\le Z^{P+2}$，其中 $\eta=\epsilon/8$。这里把[周期损耗 §2](erdos677-real-loss.md)的下端门槛放宽。说明细节以免在小频率处丢掉一致性。

若 $Z^{1/6}\le N\le 2Z$，$Z^{\eta/3}\le |T|/N\le Z^{P+3}$，在 $[N,2N]$ 任意子区间上的整数和 $\sum e(T/j)$ 为 $O_{\epsilon,P}(N^{1-\sigma})$，某个 $\sigma>0$ 只依赖 $\epsilon,P$。使用所引 §2.1 的正步长差分，步长至多 $N^{1/4}$，初值 $G_0=|T|/N$，下一层 $G_{i+1}=G_i h_{i+1}/N$。只在 $G_i>N^{3/2}$ 时继续，故差分后参数大于 $N^{1/2}$ 且至多为上一步的 $N^{-3/4}$ 倍。总步数有界。末层 $N^{\eta/4}\le G_i\le N^{3/2}$，二阶导数绝对值 $\asymp_i G_i/N^2$，通常二阶估计给 $O_i(\sqrt{G_i}+N/\sqrt{G_i})$，逐步折半节省指数即可。

以 $U=V=Z^{1/5}$ 使用所引 §2.2 的卷积恒等式。前两项外变量 $l\le Z^{2/5}$，内和参数 $|Q|/Z$，可用刚证的估计并分部求和。第三项没有贡献。末项的倍长块写成 $j\asymp M,l\asymp N$，$MN\asymp Z$，两者都 $\gg Z^{1/5}$，系数分别至多 $1,\log(2Z)$。对 $j$ 用 Cauchy 不等式，展开 $l,l'$。丢掉 $|l-l'|\le N Z^{-\eta/2}$ 的近对角项，在平方估计中相对平凡界只花费 $O(Z^{-\eta/2}+N^{-1})$。其余项内和参数为
$$
 \frac{|Q|\,|l-l'|}{Mll'}\asymp
 \frac{|Q|}{Z}\frac{|l-l'|}{N}\gg Z^{\eta/2}.
$$
它也至多 $Z^{P+3}$，故同一整数和估计适用。合并各块和对数损失，去掉总权 $O(\sqrt Z\log Z)$ 的高次素数幂，得到 $O_{\epsilon,P}(Z^{1-\sigma'})$，其中 $\sigma'>0$ 与 $\delta$ 无关。再取 $\delta<\sigma'/11$ 即得 (2)。

## 3. 频率只有一个可能的例外方向

对每个 $p$ 令 $\alpha_p=k/p$，$I_\alpha=[-\alpha,0)$ 视为圆周上的半开区间。命中条件恰为 $\{x/p\}\in I_{\alpha_p}$。在整数频率 $|u|,|v|\le H$ 内，所有满足
$$
 (u,v)\ne(0,0),\qquad |um+vn|<Q_0                               \tag{3}
$$
的向量必共线。否则用两个向量消元会给 $m\le2H Q_0$，与假设矛盾。两坐标均非零且异号，故若有这样的向量，取其本原方向 $(a,-b)$，$1\le a\le b$，后一个不等式用到 $m>n\gg Q_0$。记 $w=am-bn$。若无例外方向，则下文使用二维均匀概率 $\nu_p$。若有，则 $\nu_p$ 取为圆环面上
$$
                       a x-b y=w/p\pmod1
$$
的均匀概率。明确地，先在圆周上均匀选 $x$，再在 $b$ 个 $y$ 中等概率选一个。因 $(a,b)=1$，两个边缘都是均匀分布，且对特征函数 $e(ux+vy)$，积分除 $(u,v)$ 为 $(a,-b)$ 的整数倍外都为零，在这些倍数上恰等于实际值 $e((um+vn)/p)$。这里把同一直线上的高频也原样保留。

证明对每个 $Z$ 的倍长块（末块截断），在该块中以 $\nu_p$ 替代实际两相位，计算两个边缘命中或共同命中时，带 $\log p$ 权重的总误差为
$$
              O\left(Z\,\frac{\log H}{H}+ZH^2 R^{-10}\right).   \tag{4}
$$
取积分为一的 Fejér 核
$$
 K_H(t)=H^{-1}\left|\sum_{s=0}^{H-1}e(st)\right|^2,\qquad
 f_\alpha=K_H*\mathbf1_{I_\alpha}.
$$
先对平滑后的 $f_{\alpha_p}$ 或两份的乘积比较。每个 Fourier 系数的绝对值至多一，作为 $\alpha\in[0,1]$ 的函数总变差至多一，因为其表达式为
$(1-|u|/H)\int_{-\alpha}^0 e(-ut)\,dt$，其中 $|u|<H$。乘积系数总变差至多二。例外直线上的频率逐点抵消，其余非零频率用 (2) 分部求和，总误差 $O(ZH^2 R^{-10})$。

为去掉平滑，写 $\|s\|$ 为到最近整数的距离，令 $b_H(s)=\min(1,1/(H\|s\|))$，在整数处取 $1$。由 $K_H(t)\ll \min(H,1/(H\|t\|^2))$ 的尾积分，
$$
 |f_\alpha(s)-\mathbf1_{I_\alpha}(s)|
             \ll b_H(s)+b_H(s+\alpha).
$$
$b_H$ 的均值 $O(\log H/H)$，总变差至多二。对 $\nu_p$ 用边缘均匀性即可。实际点上涉及 $x=m,n,m+k,n+k$ 四种 $x/p$。每个 $1\le j\le H$ 都有 $Q_0\le jx\le2Hm$，由 (2)、带权 Erdős–Turán 不等式，各自对任意区间的计数偏差为 $O(Z/H+ZR^{-10}\log H)$。对 $b_H$ 分部求和即可。各因子在 $[0,1]$ 内，因此乘积误差也满足 (4)。

所有块的 $Z$ 之和为 $O(kR)$，故 (4) 合计 $o(k)$。边缘命中概率是 $k/p$，由素数定理和分部求和有
$$
                  \sum_{k<p\le kR}\frac{\log p}{p}
                     =\log R+o(\log R).
$$
这证明 (1) 的前两式。

## 4. 共同命中与单个二项式

若无例外方向，联合概率为 $\alpha_p^2$，总权 $O(k)$。有例外时，固定 $x$，$b$ 个候选 $y$ 等距，因此联合概率不超过 $\alpha_p(\alpha_p+1/b)$。任取固定大整数 $D$，若 $b>D$，总权至多 $O(k)+(1+o(1))k\log R/D$。同时，任何分母 $b'\le D$ 的正交长都使 $|a'm-b'n|\le Dk<Q_0$，必给出 (3) 中的向量。因此在这两种情形 $\kappa\le1/D$。

剩下 $b\le D$。联合命中时写 $x=-s/p,\ y=-t/p$，其中 $0<s,t\le k$。则
$$
                    bt-as=w \pmod p.
$$
这里 $s,t$ 是实变量，模 $p$ 表示两侧相差 $p$ 的整数倍。若只有等号可行，则联合概率恰为
$$
 \frac1{bp}\operatorname{len}\{s\in(0,k]:0< (as+w)/b\le k\}
                   =\frac{k}{p}\ell_{a,b}.                         \tag{5}
$$
第二式用 $s=bu-m,\ t=au-n$ 换元。若有非零倍数可行，必存在非零整数 $j$ 使 $|jp-w|\le Dk$。换言之，$p$ 整除 $[w-Dk,w+Dk]$ 中某个非零整数。

**所有这些额外素数只需一个二项式控制。** 令 $q=\lceil Dk\rceil$。若 $|w|\le 2q$，涉及的素数至多为 $3q$，总对数权 $O_D(k)$。若 $|w|>2q$，先丢掉 $p\le2q+1$，其余素数都整除
$$
                         \binom{|w|+q}{2q+1},
$$
因为分母中不含该素数。故全部例外素数的对数权至多
$$
 O_D\big(k(1+\log(1+Q_0/k))\big)=O_D(k\log R).
$$
对这些素数仍有联合概率至多 $k/p$。在 $p\le k\log R$ 用全部素数求和，贡献 $O(k(1+\log\log R))$，在余下部分用 $k/p\le1/\log R$，贡献 $O_D(k)$。因此将 (5) 用于全部素数只产生 $o_D(k\log R)$ 的误差。这一步允许 $w$ 随高度改变，特别包含 $(a,b)=(1,1)$ 且 $m-n$ 很小时的窗口交叠。

因为分母 $\le D$ 的其余方向都没有交长，$|\kappa-\ell_{a,b}|\le1/D$。先令 $k\to\infty$ 再令 $D\to\infty$，得到 (1) 的最后一式。

## 5. 对任意平滑系数和任意删项的后果

记
$$
 D_m=\prod_{\substack{k<p\le kR\\h_m(p)=1,\ h_n(p)=0}}p ,
 \qquad D_n=\prod_{\substack{k<p\le kR\\h_n(p)=1,\ h_m(p)=0}}p .
$$
由 (1)，两者各自的对数都为 $(1-\kappa+o(1))k\log R$。对任意正整数 $A,B$，若 $A C_m=B C_n$，则
$$
                              D_m\mid B,\qquad D_n\mid A.
$$
取任意正整数 $E$，同样由 $M_m\mid E M_n$ 必有 $D_m\mid E$。[真实周期系数](erdos677-exclusive.md)满足 $AB\mid L_{k-1}$，素因子全部小于段长，故无法吸收任何一个所需因子。更精确地，对任意只含素因子 $p\le k$ 的正整数系数 $A,B$，二项式差 $A C_m-B C_n$ 与 $D_m D_n$ 互素。原题的相等至少缺少
$$
 \left(\tfrac12-o(1)\right)\frac{k\log R}{\log(kR)}
$$
个不同大素数的补偿，每一侧都如此。若只要求 $M_m\mid E M_n$，上述数目为右段所需下界。对真实周期系数且 $X/Y\to1$ 的候选，$X=2m+k+1,\ Y=2n+k+1$，有 $m/n\to1$，此处及式 (7) 的 $1/2$ 可改成 $1$。

还可任意删除右段成员，或允许补偿数 $E$。若除去 $s$ 项后余下各项都整除 $E M_n$，则
$$
 \log E+s\log(m+k)\ \ge\ \log D_m
                    =(1-\kappa+o(1))k\log R .                    \tag{6}
$$
这是因为每个独有素数要么被 $E$ 吸收，要么整除某个删除项。多项式高度下 $R=k^\delta$，因而 $\log E=o(k\log k)$ 时必删去正比例的成员。这里删项指对实际整数逐项检查整除。

**免除较小起点的下界。** 若只关心右侧的缺失量
$V=M_m/\gcd(M_m,M_n)$，则在 §1 的两个高度上界下，只要 $m\ge k^{1+\epsilon}$，允许所有 $0\le n\le m-k$，都有
$$
                        \log V\ge(1/2-o(1))k\log R,               \tag{7}
$$
其中按 $\epsilon/2$ 取 §1 的常数。确实，$n\ge k^{1+\epsilon/2}$ 用 $D_m\mid V$。否则由 $P_x=\prod_{i=1}^k(x+i)$ 和 [两侧损耗界](erdos677-alignment.md) $k!/L_k\mid P_x/M_x\mid(k-1)!$ 得
$$
 V\ge M_m/M_n\ge\frac{k}{L_k}\left(\frac{m+1}{n+k}\right)^k .
$$
右端对数至少 $(\epsilon/2)k\log k-O(k)$，足够。此时 (6) 的左侧也至少为 $\log V$，因为 $V$ 整除 $E$ 乘所有删除项之积。此分支只断言总量，未把总量都定位在指定的素数窗口内。

因而对每个固定 $P\ge2$、$0<\epsilon\le1$，在 $k^{1+\epsilon}\le m\le k^P$ 的全部起点上有 $V\ge k^{c_{\epsilon,P}k}$，其中 $c_{\epsilon,P}>0$。对每个固定 $A_0>0$，在 $k^{1+\epsilon}\le m\le\exp(c L^{3/2}/\sqrt{\log L})$ 的全部起点上有 $V\ge(\log k)^{A_0 k}$，此处 $c>0$ 可以随 $A_0$ 缩小，取 $r>2A_0$ 即可。对照[原指数缺额](erdos677-exclusive.md)的 $V>2^k$，这里在上述范围保留了增长的底数。高度超过可用指数和范围时，(2) 仍缺少一致估计，尚未排除原题的全部单点。

## 6. 只限制较小参数，并把缺失定位到段内

首先，式 (7) 仍可将高度上界从 $m$ 移到 $\min(n,d)$，其中 $d=m-n$，相应调整 $\delta,c_r$。保留下界 $m\ge k^{1+\epsilon}$。设 $\min(n,d)\le U$，其中 $U=k^P$ 或 $U=\exp(c L^{3/2}/\sqrt{\log L})$，都可取 $U\ge k^2$。若 $m\le U^3$，在多项式情形用 $3P$，在第二种情形取 $3c\le c_r$，直接用 §5。若 $m>U^3$，则
$$
 \gcd(M_m,M_n)\le(U+k)^{2k}.
$$
当 $n\le U$ 时用 $M_n$ 作上界。当 $d\le U$ 时，每个共同素数幂整除两个承载项之差，故共同因子整除 $[d-k+1,d+k-1]$ 内全部正整数的最小公倍数。由此
$$
 \log V\ge k\log(m/k)-2k\log(U+k)
              \ge k\log(U/k)-O(k).
$$
足以推出 (7)。这一推论使用了[六频比较 §2](erdos677-sums.md)的大小归约。

其次，回到 §1 的高度范围和 $n\ge k^{1+\epsilon}$。每个命中素数 $p>k$ 在一段内的承载位置唯一。任取实半开子区间 $I,J\subset(0,1]$，形式均为左开右闭。在 $W_m,W_n$ 中分别只保留承载位置 $i/k\in I,j/k\in J$ 的素数，记为 $W_m(I),W_n(J)$，同时保留两条件的共同权记为 $W_{mn}(I,J)$。则一致地有
$$
 \begin{aligned}
 W_m(I)/(k\log R)&=|I|+o(1),\qquad W_n(J)/(k\log R)=|J|+o(1),\\
 W_{mn}(I,J)/(k\log R)&=\sup_{(a,b)=1,\ 1\le a\le b}
 \frac1k\operatorname{len}\left(\frac{m+kI}{b}\cap\frac{n+kJ}{a}\right)+o(1).
 \end{aligned}                                                    \tag{8}
$$
这里 $|I|$ 表示长度。把端点改成向下取整到 $k^{-1}\mathbb Z$ 不改变实际整数位置，且右侧误差至多 $2/k$。于是 §3 中 $I_{\alpha_p}$ 换为 $-\alpha_p I$ 或 $-\alpha_p J$，Fourier 系数总变差至多二，去平滑时端点对应 $m+i_0$ 或 $n+j_0$，$0\le i_0,j_0\le k$，均在 (2) 的可用范围内。§4 的二项式不变，(5) 的换元直接给出 (8)。

特别地，在右段任一相对长度为 $\theta>0$ 的子区间，未被左段吸收的大素数总权至少为 $(\theta/2-o(1))k\log R$，因为 $a=b=1$ 没有交长，其余方向至多截获 $\theta/b$。对固定的 $\theta>0$，在多项式高度上，即使允许总补偿数 $\log E=o(k\log k)$，每个这样的子区间都必须有正比例的实际成员不能整除 $E M_n$。左段的对应局部断言不能直接以 $1/2$ 为常数，因为左段交长的约束是 $|J|/a$，可能有 $a=1$。
