# Erdős 677 的跨素数尺度约束与任意大的最小不相容族

本页第 1–4 节为纸笔证明，第 5 节的尺度唯一性和任意族合并已经 Lean 核验。接[方向进位与联合平方](erdos677-mod-join.md)、[尺度上限](erdos677-joint-pin.md)和[素数指数](erdos677-prime-profile.md)。问题是固定长度、系数和中心方向后，分别通过各素数检验的尺度能否合成一个尺度。第 1 节给出不列出候选尺度的排除条件。第 2–4 节证明，即使每个真子族都有真实区间见证，全部素数也可能没有公共尺度。只要求这些条件时，最小不相容族可任意大，所有指定模数的乘积还可以远小于尺度上限。第 5 节证明加入双侧平方界后，这种不相容性消失。

## 1. 先用互补因子限制尺度，再合并分母

记 $P_z=\prod_{a=1}^k(z+a)$，$M_z=\operatorname{lcm}_{1\le a\le k}(z+a)$。设 $k\ge3$，$m\ge n+k$，$n\ge0$，取最简比

$$
 A:B=(P_n/M_n):(P_m/M_m),\qquad
 pg=2m+k+1,\quad qg=2n+k+1,\quad \gcd(p,q)=1.
$$

碰撞 $M_m=M_n$ 要求 $AP_m=BP_n$。固定 $k,A,B,p,q$，取任一已知的正整数 $G$ 使碰撞必有 $g\mid G$，例如[方向上限](erdos677-joint-pin.md)中的 $G$。写 $gt=G$，$K=k-1$，$\mathcal T=\{-K,-K+2,\ldots,K\}$。

任取有限多个指标 $i$。每个指标可独立选 $\sigma_i=\pm1$ 及奇素数幂 $Q_i=r_i^{e_i}\ge k$，要求

$$
 Q_i\mid p-\sigma_i q,\qquad r_i\nmid A-\sigma_i^k B .
$$

由 [RayCarry.direction_carry](../LeanSmallProblems/Erdos677/RayCarry.lean)，碰撞必有 $Q_i\mid M_n$，即存在 $\tau_i\in\mathcal T$ 满足 $qg\equiv\tau_i\bmod Q_i$。也可直接证明。若所有 $n+a$ 的 $r_i$ 指数都小于 $e_i$，相应的 $m+a$ 或 $m+k+1-a$ 与 $\sigma_i(n+a)$ 模 $Q_i$ 同余，逐项相除得到 $P_m/P_n\equiv\sigma_i^k\bmod r_i$，与系数假设矛盾。

选任意互素整数 $u_i,v_i$ 满足 $v_i>0,\ u_i\ne0,\ v_i q\equiv u_i\bmod Q_i$。记 $\|a\|_Q$ 为 $a$ 到最近的 $Q$ 的倍数的距离。共同命中给出

$$
 u_i g\equiv v_i\tau_i,\qquad
 u_i G\equiv v_i\tau_i t\pmod{Q_i}.
$$

由第二式先对所有指标取共同界

$$
 T_0=\max\left(1,\max_i\left\lceil
 \frac{\|u_iG\|_{Q_i}}{v_i K}\right\rceil\right),\qquad
 H=\lfloor G/T_0\rfloor,\qquad t\ge T_0,\quad g\le H.
$$

可以用任意其他已知界进一步缩小 $H$。取

$$
 I=\{i: |u_i|H+v_i K<Q_i\},\qquad V=\operatorname{lcm}_{i\in I}v_i .
$$

对 $i\in I$，第一式两边之差严格小于模数，故 $u_i g=v_i\tau_i$。由互素性得 $v_i\mid g$。于是

$$
 \boxed{\quad V\mid G,\qquad t\mid G/V,\qquad
 V\le g\le \min\left(H,\min_{i\in I}\left\lfloor\frac{v_i K}{|u_i|}\right\rfloor\right).\quad} \tag{1}
$$

空族的最小公倍数取 $1$，空的内层最小值忽略。任一条件失败便排除整个方向。更新 $H$ 后可重复此步，直到指标集不再扩大。这里提供 $t$ 下界的素数、使 $V$ 增大的素数和使 $g$ 上界最小的素数都可以不同。

还可以在开始时任选已知的 $g$ 的公因子 $b$ 和 $t$ 的公因子 $c$，把 $(g,t,G,q)$ 换为 $(g/b,t/c,G/(bc),bq)$ 再用同一证明。新分母若非单位，仍只需检查明写的互素和同余条件。

## 2. 任意多个素数缺一不可

**定理。** 任给 $h\ge2$ 和正整数 $d_1,\ldots,d_h$。有任意大的偶数 $k$，同一最简方向 $p/q$，同一系数 $A:B=1:2$，以及不同的素数 $r_1,\ldots,r_h>k$，使 $Q_i=r_i^{d_i}\parallel p-q$。取

$$
 G=\operatorname{lcm}(1,3,\ldots,k-1).
$$

这里 $G$ 确为碰撞尺度上限。由[中心指数式](erdos677-prime-profile.md)的 $w^2\mid J$，偶长且 $B-A=1$ 时 $J=1$，故 $g\mid G$。以下两条同时成立。

* 全部 $h$ 个命中条件 $Q_i\mid M_n$ 没有共同的正整数尺度 $g\mid G$。甚至弱化到 $r_i\mid M_n$ 也没有。
* 对每个真子族，存在一个可以依赖于该子族的尺度 $g\mid G$，使其中所有条件同时成立。所得 $m,n$ 是非负整数，$m\ge n+k$，真实系数恰为 $1:2$。它还通过[联合平方](erdos677-mod-join.md)中所有可用 $D$ 的同余。对该子族中的每个 $i$，同时有
  $$
   \nu_{r_i}(M_m)=\nu_{r_i}(M_n)=d_i,\qquad
   \frac{P_m}{2P_n}\in 1+r_i^{d_i}\mathbb Z_{(r_i)}. \tag{2}
  $$

可选两种大小范围。第一种由式 (1) 直接排除。第二种有 $\prod_i Q_i=G^{o(1)}$，此时即使把 $g$ 限在 $1\le g\le G$，只要去掉 $g\mid G$，全部命中同余就有至少 $\lfloor G/(2\prod_i Q_i)\rfloor$ 个奇数解。该数量断言只涉及命中同余。

### 选取分母

取充分大的 $P=2^a$，置 $k=3P/2$。由素数定理，可选 $h$ 个不同的素数 $v_i$ 满足

$$
 (7P/20)^{1/(h-1)}<v_i<(2P/5)^{1/(h-1)} .
$$

以下设 $v_i>5$。令 $V=\prod_i v_i$，$g_j=V/v_j$，$U_i=v_i^{h-1}$。于是

$$
 7P/4<5g_j<2P,\qquad 3U_i<k,\qquad v_iU_i>k .
$$

特别地 $U_i$ 是不超过 $k$ 的最大 $v_i$ 幂，$V\mid G$。对于 $i\ne j$，$\tau_{ij}=5g_j/v_i$ 是落在 $[1,k-1]$ 内的奇数。

### 选取模数

以下将使 $v_iq\equiv5\bmod r_i$。若每个 $r_i>5G+v_i K$，则式 (1) 适用于全部指标。它要求 $V\mid g$ 且 $5g\le v_i K$，但 $5V/v_i=5g_i>k$，矛盾。

也可把模数的乘积降到 $G^{o(1)}$。写 $D_0$ 为 $G$ 的正约数个数。素数定理给出 $\log G\sim k$ 和 $\log D_0=o(k)$。后一个估计也可将素数分成两段，小于等于 $\sqrt{k}$ 的贡献至多 $\sqrt{k}\log(1+\log_2 k)$，其余至多 $\pi(k)\log 2$。取

$$
 Z=k^3D_0^{1/h},\qquad \mathcal R=\{r\text{ 素数}:Z<r<2Z\}.
$$

由 $\log Z=o(k)$，有 $|\mathcal R|/(k^2D_0^{1/h})\to\infty$。若 $5g\le k^2$，模 $r_i\in\mathcal R$ 的命中仍迫使 $5g=v_i\tau_i$，故不可能全部命中。若 $g\mid G$ 且 $5g>k^2$，对任一 $i$，所有 $5g-v_i\tau$ 都非零，大小不超过 $5G+k^2$。能使其中一项被整除的素数至多 $k\log_2(5G+k^2)=O(k^2)$ 个。因此全部此类 $g$ 合起来至多遮住

$$
 D_0\,O(k^2)^h=o(|\mathcal R|^h)
$$

个有序素数元组。这里 $h$ 固定，重复坐标的元组也只有 $O_h(|\mathcal R|^{h-1})$ 个。故不同素数组成的元组中，比例趋于 $1$ 的选择都排除全部 $g\mid G$。取其中任一组即可。由于各 $d_i$ 固定，$\prod_i Q_i\le (2Z)^{\sum_i d_i}=G^{o(1)}$。一旦 $q$ 在这些素数处可逆，固定每个目标偏移为 $1$，再指定 $g$ 为奇数，便由中国剩余定理得到上述奇数解个数的下界。

## 3. 同一个方向实现所有真子族

两种模数选择均用以下构造。令

$$
 R_0=P(G/V)\prod_i Q_i,\qquad R=C R_0,\qquad p=q+R .
$$

取正奇数 $C$ 与 $G\prod_i r_i$ 互素，并使

$$
 Rg_i/2\equiv U_i/v_i\pmod {U_i}\qquad(1\le i\le h).
$$

这是可行的。$R_0 g_i/2$ 在 $v_i$ 的指数恰为 $h-2$，约去 $U_i/v_i$ 后只需对每个 $v_i$ 指定一个非零剩余类。对其他有关素数取 $C\equiv1$ 即可。

先要求

$$
 q\equiv5\pmod{2P},\qquad
 q\equiv R+5/v_i\pmod {r_i^{2d_i}}\quad(1\le i\le h), \tag{3}
$$

其中除法表示模逆。对整除 $R$ 的其余奇素数，除 $v_i$ 外取 $q\equiv1$。定义

$$
 n_j=(qg_j-k-1)/2,\qquad m_j=n_j+Rg_j/2 .
$$

还要给每个 $v_i$ 选 $q\bmod U_i$。当 $j\ne i$ 时，$U_i\mid Rg_j/2$，两区间在所有 $v_i$ 幂层直至 $U_i$ 的倍数个数都相同。当 $j=i$ 时，只有最高层待处理。此时 $q\mapsto n_i\bmod U_i$ 是双射，起点在模 $U_i$ 下平移了 $U_i/v_i$。长度 $k$ 的区间中 $U_i$ 的倍数个数只依赖起点是否落在末尾长 $k\bmod U_i$ 的剩余段中。平移改变该指标值的起点至多 $2U_i/v_i$ 个。再排除 $v_i\mid qp(p+q)$ 的至多 $3U_i/v_i$ 个类，仍有可选的 $q$。

所有条件可同时实现，并让 $q$ 任意大。因此 $\gcd(q,R)=1$，$p/q$ 确为最简方向，所有 $m_j,n_j$ 均合法。还可令 $1<p/q<2^{1/k}$。第 4 节允许 $R$ 在构造完成后随 $q$ 一起改变，把方向误差缩到 $O(q^{-2})$。

**真实系数。** 由 [Period.layers](../LeanSmallProblems/Erdos677/Period.lean)，$\nu_\ell(P_z/M_z)$ 是每层 $\ell^b$ 的倍数个数减一后取非负部分的和。大于 $k$ 的层贡献为零。除 $v_i$ 外的奇素数，其不超过 $k$ 的各层均整除 $Rg_j/2$，故奇素数的全部贡献相同。对素数 $2$，平移量模 $P$ 是 $P/2$，低层都重合。由式 (3)，

$$
 n_j\bmod P=(5g_j-k-1)/2\in[0,P/2).
$$

故在 $P$ 层，长度 $3P/2$ 的后一区间比前一区间多一个倍数，真实系数恰为 $1:2$。

**指定素数。** 缺少指标 $j$ 时取尺度 $g_j$。对每个 $i\ne j$，置 $s=(k+1-\tau_{ij})/2$，由式 (3) 得

$$
 2(n_j+s)\equiv Rg_j,\qquad 2(m_j+s)\equiv 2Rg_j\pmod {r_i^{2d_i}}.
$$

因 $r_i^{d_i}\parallel R$ 且 $r_i\nmid g_j$，这两个数的 $r_i$ 指数均为 $d_i$。其余位置都是单位，平移后模 $r_i^{d_i}$ 不变。对上述位置先约去 $r_i^{d_i}$ 再相除，得到式 (2)。这给出了同一个方向上所有真子族的见证。

## 4. 与已有检验的交集和局限

这里 $\nu_2(p-q)=a$，$\nu_2(p+q)=1$，$L_k=PG$。在[联合平方](erdos677-joint-pin.md)的记号下，$F=P$，$C'=G$，$J=1$，故该文的尺度上限恰为本页的 $G$，且 $W=M=K_{\rm joint}=N=1$。可用的无平方因子数 $D$ 必须整除每对不同位置的 $c_b c_{b'}$，其中 $c_b=G/b$，$b$ 取正奇偏移 $1,3,\ldots,k-1$。于是 $D\mid G$。对每个 $i$，$b=U_i,3U_i$ 是两个不同的合法偏移，且两个 $c_b$ 都与 $v_i$ 互素。故 $v_i\nmid D$，从而 $D\mid G/g_j=t_j$。于是 $S_D=D^2\mid t_j^2$，自动通过所有 $S_D\mid t_j^2(t_j^2-R_D)$。

**可以保持二次逼近的阶。** 固定以上构造给出的一对既约 $p_0,q_0$。对任何足够大的既约 $p,q$，只要
$$
 (p,q)\equiv(p_0,q_0)\pmod L,\qquad L=2PG\prod_i r_i^{2d_i},
$$
且 $p-q$ 足够大，第 2 节的两条断言与本节的联合平方同余仍然有效。下面通过选择逼近方向实现 $1<p/q<2^{1/k}$。实际上对 $R=p-q$ 的要求只用到了它模 $2P$、$G$ 和 $r_i^{2d_i}$ 的剩余类。对其他素因子无需条件，既约性已经单独要求。

取 $\xi=2^{1/k}$ 的相邻渐近分数 $a_n/b_n<\xi<a_{n-1}/b_{n-1}$，沿这样的 $n$ 趋向无穷。用
$$
 (p,q)=s(a_n,b_n)-t(a_{n-1},b_{n-1}).
$$
这里 $s,t$ 仅为本段使用的整数系数。两列的行列式为 $\pm1$，故所需的 $s,t$ 模 $L$ 剩余类唯一，且没有同时整除 $s,t,L$ 的素数。先取 $1\le t\le L$，再在 $s$ 的剩余类中选 $s>t$，并令 $s$ 对所有整除 $t$ 而不整除 $L$ 的素数余 $1$。这样 $\gcd(s,t)=1$，从而 $\gcd(p,q)=1$。只有有限对剩余类，$s,t$ 可由仅依赖 $L$ 的常数控制。于是 $b_n\le q\le sb_n$，且
$$
 0<q\xi-p< s/b_{n+1}+t/b_n\le s(s+t)/q.
$$
故同一族可取任意大的分母，并有 $0<\xi-p/q=O_L(q^{-2})$。

**同一构造还通过平方上界。** 下面只用刚选出的连分数子族。沿用本节的 $t$ 作为连分数系数，互补平方另写 $x_j=(G/g_j)^2$。由 $a_nq-b_np=t$ 和 $q\ge b_n$，

$$
 q^2(\xi-p/q)>tq/b_n\ge1.
$$

$5g_j>7P/4$ 给出 $g_j>7k/30$。由 $4^u$ 在 $[0,1]$ 上的凸性，$\xi^2-1\le3/k$。因此对充分大的 $k$，

$$
 3g_j^2q^2(\xi^2-(p/q)^2)>6g_j^2>3k>(k^2-1)(\xi^2-1).
$$

又 $qg_j=2n_j+k+1$，故 $3q^2g_j^2>k^2-1$。整理上式得

$$
 3p^2g_j^2-(k^2-1)<\xi^2(3q^2g_j^2-(k^2-1)).
$$

两侧取 $k$ 次方正好是 [RaySearch.crosses](../LeanSmallProblems/Erdos677/RaySearch.lean) 在 $g_j^2$ 处的条件。由该文件的 $first\_le\_iff$ 得首个越界整数不超过 $g_j^2$。再由 $(p-q)g_j\ge2k$，可知 $x_j$ 同时通过 [squareCeiling](../LeanSmallProblems/Erdos677/RayJointPin.lean) 的两个上界。这只用了越界条件的一侧，另一侧在第 5 节检验。

这说明在真实系数、尺度整除和联合平方同余下，仍不能只检查固定个数的素数能否共用尺度。二次逼近的常数依赖模数，未达到[方向逼近界](erdos677-farey.md)要求的显式常数和对 $g$ 的依赖。这里也没有断言见证通过其他素数的完整检验。若进一步只加单向逼近界 $q^2g^2(\xi-p/q)\le3(k-1)^2$，上述任意大小的不相容性是否仍能实现，本文没有解决。下面处理更强的双侧平方界。

## 5. 加回双侧平方界后，单项可行即联合可行

上面的不相容族能否同时通过碰撞所需的双侧实数界？对于本页所用的大模数方向，答案是否定的。这里甚至不需要三个不同素数。下面的整数证明见 [RayScaleBand](../LeanSmallProblems/Erdos677/RayScaleBand.lean)。

固定 $k,A,B,p,q$，要求 $\gcd(p,q)=1$。令 $b$ 为 [RaySearch](../LeanSmallProblems/Erdos677/RaySearch.lean) 的首次越界整数，或任一固定的自然数。尺度集合 $\mathcal B$ 只保留

$$
 \begin{gathered}
 k<qg,\qquad pg\equiv qg\equiv k+1\pmod 2,\\
 b\le g^2,\qquad 3q^2g^2<3q^2 b+2(k-1)(k-2).
 \end{gathered}                                                       \tag{3'}
$$

$k\ge3$ 时，真实碰撞满足 $p\le4q$ 和上述全部条件，见 $scaleBand\_of\_collision$。由固定的 $p,q$ 至少有一个奇数，$\mathcal B$ 内两个不同尺度 $u<v$ 必有 $v\ge u+2$，故

$$
 12q^2(u+1)\le 3q^2(v^2-u^2)<2(k-1)(k-2).
$$

当 $k\le6q$ 时，$(k-1)(k-2)\le k^2<6q^2u$，矛盾。证明也适用于 $k\ge3$ 且较小尺度单独满足 $(k-1)(k-2)\le6q^2u$ 的情形。若 $q<p\le4q$，存在任意一个 $d\ge k$ 整除 $p-q$ 或 $p+q$，则 $k\le d\le p+q\le5q$，自动满足唯一性条件。这里没有要求 $d$ 是素数幂。若只有 $d\mid(p\pm q)g$ 而没有 $d\mid p\pm q$，则不能据此推出该条件。

**直接恢复。** 对 $q>0$，取

$$
 a=\max\left(\left\lfloor\frac{k}{q}\right\rfloor+1,\
 1+\left\lfloor\sqrt{\max(b-1,0)}\right\rfloor\right).
$$

若 $(k-1)(k-2)\le6q^2a$，任何 $g\in\mathcal B$ 均等于 $a$ 或 $a+1$。这是因为 $a^2\ge b$ 且 $g\ge a$，$g\ge a+2$ 会违反上面的差值界。若 $a$ 满足两项奇偶条件就取 $a$，否则取 $a+1$，再检验所得值。$k\le6q$ 足以保证这个门槛。由此读出 $g$ 不用先选起点的周期剩余类。尺度唯一仍然需要检查真实周期系数和乘积方程。

**任意族的结论。** 当 $k\le6q$ 时，对任意指标集及关于同一 $g$ 的任意附加条件 $F_i$，$scaleBand.family\_iff$ 证明

$$
 \left(\exists g\in\mathcal B,\ \forall i,\ F_i(g)\right)
 \quad\Longleftrightarrow\quad
 \mathcal B\ne\varnothing\ \land\ \forall i\ \exists g\in\mathcal B,\ F_i(g).
$$

空指标集也允许。不同条件必须共享固定方向、同一 $b$ 和整个双侧界。若附加条件还有其他需要共享的未知量，须先把它们纳入同一谓词，不能仅靠 $g$ 唯一断言其他未知量也相容。

因此第 2 节的任意大最小不相容族在加入 (3') 后消失。在连分数子族中甚至可直接定位失败。取足够大的 $q$，将第 4 节的估计用于 $g^2$ 被 $k$ 替换的越界测试，仍有 $3k q^2(\xi^2-(p/q)^2)>6k$ 且 $3q^2 k>k^2-1$，所以 $b\le k$。所有见证 $g_j^2>(7k/30)^2>k$（充分大 $k$），而 [RayBound.big_den](../LeanSmallProblems/Erdos677/RayBound.lean) 的同一差值计算在 $3q^2\ge 2(k-1)(k-2)$ 时要求 $g_j^2=b$。故它们通过平方上界，却都违反 (3') 的严格上端。原猜想仍未证明。

### 尚未由该公式直接读出的尺度有显式高度界（纸笔）

这里 $a$ 沿用第 5 节的整数下界。若 $6q^2a<(k-1)(k-2)$，则 $k>6q$。令 $D_0=(k-1)(k-2)/(6q^2)$，有 $b\le a^2<D_0^2$。代入 (3') 得

$$
 g^2<b+4D_0<D_0^2+4D_0<(D_0+2)^2.
$$

从而 $qg<(k-1)(k-2)/(6q)+2q<k^2/(6q)+k/3$。用 $2n+k+1=qg$ 和 $2m+k+1=pg\le4qg$ 得到

$$
 \boxed{\quad q<k/6,\qquad n<k^2/(12q),\qquad m<k^2/(3q)+k/6.\quad}
$$

同时 $p+q\le5q<k$，故大模数方向条件在这个范围内根本不会出现。这给出了本节直接恢复公式未覆盖的区域，未说明该区域存在碰撞。若 $6q^2a\ge(k-1)(k-2)$，直接恢复后仍须排除第一个候选。
