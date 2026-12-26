# Erdős 677 的中心尺度、素数指数与任意层检验

接[相邻分数候选表](erdos677-farey.md)。这里固定长度、周期系数和中心比例，允许起点在所有高度上变化。主要结果是两个必要条件的**最大共同尺度**，以及不要求尺度有大素因子的逐层同余。它们还没有排除所有比例。

## 1. 变量和已证的精度

设 $k\ge3,\ m\ge n+k,\ n\ge0$。令 $P_a=\prod_{i=1}^k(a+i)$，$M_a=\operatorname{lcm}_{1\le i\le k}(a+i)$，取最简比
$A:B=(P_n/M_n):(P_m/M_m)$。两段最小公倍数相同称为碰撞，恰等价于 $AP_m=BP_n$。写

$$
\begin{gathered}
x=2m+k+1=pg,\quad y=2n+k+1=qg,\quad
\epsilon=k\bmod2,\quad \tau_i=k+1-2i\quad(1\le i\le\lfloor k/2\rfloor),\\
L_*=\operatorname{lcm}_i\tau_i,\quad L_k=\operatorname{lcm}(1,\ldots,k),\quad
D=\gcd(g,L_*),\quad w=g/D,\quad v=L_*/D,\\
N=w^2,\quad c=v^2,\quad t_i=(L_*/\tau_i)^2,\quad H=\sum_i t_i,\\
\alpha=Ap^\epsilon,\quad\beta=Bq^\epsilon,\quad P=p^2-q^2,\quad \Delta=\beta-\alpha,\\
r=\gcd(\Delta,\alpha P),\quad J=\Delta/r,\quad E=\alpha P/r,\quad
C=\gcd\left(L_*,\frac{(1+\epsilon)L_k}{AB}\right).
\end{gathered}
$$

取 $g=\gcd(x,y)$ 时方向 $p/q$ 既约。除相邻分数定位外，以下主整除式也允许未约尽的表示。真碰撞要求 $p>q$ 和 $\Delta>0$，下文的尺度上限只在 $J>0$ 时使用。$C,J,E,H$ 都不依赖 $g$。

[RayReduced](../LeanSmallProblems/Erdos677/RayReduced.lean) 把中心配对化为
$Q_s=\prod_i(c-Ns^2t_i)$，碰撞时 $\alpha Q_p=\beta Q_q$。因为 $\gcd(v,w)=1$，每个 $Q_s$ 都与 $N$ 互素。

[RayDigit.product_digit](../LeanSmallProblems/Erdos677/RayDigit.lean) 对任意有限乘积证明，若 $f_i=h_i-Rt_i,\ h_i\equiv c\pmod N,\ N\mid R$，则存在整数 $u$ 使

$$
\prod_i f_i=\prod_i h_i+Ru,\qquad
cu+\left(\sum_i t_i\right)\prod_i h_i\equiv0\pmod N.
$$

取 $R=NP$，结合加权等式得 $N^2P\alpha\mid Q_q(c\Delta+NP\alpha H)$。先在整数中消去 $r$，再用 $Q_q$ 是单位，得到 [RayMoment](../LeanSmallProblems/Erdos677/RayMoment.lean) 的 `moment_test` 和 `moment_exact`

$$
N^2\mid cJ+NEH,\qquad
\boxed{\gcd(J,w^4)=w^2\gcd(H,w^2)}. \tag{1}
$$

第一式推出 $N\mid J$，再由 $\gcd(E,J)=1$ 得 $\gcd(E,N)=1$。因此 $\gcd(J,N^2)=\gcd(NEH,N^2)$。整个过程允许 $r$ 与 $N$ 有公因子。第二式保留了赋值信息，仍会丢失第一式中的单位余数。

## 2. 给定方向后，把一类全高度检验压到一次

[RayBudget](../LeanSmallProblems/Erdos677/RayBudget.lean) 由 [Period.squeeze](../LeanSmallProblems/Erdos677/Period.lean) 和 $g\mid(1+\epsilon)(m-n)$ 得 $D\mid C$，甚至无须碰撞。碰撞时还有 $g^2\mid C^2J$。写 $\xi=(B/A)^{1/k}$，则

$$
 q^{2+\epsilon}(\xi-p/q)>\frac{k^2-1}{3kB C^2}.
$$

令 $a=\nu_\lambda(w),\ j=\nu_\lambda(J),\ h=\nu_\lambda(H)$。[RayProfile.profile_iff](../LeanSmallProblems/Erdos677/RayProfile.lean) 证明 (1) 的公因数等式恰等价于对每个素数 $\lambda$ 都有

$$
(2a\le h\ \land\ 4a\le j)\quad\text{或}\quad(2a>h\ \land\ j=2a+h).
$$

低层允许一段连续指数，高层最多有一个指数。低层和高层之间可能有空档。令

$$
a_*=\begin{cases}
 (j-h)/2 & j>2h\ \text{且}\ j-h\ \text{为偶数},\\
 \min(\lfloor h/2\rfloor,\lfloor j/4\rfloor)&\text{其余情形},
\end{cases}\qquad
W=\prod_{\substack{\lambda\mid J\\\lambda\nmid L_*/C}}\lambda^{a_*},
\qquad g_*=CW .
$$

[RayCap.jointCap_spec](../LeanSmallProblems/Erdos677/RayCap.lean) 给出两个结论。

1. 若 $D\mid C$ 且 (1) 的公因数等式成立，则 $g\mid g_*$。理由是 $L_*/C\mid v$，故该部分的素数不能再出现在 $w$ 中。
2. $g_*$ 本身满足这两个条件。事实上 $\gcd(W,L_*/C)=1$ 保证 $\gcd(g_*,L_*)=C$，而 $W$ 在各素数上都使用允许的指数。

所以 `joint_iff` 允许再指定任意沿正整数整除关系向上传递的条件。存在同时符合这些条件的正尺度，当且仅当 $g_*$ 通过附加条件。`lower_iff` 将其用于

$$
\begin{gathered}
qg\ge k+1,\qquad (p-q)g\ge2k,\qquad 3q^2g^2>k^2-1,\\
 A^2(3p^2g^2-k^2+1)^k<B^2(3q^2g^2-k^2+1)^k .
\end{gathered}
$$

任何一项在 $g_*$ 上失败就排除整个方向。例如 $J$ 无平方因子时 $W=1$，若 $(p-q)C<2k$ 则所有高度都不可能。即使 $J$ 含平方因子，若每个 $\lambda\mid J$ 都满足 $\lambda\nmid H$ 且 $\nu_\lambda(J)$ 为奇数，也有 $W=1$。这是指数公式的直接纸笔推论。

`reject_zero` 对指定既约方向有效。`reject_located` 另需 $3(k-1)\le y,\ x\le3y,\ g\ge k$，以及 [RayLocation](../LeanSmallProblems/Erdos677/RayLocation.lean) 中包围 $\xi$ 的合法相邻分数和 $T\le q<2T$。此时仅左端点可能出现，故一次失败排除这一整段内满足上述条件的碰撞。这里没有在 Lean 中预设位置条件普遍成立。

最大性只对 $D\mid C$ 和 (1) 的公因数等式成立。不保证 $g_*$ 的每个因子都合格，也不保证 $g_*$ 给出整数起点、真实系数、完整同余或真实乘积等式。Lean 中的有限素因子乘积采用 `noncomputable` 定义，本轮没有做数值枚举。

## 3. 检验失败时，哪个素数真的发生了分歧

以下不假设碰撞。令 $G=\gcd(M_m,M_n)$，$U=M_n/G,\ V=M_m/G$，将 $\alpha:\beta$ 约为 $F:F'$。[RayDigitGap](../LeanSmallProblems/Erdos677/RayDigitGap.lean) 给出 $Q_pFU=Q_q F'V$。若 $d\mid N^2P$ 且存在 $j\ge0$ 使 $d\mid N^j$，则 `digitTest_iff` 证明

$$
U\equiv V\pmod d\quad\Longleftrightarrow\quad cF\equiv cF'+NP HF\pmod d .
$$

这是真实系数下的双向判据。对 $p>q$，所有允许的正模数合起来等同于单个模数 $N^2\prod_{\lambda\mid N}\lambda^{\nu_\lambda(P)}$。

[RayWitness.support_exact](../LeanSmallProblems/Erdos677/RayWitness.lean) 对每个 $\lambda\mid w$ 证明

$$
\max(\nu_\lambda(M_m)-\nu_\lambda(M_n),0)=\nu_\lambda(F),\qquad
\max(\nu_\lambda(M_n)-\nu_\lambda(M_m),0)=\nu_\lambda(F').
$$

这里没有指数上限。若 $\gcd(w,FF')>1$，共同素因子直接给出分歧。若 $\gcd(w,FF')=1$ 而某个允许模数的检验失败，则 `mismatch_outside` 证明必有另一个素数 $\lambda\nmid w$ 和某个 $\lambda^e>k$，仅整除一侧的最小公倍数。只凭同余失败无法把见证指定为检验所用的素数。

## 4. 跨过 $w=1$ 的限制

$w=1$ 时第 3 节只有模 $1$。改用 [RayLayers](../LeanSmallProblems/Erdos677/RayLayers.lean) 的 `layer_test`。对各个 $i$ 独立选择正整数 $d_i\mid\gcd(g,\tau_i)$，写 $t'_i=\tau_i/d_i,\ u_i=g/d_i$。对任意正整数 $M$ 同时取

$$
X_i\equiv-(t'_i)^2,\qquad Y_i\equiv u_i^2\pmod M,\qquad
Z(S)=\prod_i(X_i+S Y_i).
$$

那么碰撞要求

$$
\boxed{rM\mid\beta Z(q^2)-\alpha Z(p^2).} \tag{2}
$$

`layer_eq` 先消去各对的公共平方。`mixed_congr` 用 `Finset.prod_add` 展开，含 $j$ 个 $Y_i$ 的项都有系数差 $\beta q^{2j}-\alpha p^{2j}$。由 $r\mid\Delta,\ r\mid\alpha P$ 得每个系数差都是 $r$ 的倍数，故坐标变化产生的误差被 $rM$ 整除。即使 $r$ 与 $M$ 不互素，也能保留全部精度。

`trim_test` 取 $d_i=\gcd(g,\tau_i),\ M=L^2$。若 $L\mid t'_i$，将 $X_i$ 置零，若 $L\mid u_i$，将 $Y_i$ 置零，其余坐标保留原值。下面的分层解释是纸笔特化。取 $L=\lambda^s$，$s\ge1$，令 $a=\nu_\lambda(g),\ \mu_i=\nu_\lambda(\tau_i)$。

| 条件 | 代入 $p^2,q^2$ 之前保留的因子 |
| --- | --- |
| $\mu_i+s\le a$ | $-(t'_i)^2$ |
| $\mu_i\ge a+s$ | $S u_i^2$ |
| $\lvert\mu_i-a\rvert<s$ | $S u_i^2-(t'_i)^2$ |

取 $s=1+\max(0,a-\nu_\lambda(L_*))$ 就得到[任意指数的局部同余](erdos677-scale-primes.md)式 (3)。为核对记号，该页的 $H,\delta,S,L_0$ 分别为本页的 $r,J,H,C$。沿用该页第 3 节的其余记号，把 (2) 右侧记为 $\mathcal T$，令 $D'=\prod_i(d_i/\lambda^{m_i})$。逐项还原被约去的单位得

$$
(D')^2\mathcal T=(-1)^{h-r'} C' z^{2r'} H' F_{\lambda,l}(z^2),
$$

其中 $r'=\#\{i:\mu_i>l\}$，$C'=\prod_{\mu_i<l}s_i^2$，$H'$ 是该页的系数公因数。$D', C'$ 是单位，$r'>0$ 时 $z$ 也是单位，消去 $H'$ 即得该式。该页还证明了唯一最高偏移时的局部充要条件，包括二进制的额外一位。这些局部根尚未保证来自同一个正整数 $g$。

对给定的真实区间，固定一个素数让 $s$ 无界增长，最终没有因子被简化。此时通过全部精度与原乘积相等同义。真正要找的是在保留大量单项因子时就能证明失败的层，或若干层在同一 $g$ 上无法同时满足的原因。

## 5. 复盘、来源与下一步

* **周期与中心。** 本轮直接复用 [Period.squeeze](../LeanSmallProblems/Erdos677/Period.lean)、[RayLower](../LeanSmallProblems/Erdos677/RayLower.lean)、[RayLocation](../LeanSmallProblems/Erdos677/RayLocation.lean) 和 Mathlib 的 `Nat.factorization_prod_pow_eq_self`。周期给出 $D$ 的上限，精确指数给出 $w$ 的上限。二者可同时取到，所以仅加强这两个上限的拼接已无余地。
* **局部根。** [尺度与最高偏移](erdos677-scale-primes.md)和[局部恢复](erdos677-central-powers.md)给出两种试推。高层素数若真实出现，可经局部唯一平方根和全局高度界恢复同一个 $g^2$。低层仍可能有多个单位类。下一步优先把 $d_i$ 的层与周期命中数逐素数联立，检验是否能强迫至少一个有效的高层，或在所有层都低时压低 $g_*$ 到区间分离门槛以下。
* **正反方向。** [两位置以外的质量](erdos677-det-neighbors.md)用 $p-q,p+q$ 的素数幂分配给出另一组必要界，包含对称删位时的平方加强。改变相邻分数基底只改变贝祖代表元，无法独自产生新矛盾。值得检验的是余下位置的质量下界能否与第 4 节对同一尺度的同余相抵触。
* **查重。** 对照了本库的中心配对、正反方向、周期与局部余积结果，检索了本地参考库，并核对 Danesh–Bianchetti 的 [Prime-Power Transport and a Three-Site Reduction](https://doi.org/10.14445/22315373/IJMTT-V72I9P101)（[全文](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf)）。命题 25、定理 26 已处理基本中心尺度整除和平方多项式，定理 14 有两位置的分离论证。本轮在这些结构上考察共同约分后的精度、最大尺度和真实缺额。检索范围有限，未作首创性判断。

**验证范围。** Lean 代码见 `bea302c` 和 `efe576f`。`lake build LeanSmallProblems.Erdos677.All` 成功，`lake env lean` 打印涉及的 74 个公开定理的公理，仅有 `propext`、`Classical.choice`、`Quot.sound`。经 `lmcp` 调用 `lean_diagnostic_messages`，10 个变动文件全部返回成功，诊断为空，无超时或部分结果。客户端在收到完整响应后清理子进程时报告 `Event loop is closed`。另有独立代理只读复核 RayBudget、RayDigitGap、RayMoment、RayLayers 和三篇配套推导，未独立重建。已按复核补齐局部余积的模数依据。主猜想 [erdos_677](../LeanSmallProblems/Erdos677.lean) 仍保留 `sorry`。
