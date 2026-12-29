# Erdős #677 · 首次覆盖、平移比例和实际整数商

2026-12-29。接[上轮的两个缺口](erdos677-relay-stop.md)及[平移损耗的精确最大值](erdos677-shift.md)。用户新转交的学案第 20、17、12、10、11、13 份，另有[逐项回复和跨间距传递的限制](erdos677-inquiry.md)。本文没有证明 [#677](https://www.erdosproblems.com/677)。

## 1. 把首次覆盖写成确实存在的对象

令 $k>0,\ x\ge0,\ y=x+d,\ d\ge k$。设
$$
 P(x)=\prod_{i=1}^k(x+i),\quad M_x=\operatorname{lcm}_{1\le i\le k}(x+i),\quad
 L_j=\operatorname{lcm}(1,\ldots,j),\quad T=L_{k-1},\quad f_x=P(x)/M_x .
$$
$L_0=1$。用 $H_x=(k-1)!/f_x$ 标记损耗相位，$H_x\mid U=L_k/k$。由 [PascalPeak](../LeanSmallProblems/Erdos677/PascalPeak.lean)，
$$
 M_y=kH_y\binom{y+k}{k}.
$$
称 $x+k\le y,\ M_x\mid M_y$ 为不相交覆盖。因为 $kH_y\mid L_k\mid M_x$，覆盖中的整除恰等价于
$$
 \frac{M_x}{kH_y}\ \Bigm|\ \binom{y+k}{k}.
$$
如果取等，右侧正好等于要求的除数。因此从较小的同标号位置找更早的全覆盖，本身已经要求比同值处更低的严格递增二项式系数容纳该除数。

**允许哪些余数和标号（Lean）。** 任取 $G,Q>0$ 和 $b,N\ge0$，
$$
 \boxed{\quad \exists y\ge N,\ y\equiv b\bmod Q,\ G\mid M_y
      \iff \gcd(G,Q)\mid M_b.\quad} \tag{1}
$$
同余窗口具有相同的 $\gcd(M_y,Q)$，故必要。反向对每个 $p\mid GQ$，令 $i=v_p(G), j=v_p(Q)$。取 $z\in(b,b+k]$ 被 $p^{\min(i,j)}$ 整除。若 $i\le j$，保留 $b$ 即可。若 $i>j$，将 $b$ 加上 $(p^i-1)z$，新窗口相应的项成为 $p^i z$，起点仍同余于 $b\bmod p^j$。保留新起点至 $p^{\max(i,j)}$，用中国剩余定理合并，起点可任意高。见 [ReturnClass.project、lift](../LeanSmallProblems/Erdos677/ReturnClass.lean)。

取 $Q=L_k$，(1) 右边恒真。每个 $h\mid U$ 都是实际标号。具体地，每个素数 $p$ 的自由层数为 $\lfloor\log_p k\rfloor-v_p(k)$，由库内 PascalRoom.fill 和 top_balance 可逐素数指定 $v_p(h)$，再合并。于是每个 $h$ 都有任意高的覆盖。这里允许覆盖中出现额外因子，要求指数逐个相等时的结论不同。见 [ReturnLabel](../LeanSmallProblems/Erdos677/ReturnLabel.lean)。

以 $\beta_h(x)$ 表示 $H_y=h$ 的最早不相交覆盖。它对每个 $h\mid U$ 存在，且
$$
 [\forall y\ge x+k,\ M_y\ne M_x]\quad\Longleftrightarrow\quad
 [\forall h\mid U,\ M_{\beta_h(x)}\ge2M_x]. \tag{2}
$$
正向用整数商。反向用固定标号时 $M_y$ 严格增加。取任意可行余数类也都有最早覆盖。见 [ReturnFirst](../LeanSmallProblems/Erdos677/ReturnFirst.lean)。这给每个给定的 $x,k$ 有限次首次覆盖检验。**存在最小值与最小值严格超过是两条不同的命题。**

## 2. 覆盖可以在任意预设相位中同时推迟

对 $k\ge2$ 和任意 $a,N,J\ge0,\ Q>0$，存在 $x\ge N,\ x\equiv a\bmod Q$，使得
$$
 \forall y\ge x+k,\quad M_x\mid M_y\quad\Longrightarrow\quad y>J(x+k). \tag{3}
$$

**端点证明（Lean）。** 令 $u=a+1,\ V=J(u+k)+k$。取素数 $R\equiv1\bmod Q$，大于 $N+1+L_{(u+V)k}$，置 $x=uR-1$。每次覆盖在晚段某处给出 $y+j=vR$，其中 $v>u$。若 $y\le J(x+k)$，则 $v\le V$。对每个素数幂 $q\mid x+k$，存在 $y+\ell$ 也是其倍数。于是
$$
 q\mid v(x+k)-u(y+\ell)=v(k-1)+u(j-\ell).
$$
最右侧至少 $(v-u)(k-1)>0$，至多 $(u+v)k$，所以 $x+k\mid L_{(u+V)k}$，与 $R$ 的选择矛盾。见 [ReturnGap](../LeanSmallProblems/Erdos677/ReturnGap.lean)。这里只需早段整除晚段。与[两点对齐](erdos677-alignment.md)的共同方法是用一处比例控制另一处的素数幂。

**平移前缀。** 如果 $y\ge k,\ y\ge4V(x+k)$，二项式上下界给出 $M_y>V^kM_x$。在 (3) 取 $J=4V(F+1)$ 便有
$$
 M_{y+t}>V^k M_{x+t}\qquad
 (\text{同一个 }x,\ \text{所有不相交覆盖 }y,\ 0\le t\le F(x+k)).
 \tag{4}
$$
$F,V$ 是选择 $x$ 之前任意指定的自然数。见 [ReturnFirst.initial](../LeanSmallProblems/Erdos677/ReturnFirst.lean)。由 (1) 和标号可实现性，(4) 同时包括每个标号的最早覆盖。它限制了仅用首次性、固定精度相位和单向覆盖就试图强迫近处不增长的路线。它还给出每个起点余数类中任意高的、所有晚段都不能同值的早段。它没有在 $y<4(x+k)$ 的剩余范围内制造任何同值反例。

## 3. 平移预算改用间距的倍数后有精确分界

记
$$
 B(k,d)=\frac{L_k}{\gcd(L_k,\operatorname{lcm}(k,d))}
       =\max_n\frac{f_{n+d}}{f_n}.
$$
[ShiftSharp](../LeanSmallProblems/Erdos677/ShiftSharp.lean) 给出上界和达界相位。[ReturnRate](../LeanSmallProblems/Erdos677/ReturnRate.lean) 证明每段长 $T$ 的起点都含达界位置，$B$ 只依赖 $d\bmod T$。此处 $B$ 表示最大损耗比。

**精确量词（Lean）。** 固定 $k\ge2,\ p,q,d_0,Q>0,\ a\ge0$。设 $T\mid Q$ 且
$\gcd(M_a,Q)\mid M_{a+d_0}$。对每个 $x\equiv a\bmod Q$，记 $y(x)$ 是 $y\equiv a+d_0\bmod Q$ 的首次不相交覆盖，(1) 保证存在。则
$$
\begin{aligned}
 &(p+q)^k\le B(k,d_0)p^k\\
 &\quad\Longleftrightarrow\quad
 \exists N\ \forall x\ge N,\ x\equiv a\bmod Q\ \Longrightarrow\\
 &\hspace{45mm}
 \exists t\ge0,\ qt\le p(y(x)-x),\quad M_{y(x)+t}\le M_{x+t}.
\end{aligned} \tag{5}
$$
正向甚至对同一余数条件的**每个覆盖**给出严格下降。反向若幂条件失败，任意高处都能选到一个 $x$，使每个这样的覆盖在整个预算内**严格增长**。因此 (5) 的右侧也可以把非增长换成严格下降。见 [ReturnThreshold.sharp、enough、short](../LeanSmallProblems/Erdos677/ReturnThreshold.lean)。

**证明要点。** 写 $d=y-x$。
若 $(p+q)^k\le B(k,d)p^k$，在损耗比达界且 $pd<q(n+1)$ 处，每一项 $1+d/(n+i)$ 都小于 $(p+q)/p$，故严格下降。对 $x\ge T,\ w=\lfloor pd/q\rfloor\ge T$，在 $[x+w-T,x+w)$ 取这个相位就够了。覆盖还保证 $M_x$ 整除全部跨段距离的最小公倍数。若 $d<qT$，则 $x+1\le M_x\le4^{qT+k}$。故 $N=T+4^{qT+k}$ 足够，未尝试最优化。

反向不能仅从 $qt\le pd$ 推出 $q(x+t+k)\le pd$。为吸收多出的 $x+k$，设 $B_0=\lfloor((p+q)^k-1)/p^k\rfloor$，选整数 $H$ 使
$$
 B_0(pH+q)^k<(pH+q+qH)^k.
$$
可取 $H=B_0(1+q)^k p^{k-1}+1$，用 $(n+q)^k\le n^k+(1+q)^k n^{k-1}$ 核对。使用 (3) 令每个覆盖都有 $H(x+k)\le d$。当 $qt\le pd$ 时，
$$
 qH(x+t+k)\le(pH+q)d .
$$
故平移后乘积比至少为 $(1+qH/(pH+q))^k>B_0$。同一个 $x$ 对所有 $B(k,d)\le B_0$ 的覆盖有效，包含不满足 (5) 左侧的全部间距。

**连续写法（纸笔推论）。** $B=1$ 时处处严格增长。若 $B>1$，置 $\gamma=1/(B^{1/k}-1)$，用 $\tau,\tau_-$ 表示最早非增长、最早严格下降的非负平移。对所有 $x,d>0$ 以及 $x=0,d>0$，
$$
 \max(0,\gamma d-x-k)\le\tau\le\tau_-<
 \max(0,\lfloor\gamma d\rfloor-x)+T.
$$
下界看最小乘积因子，上界从 $\max(x,\lfloor\gamma d\rfloor)$ 起取达界相位。因此固定 $k$ 和间距相位，沿 (3) 让 $d/(x+k)$ 趋于无穷，两种首次时间除以 $d$ 都趋于 $\gamma$。这解释了为何精确分界处也可以出现严格下降。由 (4) 知后面下降仍可能与初始的大幅超过同时发生，不能把 (5) 当成同值证书。

**依赖外部定理的加强。** 对每个固定 $k\ge3$，沿所有 $x\to\infty$ 的不相交覆盖，实际有 $d/(x+k)\to\infty$。否则某子列上 $y\le C(x+k)$，则 $M_y/M_x\le k! P(y)/P(x)$ 有界。在覆盖下，[同形状有限性 §4.1](erdos677-mirror-tests.md)的双向缺额乘积恰是这个整数商，应用该处基于 Siegel 整点定理的纸笔证明即矛盾。这使连续写法的极限对固定 $k\ge3$、固定活跃间距相位的所有高处覆盖成立。它不提供有效截止值，未在 Lean 中形式化，也不参与 (1)–(5) 的证明。不得交换“固定长度”和“所有长度”的量词。

## 4. 什么样的平移符号确实能判别初始覆盖商

假设 $M_y=uM_x$，$u$ 为正整数，$t>0$。用正整数 $C,D$ 表示相对的损耗变化
$$
 \frac CD=\frac{f_{y+t}/f_{x+t}}{f_y/f_x}.
$$
可先约分。若
$$
 (C+1)kdt<(y+1)(x+t+1),                                     \tag{6}
$$
则有下列严格二分
$$
 \boxed{\quad
 Du\le C\Longrightarrow M_{y+t}<M_{x+t},\qquad
 Du>C\Longrightarrow M_{y+t}>M_{x+t}.\quad}                 \tag{7}
$$
第一条无需 (6)。[ReturnSign.read、detect、period、transfer](../LeanSmallProblems/Erdos677/ReturnSign.lean) 已验证带 (6) 的二分、判等、周期特例及碰撞到下降的单向结论。第一条对一般 $u$ 去掉 (6) 也由下列乘积比较直接得到。

**证明。** 令 $N=(y+1)(x+t+1)$。逐项交叉乘积之差恒为 $dt$。故
$$
 1-\frac{kdt}{N}\le
 R:=\frac{P(y+t)P(x)}{P(y)P(x+t)}
   =\prod_{i=1}^k\left(1-\frac{dt}{(y+i)(x+t+i)}\right)<1,\qquad
 \frac{M_{y+t}}{M_{x+t}}=\frac{Du}{C}R .
$$
下界由归纳得出。若 $Du>C$，则 $Du\ge C+1$，而 (6) 保证 $R>C/(C+1)$，故严格增长。另一方向用 $R<1$。

特别地，若 $1\le C/D<2$ 且满足 (6)，那么严格下降恰好识别 $u=1$，严格增长恰好识别 $u\ge2$。可以只取 $t=T,\ C=D=1$。此时 $x+1\ge2kT$ 足以保证 (6)，得到
$$
 M_x\mid M_y,\quad x+1\ge2kT
 \quad\Longrightarrow\quad
 \big(M_x=M_y\iff M_{y+T}<M_{x+T}\big).                    \tag{8}
$$
因此平移能准确判别，但还需独立地证明检测处增长。若假想 $M_x=M_y$，必有 $f_y/f_x>1$；每个正平移只要 $f_{y+t}/f_{x+t}\ge f_y/f_x$ 就严格下降。由损耗单独保证增长的位置却都满足 $f_{y+t}/f_{x+t}\le1$。这两组位置不相交。单凭两种保证不能形成同点矛盾。

## 5. 阶段复盘

| 尝试 | 现在能保证的终止或排除 | 转回原题还缺什么 |
| --- | --- | --- |
| 首次覆盖 | 对固定 $x,k$，每个标号的搜索必停。(3) 给出每个指定余数类中无碰撞的无穷多早段 | 未证明其余早段首次覆盖严格超过。尤其须处理 $y<4(x+k),\ f_y>f_x$ |
| 以间距为单位寻找非增长 | (5) 是最终保证成立的精确判据。活跃间距在某个平移后确实能找到下降 | 严格超出的覆盖也会在足够远处下降 |
| 近处读取整数商 | (7) 在显式条件下可判定，(8) 只要一次比较 | 没有对所有真实覆盖证明该次比较必增长 |
| 允许改间距、重查外侧、保留公因数 | [回信 §§2–5](erdos677-inquiry.md) 给出定位的充要条件、保留构造、割线边界与重查公式 | 完整恢复公因数时仍可能停在假想同值。换间距时不保持首次性及绝对大小 |

在 §1 的相位上，令 $N_h=M_x/(kh)$。若 $\binom{y+k}{k}$ 是 $N_h$ 的倍数，必须独立迫使它至少为 $2N_h$。该断言只是剩余目标的另一种写法。下一步更有价值的是证明某个额外素数幂必然进入晚段，或将首次覆盖变成**同一间距、同一高度**下的严格冲突。学案提出的间距平方整除已被库内 [QuotientSquare](../LeanSmallProblems/Erdos677/QuotientSquare.lean) 覆盖。它在间距因子集中时有直接用途；在因子分散于所有行时，仍须使用超出逐行平方的信息。

## 6. 核验与来源

新增 12 个模块并接入 [All](../LeanSmallProblems/Erdos677/All.lean)。除本页第 1–4 节所列文件，另有 [ReturnTrace](../LeanSmallProblems/Erdos677/ReturnTrace.lean)、[ReturnLift](../LeanSmallProblems/Erdos677/ReturnLift.lean)、[ReturnPair](../LeanSmallProblems/Erdos677/ReturnPair.lean)、[ReturnReplay](../LeanSmallProblems/Erdos677/ReturnReplay.lean)、[ReturnMove](../LeanSmallProblems/Erdos677/ReturnMove.lean)，分别处理完整询问表、严格定位、有限范围保持、重查容量以及同时改变起点和间距。第 12 份的动态重查公式来自用户转交的学案，定位推广受第 17、20 份启发。查重与条件对照见[回信 §1](erdos677-inquiry.md)。没有以本地未查到重合为依据主张首创。

Lean 4.37.0-rc1。两批均独立运行 `lake build LeanSmallProblems.Erdos677.All` 通过。逐条 `#print axioms` 检查共 67 条新增定理或引理，依赖均包含于 `propext`、`Classical.choice`、`Quot.sound`。通过 lmcp 调用 Lean MCP 的 `lean_diagnostic_messages`，12 个新模块和统一入口全部返回完整、成功、无诊断。两批客户端在返回结果后的 Python 清理阶段均打印 `RuntimeError: Event loop is closed`。未调用枚举、来稿程序或未经核验的外部数值表。原题 [erdos_677](../LeanSmallProblems/Erdos677.lean#L64) 的第 66 行仍保留 `sorry`，新定理不依赖它。
