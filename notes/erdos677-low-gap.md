# Erdős 677 的全长度二次下界和双侧恢复

本页是纸笔推导，使用文献中的显式素数估计和已有的有限范围核验。没有在 Lean 中形式化解析估计，也未重新运行有限枚举。接[余因子区间筛](erdos677-cofactor-sieve.md)及[双侧平方界](erdos677-linked-scales.md)。

取整数 $k\ge1$，$n\ge0$，$m\ge n+k$，记 $M_z=\operatorname{lcm}(z+1,\ldots,z+k)$，$R=m/k$，$\lambda=\log R$，取自然对数。结论为

$$
 \boxed{ M_m\mid M_n\quad\Longrightarrow\quad
         m>k^2\max\{1,\lambda^2/100\}. }                            \tag{1}
$$

这给出对每个长度有效的界。此前方向筛的渐近常数 $2/27$ 更强，其显式版本则要求 $\lambda\ge32$，常数为 $1/128$。下面保留方向上两个区间的**实际交长**，使大相对高度的显式范围和已知素数间距范围接上。§4 推出碰撞必有 $n>k^2/5$，足以在所有既约方向恢复中心尺度。仍未排除恢复出的唯一候选。

## 1. 素数覆盖和剩余范围

反设 $M_m\mid M_n$ 且 (1) 中的严格不等式失败。若 $(m,m+k]$ 内有一个素数幂，它就大于 $n+k$，不能整除 $M_n$，故已矛盾。$m=1$ 时右段有 $2$，下设 $m\ge2$。

先处理 $\lambda\le10$，此时 $m\le k^2$。若 $m<2^{64}$，取不超过 $m$ 的最大素数 $p_0$。由 [Visser，Strong version of Andrica’s conjecture，§2](https://arxiv.org/abs/1812.02762)，对 $p_0<2^{64}$ 且 $p_0\notin\{3,7,13,23,31,113\}$，下一素数 $p_1$ 满足

$$
 p_1-p_0<\sqrt{p_0}+1/4\le k+1/4.
$$

整数差至多 $k$，故 $p_1\in(m,m+k]$。文献列出的六个例外也有直接的素数幂见证。按上述顺序，在 $p_0$ 与下一素数 $5,11,17,29,37,127$ 之间分别插入 $4,8,16,25,32,121$，两段间距都至多 $\lceil\sqrt{p_0}\rceil\le k$。因此位于 $m$ 右侧的第一个见证必在区间内。该文的有限范围核验依赖已计算的最大素数间距记录，未使用无限范围的 Andrica 猜想。

若 $m\ge2^{64}$，由 [Dusart，Estimates of some functions over primes without R.H.，命题 6.8](https://arxiv.org/abs/1002.0442)，对 $x>396738$，在 $x$ 与 $x+x/(25\log^2x)$ 之间存在素数。故 $R>25\log^2m>48000>e^{10}$，也与 $\lambda\le10$ 矛盾。

只剩 $\lambda>10$。此时反设给出

$$
 R=e^\lambda>22000,\qquad m\le k^2\lambda^2/100,\qquad
 k\ge 100e^\lambda/\lambda^2>22000 .                              \tag{2}
$$

最后一步因 $e^\lambda/\lambda^2$ 在 $\lambda>2$ 时递增。这一部分不再假定 $m\ge2^{64}$。

## 2. 按方向交长计费

令 $h=\lceil 0.4k\lambda\rceil$，$U=(m+k)/h$。对互素正整数 $u>v$，记

$$
 a=\max\{h,\lfloor m/u\rfloor,\lfloor n/v\rfloor\},\qquad
 b=\min\{\lfloor(m+k)/u\rfloor,\lfloor(n+k)/v\rfloor\}.
$$

以 $\mathcal D$ 表示所有 $a<b$ 的这样的方向。以下和式在 $\mathcal D$ 上取，写 $r=b-a$，$W=\sum r$，$B=\sum b$。若 $M_m\mid M_n$，则

$$
 M_m\ \mid\ L_h\prod\binom b r,\qquad L_h=\operatorname{lcm}(1,\ldots,h).       \tag{3}
$$

见[方向筛 §1](erdos677-cofactor-sieve.md)或 [DirectionSieve](../LeanSmallProblems/Erdos677/DirectionSieve.lean)。的确，右段中任何素数幂都有左段承载项。若其大于 $h$，则将两个承载项除以它们的最大公因数后得到 $\mathcal D$ 中一对，该最大公因数在 $(a,b]$。每个方向的区间最小公倍数整除 $L_r\binom b r$，而 $r\le k\le h$。这使 $L_h$ 只需计入一次。

由 $u\le U$ 及 [DirectionHeight.direction](../LeanSmallProblems/Erdos677/DirectionHeight.lean)，每个实际方向还满足

$$
 m+1\le (k-1)4^{u+v+\mathbf 1_{v=1}},\qquad u\ge5 .
$$

这里方向确由 $x=ud,y=vd$ 两个区间成员给出，任选 $a<d\le b$ 即可。若 $u\le4$，指数至多 $7$，与 (2) 矛盾。

令 $\theta=v/u$。任意实区间 $I$ 中的方向都满足

$$
 \sum_{\theta\in I}\frac1u\le\frac15+U|I|,\qquad
 \#\{\theta\in I\}\le1+U^2|I| .                                  \tag{4}
$$

事实上，按 $\theta$ 从小到大排序，相邻两项之差至少 $1/(u_i u_{i-1})$，这既不小于 $1/(Uu_i)$，也不小于 $1/U^2$。首项单独估计。所有实际方向落在 $[n/(m+k),(n+k)/m]$ 中，宽度至多 $2k/m$。因此

$$
 \frac B{m+k}\le\sum\frac1u\le\frac15+\frac{2U}R,\qquad
 \frac{\#\mathcal D}k\le\frac1k+\frac{2U^2}m .                     \tag{5}
$$

关键是估计 $W$ 时无需对这个全宽度用同样的权重。置

$$
 f(\theta)=\frac1k\operatorname{len}
 \{x\in(m,m+k]: n<\theta x\le n+k\},\qquad 0<\theta<1 .
$$

则 $0\le f\le1$，且 $r\le1+k f(\theta)/u$。对 $0<s\le1$，$f(\theta)\ge s$ 的集合是区间。因为两个待交区间本身均长至少 $sk$，交长至少 $sk$ 恰需

$$
 \frac{n}{m+k-sk}\le\theta\le\frac{n+k}{m+sk}.
$$

固定 $x$ 后，可行 $\theta$ 的区间长为 $k/x$，这里 $n+k\le m$。交换两次积分可得

$$
 \int_0^1 f(\theta)\,d\theta=\log(1+1/R).
$$

将 (4) 对上述各层区间积分，便有

$$
 \boxed{\frac Wk\le
 \frac15+U\log(1+1/R)+\frac1k+\frac{2U^2}m .}                      \tag{6}
$$

这一估计对其他 $h\ge k$ 同样可用，只需相应更换 $U$。若不用 (2)，可将 $1/5$ 换为任何已知的 $1/u$ 上界，特别是 $1/2$。

## 3. 质量矛盾

由 (2) 及 $U\le (R+1)/(0.4\lambda)$，

$$
 U\log(1+1/R)\le(1+1/R)/4,\qquad
 \frac{2U^2}m\le\frac{2m}{0.16k^2\lambda^2}(1+1/R)^2\le(1+1/R)^2/8 .
$$

因此 (5)、(6) 给出

$$
 W/k<0.58,\qquad B/(kR)\le (1+1/R)(1/5+2U/R)<0.72 .
$$

同一篇 Dusart 论文的命题 5.1 给出 $\vartheta(h)<(1+1/36260)h$，其中 $\vartheta$ 只计素数。每个不超过 $\sqrt h$ 的素数在更高幂层合计至多贡献 $\log h$，其余素数没有更高幂层。于是

$$
 \log L_h\le\vartheta(h)+\sqrt h\log h<1.05 h,
$$

因为 $h>88000$ 且 $\log h/\sqrt h$ 在该范围递减。对每段只取二项式展开中的第 $r$ 项，得 $\binom b r R^{-r}\le(1+1/R)^b$。由 (3)，

$$
 \frac{\log M_m}k
 \le\frac{\log L_h}k+\frac Wk\log R+\frac B{kR}
 <1.05(0.4\lambda+1/k)+0.58\lambda+0.72=\lambda+0.72+1.05/k .
$$

另一方面，$\prod_{i=1}^k(m+i)\mid(k-1)!M_m$，且 $\log((k-1)!)\le\int_1^k\log x\,dx$，故

$$
 \frac{\log M_m}k\ge\log R+1-1/k .
$$

因 $k>22000$，两式矛盾。至此 (1) 得证。

## 4. 左端点和所有方向上的恢复

仍只设 $M_m\mid M_n$，中心约为最简比 $p:q$，$pg=2m+k+1$，$qg=2n+k+1$。由 [RatioGap.center_le_four](../LeanSmallProblems/Erdos677/RatioGap.lean)，$p\le4q$，故

$$
 4(2n+k+1)\ge2m+k+1>2k^2+k+1,\qquad
 n>\frac{k^2}4-\frac{3(k+1)}8 .
$$

对 $k\ge9$ 右侧超过 $k^2/5$。对 $k\le8$，本题要求的相等情形在 $n\le k^2/5$ 时已由本库 [erdos_677_k_le_30_n_le_100](../LeanSmallProblems/Erdos677.lean) 排除。故任意碰撞都满足该左端点界。特别地 $n<k^2/(12q)$ 在任何正整数分母都不可能。

假设 $k\ge3$ 且有碰撞。取 $b=\texttt{first}(p,q,k,A,B)$，其中 $A:B$ 是真实损耗系数之比。令
$a=\max(\lfloor k/q\rfloor+1,\lfloor\sqrt{\max(b-1,0)}\rfloor+1)$。
[双侧平方界末段](erdos677-linked-scales.md)已经证明，若
$6q^2a<(k-1)(k-2)$，则 $n<k^2/(12q)$，故本页排除了整个缺口。其余情形可直接应用 [scaleBand.read](../LeanSmallProblems/Erdos677/RayScaleBand.lean)。也可直接由 (1) 使用 [scale_read_of_height](../LeanSmallProblems/Erdos677/RayBandHeight.lean)，该 Lean 定理在同一既约方向上只需 $k^2\le3m$。因此固定 $k,A,B,p,q$ 后，若有碰撞，其 $g$ 必等于该文件的 $\texttt{readScale}(p,q,k,b)$。这里没有限定模数整除 $p\pm q$，也不要求 $k\le6q$。

所得结果只约束实际碰撞。若考察放宽的尺度族，固定 $\gcd(p,q)=1$、$q<p\le4q$，可在原有双侧界和奇偶条件上加入 $2m>2k^2$（等价于 $pg>2k^2+k+1$）后再谈唯一性。这时任一较小合法尺度 $u$ 都有 $6q^2u>(k-1)(k-2)$，由 $\texttt{scaleBand.no_larger}$ 立即得到唯一性。未加高度限制的全部放宽候选不在该推论范围内。唯一候选仍须验证真实系数和乘积等式。原猜想未解决。
