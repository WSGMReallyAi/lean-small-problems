# Erdős 677：用六个一维余弦和同时比较两段

## 结论和范围

记 $M(a,r)=\operatorname{lcm}(a+1,\ldots,a+r)$，$d=m-n$，所有起点为非负整数。以下对数均为自然对数。

**渐近结论（纸笔推导）。** 存在绝对常数 $c>0,K$，使得对所有 $k\ge K$、$d\ge k$ 和 $\ell\ge k$，若

$$
\min(n,d)\le U(k)=\left\lfloor\exp\left(c\frac{(\log k)^{3/2}}{\sqrt{\log\log k}}\right)\right\rfloor,
$$

则 $M(m,\ell)\nmid M(n,k)$。特别地，原问题的反例若沿 $k\to\infty$ 出现，左起点和间距必须**同时**超过这个界。对每个固定 $A>0$，该界最终超过 $k^A$，阈值可以依赖 $A$。对 $n,d$ 只限制较小者，另一变量和 $\ell$ 没有预设上界。

**核验边界。** [Erdos677/Sums.lean](../LeanSmallProblems/Erdos677/Sums.lean) 证明下文的有限不等式、大小归约和带显式输入的排除定理。第 3 节用经典素数定理、Suzuki 引理 7 和 Erdős–Turán 不等式验证这些输入，尚未形式化。等长相等的结论不需要 Erdős–Turán。未计算 $c,K$ 的显式值。这里没有排除所有固定长度的远距离重合，也没有解决第 677 题。

## 1. 从两个命中事件降到六个频率

取 $W=\{p\text{ 素数}:2k<p\le101k/50\}$，$N=|W|$，$H_a=\{p\in W:p\mid M(a,k)\}$，并记

$$
C(t)=\sum_{p\in W}\cos(2\pi t/p),\qquad s=m+n.
$$

由整除的素数幂提取引理，$p\in H_a$ 当且仅当 $(a\bmod p)+k\ge p$。令 $x=2\pi m/p$，$y=2\pi n/p$，$z=\sin x\sin y$。命中时相应正弦非正。未命中时，$r=a\bmod p<p-k\le 101p/200$，故相位约化到 $[0,\pi+1/25]$ 内，正弦至少为 $-1/25$。

两边同命中或同未命中时 $-1/25\le z\le1$，故 $8(z^2-z)\le1$。任意情形下 $8(z^2-z)\le16$。展开可得

$$
8(z^2-z)=2-2\cos(2x)-2\cos(2y)+\cos(2x-2y)+\cos(2x+2y)-4\cos(x-y)+4\cos(x+y).
$$

以 $D=|H_m\mathbin{\triangle} H_n|$ 表示分歧个数。把右边逐项求和，以 $N+16D$ 作上界，得到 Lean 定理 `six_sums`

$$
N\le 2C(2m)+2C(2n)-C(2d)-C(2s)+4C(d)-4C(s)+16D.
$$

因此如果上述六个和都满足 $28|C(t)|\le N$，则 $32D\ge N$（`many_witnesses`）。$N>0$ 时有素数只整除一边，排除等长相等。没有假设 $m/p,n/p$ 独立，频率重复也允许。这一点使 $m=2n$ 等有整数关系的情形无需另外处理。

若另有 $64|H_n|\le64|H_m|+N$，则 $128|H_m\setminus H_n|\ge N$（`many_right`），因为右边独有的个数为 $(D+|H_m|-|H_n|)/2$。下文分别把两个命中数夹在 $63N/128$ 和 $65N/128$ 之间，即可满足此条件。

## 2. 为什么只限制较小的变量就够了

设 $k>0, d\ge k,\ell\ge k$，反设 $M(m,\ell)\mid M(n,k)$，于是 $M(m,k)\mid M(n,k)$。记 $u\ge\min(n,d)$。若 $n\le u$，取 $(a,r)=(n,k)$。若 $d\le u$，取 $(a,r)=(d-k,2k-1)$。后一种选择可行，因为 $M(m,k)$ 中每个最高素数幂都在两段各整除一个数，所以它整除两数之差，差在 $[d-k+1,d+k-1]$ 中。两种情况下都有

$$
M(m,k)\mid M(a,r),\quad a+r\le u+k,\quad r\le 2k.
$$

用仓库已有的部分分式整除引理，得 $(m+1)^k\le (k-1)!M(a,r)\le k^k M(a,r)$。以区间乘积和 $\operatorname{lcm}(1,\dots,a+r)\le 4^{a+r}$ 分别作上界，得到 `two_bounds`

$$
m< k(u+k)^2,\qquad u\le bk\Longrightarrow m< k4^{b+1}.
$$

固定正整数 $b$。若 $\min(n,d)\le bk$，取 $u=bk$。此时只要每个 $k\le a<k4^{b+1}$ 的 $(a,a+k]$ 内都有素数，就能在右段找到超过左段末项的素数，矛盾。余下情形 $\min(n,d)>bk$，六个频率都在 $[bk,4k(u+k)^2]$。于是第 1 节的估计只需在一个实变量范围内一致成立。等长相等用 `exclude`，单向整除用 `exclude_dvd`。

## 3. 一维估计及其量词（纸笔）

令 $L=\log k$，$F=L^{3/2}/\sqrt{\log L}$，$e(v)=\exp(2\pi i v)$。下面证明存在绝对常数 $c>0$，对每个固定的 $H\ge1$ 和 $\eta>0$，可先选整数 $b\ge1$，再取足够大的 $k$，使得

$$
\left|\sum_{p\in W} e(Q/p)\right|\le \eta N
\qquad (bk\le Q\le 4Hk(U(k)+k)^2).
$$

**较高频率。** [Suzuki, arXiv:1811.02556v2](https://arxiv.org/pdf/1811.02556v2)，第 14 页引理 7、式 (26)，取 $A=8$。令 $P=2k$，$P'=101k/50$，于是 $P<P'\le2P$。引理要求

$$
\log P\ge B(\log Q)^{2/3}(\log\log Q)^{1/3}.
$$

取 $c$ 足够小使 $B(3c)^{2/3}2^{1/3}<1$。对上述固定 $H$，当 $k$ 足够大时，$\log Q\le 3cF$，$\log\log Q\le2\log L$，代入就得到引理条件。对 $Q\ge kL^{24}$，引理给出上界

$$
\ll \big(P(\log Q)^{-8}+P^{3/2}Q^{-1/2}\big)(\log Q)^5
\ll k(L^{-3}+L^{-12+15/2})=o(N).
$$

这里用到了素数定理给出的 $N\sim k/(50L)$，以及 $\log Q\ll L^{3/2}$。

**较低频率。** 对 $bk\le Q\le kL^{24}$，用经典素数定理的余项 $\pi(x)=\operatorname{Li}(x)+O(x/\log^{30}x)$ 作分部求和。由于 $e(Q/t)$ 在 $[P,P']$ 上总变差 $O(Q/k)$，得到

$$
\sum_{p\in W}e(Q/p)=\int_P^{P'}\frac{e(Q/t)}{\log t}\,dt+
O\left(\frac{k}{L^{30}}(1+Q/k)\right).
$$

利用 $\frac{d}{dt}e(Q/t)=-2\pi i Q e(Q/t)/t^2$ 积分分部，端点和积分项都是 $O(k^2/(QL))$，因为 $t^2/\log t$ 在这里单调。总和除以 $N$ 后至多 $O(1/b)+o(1)$，故可按 $\eta$ 选定 $b$。这个补段避免在 $Q$ 只略大于 $k$ 时误用 Suzuki 的第二项。

**接回有限判据。** 只排除相等时，取 $H=1,\eta=1/28$，取实部即可。要排除单向整除，先由 Erdős–Turán 不等式选固定 $H$ 和 $0<\eta\le1/28$，使其绝对常数乘以 $1/H+\eta\sum_{h\le H}1/h$ 小于 $1/512$。对任意 $bk\le a\le k(U+k)^2$，以上估计覆盖 $Q=ha$ 的每个 $1\le h\le H$。因此 $\{a/p\}$（$p\in W$）在任一半开区间的经验比例与区间长度之差小于 $1/512$。命中事件为 $\{a/p\}\ge1-k/p$，夹在两个固定事件之间

$$
\{a/p\}\in[51/101,1)\ \Longrightarrow\ p\in H_a\ \Longrightarrow\ \{a/p\}\in[1/2,1).
$$

从而 $63/128<50/101-1/512\le |H_a|/N\le1/2+1/512<65/128$。这里只用了一维分布，无需对两个起点同时作二维等分布假设。

最后，$b$ 已经固定，由素数定理 $N>0$，且对所有 $k\le a<4^{b+1}k$ 一致有 $\pi(a+k)-\pi(a)\sim k/\log k$。第 2 节的全部输入同时成立。取 $u=U(k)$ 完成证明。

## 4. 更大参数下，有限窗口能提供什么

取 $T=\prod_{p\in W}p$。固定 $k$，模 $T$ 独立指定两个起点时，窗口内所有命中事件完全相同的有序剩余类对所占比例**恰好**为

$$
\prod_{p\in W}\left((k/p)^2+(1-k/p)^2\right)\le (0.501)^N.
$$

因为模 $p$ 有 $k$ 个命中类，$p-k$ 个未命中类，中国剩余定理使各素数的计数相乘。只要求右边命中必使左边命中时，相应比例为 $\prod_{p\in W}(1-(k/p)(1-k/p))\le(0.751)^N$。这给出全周期内的必要条件计数，不是对实际碰撞数的下界。

同时，取 $n$ 和 $d$ 都为 $T$ 的任意大正倍数即可令所有 $C(t)=N$，两边都不命中。即使把观察范围扩到任意固定的有限素数集合，也能对每个素数取大于 $k$ 的幂，令两起点同时为所有这些幂的倍数。此时 $v_p(a+i)=v_p(i)$ 对 $1\le i\le k$ 成立，两段在指定集合上具有完全相同的最高赋值。它们没有被证明是碰撞。由此可见，不能直接把第 3 节的一致小和估计延伸到无上界的全部频率。下一步需把例外频率同实际的乘积等式或随起点变化的素因子联系起来。

## 5. 状态与来源复核（2026-12-20）

- [题目](https://www.erdosproblems.com/677)、[讨论](https://www.erdosproblems.com/forum/thread/677)以及 [teorth 数据库](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml) 中第 677 项均未查到完整解答。数据库状态为 `falsifiable`，并非已找到反例。[Julsgaard 预印本](https://doi.org/10.6084/m9.figshare.35163202) 声称完成长度 5 和 6，未复核其计算证书。
- [Danesh–Bianchetti](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf) 原文定理 19 覆盖相邻区间，定理 17 和 23 给出间距界，包括 $d\gg_\epsilon k^{3/2-\epsilon}$。本文推导不依赖这些定理。
- [Balasubramanian–Shorey–Waldschmidt (1989)](https://doi.org/10.1007/BF01952052) 第 5 节讨论两段乘积具有相同素因子集合。前面章节的逐项素因子相同条件强得多，不能直接用于本题。
- 本轮未找到以上六频判据和同范围渐近结论的直接先例，未进行全面查重或独立审稿，不主张首创。
