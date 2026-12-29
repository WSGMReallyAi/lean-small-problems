# Erdős 677 · 同一对光滑区间能同时挡住哪些证明

2026-12-29。接[局部交数的停止性](erdos677-jet-obstruction.md) §6 的定理 E、[两式的本原差](erdos677-rough-test.md) §4.1 以及[方向恢复](erdos677-slope-meet.md)。本页为纸笔推导。只讨论明列的检验，不主张它们涵盖所有方法。

## 1　结论与适用范围

固定 $k\ge4$、精度参数 $q\ge1$、$\epsilon>0$ 和任意有限族非零整系数仿射式。令
$$
 P(z)=\prod_{i=1}^k(z+i),\quad M_z=\operatorname{lcm}_{1\le i\le k}(z+i),\quad
 f_z=P(z)/M_z,\quad G=\gcd(M_x,M_y),\quad U=M_y/G,\quad V=M_x/G .
$$
用 $q_{ij}$ 表示 $\gcd(x+i,y+j)$ 中素因子大于 $k$ 的部分，$Q=\prod_{i,j}q_{ij}$。令 $A\to\infty$，取定理 E 的 $w=\lfloor\sqrt A\rfloor$。可让**同一对**正整数 $x+k<y$ 满足以下结论。

* 保留定理 E 的逐格精度、指定仿射式的完整素数幂上界 $y^\epsilon$ 和实际损耗条件，且 $1<U/V=1+O(y^{-\beta})$，其中 $\beta>0$。对任意 $u,v$ 同时成立的跨度大小条件均通过，具体见 §2。
* 对每个目标格及每一种分割，[大素数判据 §4.1](erdos677-rough-test.md) 的本原差 $D'_{ij}$ 都超过 $q_{ij}(q_{ij}+2)$。故即使使用较宽松的正号阈值，也无法由任何一次这样的分割取得小而非零的本原差。
* 还可预先指定一组素数。设 $4b+1\le k$，$\mathcal P$ 为 $2k<p\le b(2b+1)$ 中不整除 $q$ 的任意素数集。每个 $p\in\mathcal P$ 均满足 $p\mid M_y,\ p\nmid M_x$，但 $p\mid D_r(x,y)$ 对所有 $p\nmid r$ 成立。这里 $D_r$ 是方向差的最小公倍数，和本原差 $D'_{ij}$ 是两个不同的量。

这些模型必有 $G<y^{1/4}$，而全表大小 $\mathcal S$ 要求 $G\ge k\binom{y+k}k$。所以本页只排除从所列局部条件直接推出小差存在或跨度矛盾的证明。没有否定加入真实 $\mathcal S$ 后的推论。这里先固定 $k$，阈值允许依赖 $k$。

## 2　无理比值使一次方向的统一上界全部落空

定理 E 以 $k/2<p_0<k$ 的奇素数和 $\rho=2p_0-k$ 起步。真实起点满足
$$
 \xi=(2p_0/\rho)^{1/k},\qquad y/x=\xi+O(y^{-\beta}),\qquad
 \log y\asymp A,\qquad \log q_{ij}=w+O(1).
$$
可以减小 $\beta$。因 $\nu_{p_0}(2p_0/\rho)=1$，对 $1\le m<k$ 都有 $\xi^m\notin\mathbb Q$。事实上若 $\xi^m$ 为有理数，则其 $k$ 次幂的 $p_0$ 赋值为 $m$，矛盾。

设 $H$ 是 $|u(x+i)-v(y+j)|$ 在所有格子上的任意统一上界。对任意固定 $C$，充分高时对**所有**正整数 $u,v$ 有 $H>C\log y$。否则由端点差 $(u+v)(k-1)\le2H$ 得 $u+v=O(\log y)$，再由一个格子得
$$
 |u-v\xi|\ll (\log y)(y^{-1}+y^{-\beta}).
$$
但非零整数 $\rho u^k-2p_0 v^k$ 的绝对值至少为一。分解 $u^k-(v\xi)^k$，得到 $|u-v\xi|\gg_k(\log y)^{1-k}$，矛盾。

因此可先取 $N=\lceil k\log_2(y+k)\rceil$，再对所有方向共用 $D=L_N$。充分高时 $N\le H$，故 $P(y)\le2^N\le D\mid L_H$，正好满足[整数倍稿](erdos677-integer-bands.md) §2 的同时通过条件。这个 $D$ 不等于实际的 $G$。

## 3　同一族上所有分割的差都过大

将目标格 $(i,j)$ 移到 $I\times J$。记
$$
 R=\prod_{\ell\notin I}(x+\ell),\quad S=\prod_{t\notin J}(y+t),\quad
 R_*=\prod_{\ell\notin I}(\ell-i),\quad S_*=\prod_{t\notin J}(t-j).
$$
沿用[已有的恒等式 (8)](erdos677-rough-test.md)，把两个导数项的绝对值约成互素正整数 $A',B'$，则
$$
 \lambda=\frac{A'}{B'}=\frac UV\left(\frac{S_*R}{R_*S}\right)^2,\qquad
 D'_{ij}=|A'-B'|.
$$

**实数部分。** 设补集大小分别为 $m,n$。当 $m\ne n$ 时，$\lambda$ 趋于零或无穷。当 $m=n\ge1$ 时，$\lambda\to (S_*/R_*)^2\xi^{-2m}\ne1$，否则 $\xi^m=|S_*/R_*|$ 将为有理数。由于 $i\in I,j\in J$，这里 $m<k$。对固定 $k$ 的所有非平凡分割和目标格，存在共同的 $c_k>0$，使
$$
 D'_{ij}=\sqrt{A'B'}\,|\sqrt\lambda-1/\sqrt\lambda|\ge c_k\sqrt{A'B'} .
$$

**整数部分。** 定理 E 的每个格 $(\ell,t)$ 都有专属素数 $p_{\ell t}>k$，在对应两项中恰有相同的赋值 $a_{\ell t}$，且 $w_{\ell t}=p_{\ell t}^{a_{\ell t}}\ge e^w$。它不出现在 $U,V$ 或偏移积中。若该行、列恰有一条在补集，则此素数在 $\lambda$ 中的赋值为 $\pm2a_{\ell t}$，所以 $w_{\ell t}^2\mid A'B'$。这些素数两两不同。

共有 $m(k-n)+n(k-m)$ 个这样的格。若 $m+n>0$，这个数至少为 $k$。一侧为零时直接可见，两侧均在 $[1,k-1]$ 时双仿射式在四角取最小值，最小为 $2k-2$。因此
$$
 D'_{ij}\ge c_k e^{kw}>q_{ij}(q_{ij}+2)
$$
对所有非平凡分割同时成立。两侧补集均为空时 $D'_{ij}=|U-V|>0$，由定理 E 的 $q\Omega^h\mid |U-V|$ 和 $\log\Omega=k^2w+O(1)$ 同样超过阈值。上述证明只计算构造中各格已有的互素部分，不要求真实碰撞。

## 4　同时保留逐素数的方向下界

复用[定理 E 的原构造](erdos677-jet-obstruction.md) §§6.1–6.4，保留其中的 $K,M,T$。所有指定素数 $p\in\mathcal P$ 都整除 $K$ 的阶乘因子，大于种子段的所有项，且不整除 $4qL_k$。只在这些地方把原本与种子一致的剩余类改为
$$
 x\equiv1,\qquad y+2b+1\equiv p\pmod {p^T}.
$$
这时 $p$ 在早段没有命中，在晚段有一次命中，且赋值为一。与 $p^T$ 处的种子相比，共同格上的赋值仍全部为零。每个 $p$ 都不整除 $q\Omega$。故不需要在此处提升等式或维持模 $p$ 的相等。原构造的其他模数完全保留，特别是
* 对 $\le k$ 的素数保持全部移位的赋值，因而损耗、偏移积的小素数部分及损耗比不变。
* 在 $4qL_k$ 的素因子及所有格的活跃素数处保留原精度。原来按 $K$ 选取的格因子仍模 $K$ 余一。故原定的符号和模 $q$ 条件不变。
* 排除额外共同因子的直线构造允许任意已选模 $M$ 代表，代表高度、斜率和随后同时光滑构造的估计不变。

这里使用了 $p\nmid q$。若让 $p\mid q$ 同时强迫 $p\mid M_y,\ p\nmid M_x$，则 $p\nmid U-V$，不能保留原精度。最后套用[方向恢复稿](erdos677-slope-meet.md) §4 的模 $p$ 结论。这证明多种限制是由同一对区间实现的。

## 5　对闭合路线的影响

[两方向恢复](erdos677-slope-meet.md) §2 说明全表大小能把方向个数压缩到两个，也能把方向误判压到少数。若 $M_x=M_y$，每个方向反而自动通过。要从这里推出原题，还需要对真实 $\mathcal S$ 输入独立证明至少有一侧出现缺失层。仅靠无理的损耗比极限、逐格精度和光滑性，不能保证某个分割给出小差。

下一项有明确判定目标的问题是，真实 $\mathcal S$ 是否强迫某个缺失层，或强迫分割同时满足较小的跨割乘积和足够接近一的导数比。二者都要在未代入 $U=V=1$ 时取得。若只从已有等式重新换算出 $|U-V|$，就没有增加排除依据。

本轮 Lean 核验覆盖 [IntegerSpan](../LeanSmallProblems/Erdos677/IntegerSpan.lean)、[SpanBarrier](../LeanSmallProblems/Erdos677/SpanBarrier.lean)、[SpanConic](../LeanSmallProblems/Erdos677/SpanConic.lean)、[SlopeCode](../LeanSmallProblems/Erdos677/SlopeCode.lean)、[SlopeMeet](../LeanSmallProblems/Erdos677/SlopeMeet.lean)、[SlopePair](../LeanSmallProblems/Erdos677/SlopePair.lean)、[SlopePrefix](../LeanSmallProblems/Erdos677/SlopePrefix.lean)、[SlopeMask](../LeanSmallProblems/Erdos677/SlopeMask.lean) 和 [SlopeReverse](../LeanSmallProblems/Erdos677/SlopeReverse.lean) 的 58 条定理与引理。专题入口 All 的 Lake 构建通过，Lean MCP 的 lean_diagnostic_messages 对以上模块和入口均返回完整空诊断。命令行包装器在返回后清理异步会话时报告事件循环已关闭。逐条 #print axioms 仅列出 propext、Classical.choice、Quot.sound。未新增枚举。原题入口的占位证明仍在。本页对定理 E 的扩展、全体分割及无理数估计未形式化。
