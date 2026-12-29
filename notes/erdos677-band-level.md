# Erdős 677　固定最高指数后，损耗到底能取哪些值

2026-12-29。接[共同起点](erdos677-band.md)与[固定间距的损耗判据](erdos677-shift.md)。为检验成对排除的能力，先要知道哪些比例真的符合小素数条件。用户要求把多种变量同时放回真实区间，以下为 Codex 推导与形式化。**本页任意指定最高指数与损耗，允许调整起点，不固定间距。**

## 1　定理

固定 $k\ge1$，$M_n$ 为 $(n,n+k]$ 中整数的最小公倍数，$f_n=\prod_{i=1}^k(n+i)/M_n$。对素数 $p$ 记
$$
 b=\lfloor\log_p k\rfloor,\quad s=v_p(k),\quad D=p^{b+1}-k,\qquad
 h_p(a)=
 \begin{cases}
  \lfloor\log_p D\rfloor-s,& a=b,\\
  b-s,& a>b.
 \end{cases}                                                     \tag{1}
$$
这里 $p^s\mid D$，故第一行非负。

**给定任意有限素数集、每个素数的目标最高指数 $a_p$ 和额外损耗指数 $w_p$，存在任意高的同一起点 $n$ 同时实现**
$$
 v_p(M_n)=a_p,\qquad v_p(f_n)=v_p(f_0)+w_p
$$
**当且仅当**对每个指定素数有 $a_p\ge b$ 且 $0\le w_p\le h_p(a_p)$。每个真实窗口的额外损耗指数均非负。条件也覆盖 $p=2$ 和 $p>k$。所有指定同时实现时，存在一整条等差数列。

[BandJoint.joint](../LeanSmallProblems/Erdos677/BandJoint.lean) 核验任意高度下界的双向判据，`lift` 给出每项的同余稳定性，联合构造复用 [ShiftGlue.lift](../LeanSmallProblems/Erdos677/ShiftGlue.lean)。这里的允许范围有明确公式，不需要预先知道任何晚段。

## 2　为何没有缺口

由 [Period.layers](../LeanSmallProblems/Erdos677/Period.lean) 的层计数，额外损耗为
$$
 W_b(n)=\sum_{e=1}^b [\,n\bmod p^e+k\bmod p^e\ge p^e\,].
$$
令 $W_t$ 只加到 $t$。除去 $p^e\mid k$ 的层，剩下 $r_t=\max(0,t-s)$ 层。在 $0\le n<p^t$ 内，$W_t(n)$ 恰好取遍 $0,\ldots,r_t$。

归纳从 $t$ 到 $t+1$。写 $q=p^{t+1},u=p^t$。若 $u+k\bmod q\le q$，沿用原来的 $n<u$ 就能让新层贡献零。若上限增加，取 $q-1$ 得到全部贡献。若 $u+k\bmod q>q$，则 $k\bmod q>q-u\ge u$。把原来的 $n$ 改为 $q-u+n$，低层全不变，新层一定贡献一。取 $n=0$ 补上零。这也给出取值算法。见 [BandDigit.fill](../LeanSmallProblems/Erdos677/BandDigit.lean)。

现在加入最高指数。

* 若 $a=b$，必须避开 $p^{b+1}$，即 $z=n\bmod p^{b+1}<D$。当 $D<p^e\le p^b$ 时，$k\bmod p^e=p^e-D$，故该层一定贡献零。其余层到 $t=\lfloor\log_p D\rfloor$ 为止，而 $0\le z<p^t$ 全部可用，正好得到第一行。
* 若 $a>b$，对任意 $z<p^b$，取 $n=p^a-p^b+z$。窗口含 $p^a$，右端小于 $2p^a\le p^{a+1}$。低层与 $z$ 完全相同，得到第二行。

以上分别由 [BandLevel.range、high_range、room_eq](../LeanSmallProblems/Erdos677/BandLevel.lean) 核验。两种情形所需信息都在 $n\bmod p^{a+1}$ 中，可用中国剩余定理同时实现。若还要求两窗口间距固定，新增的相位条件要另计。

## 3　回到任意早段

固定 $x$，取全部 $p\le k$，记
$$
 a_p=v_p(M_x),\qquad B_x=\prod_{p\le k}p^{h_p(a_p)},\qquad d_x=f_x/f_0 .
$$
大于 $k$ 的素数对损耗没有贡献。故 $d_x$ 是 $B_x$ 的正因子。保持小素数最高指数不变时，**所有真实损耗比**恰为
$$
 \{\,d/d_x:d\mid B_x\,\}.                                          \tag{2}
$$
每个比例都能在任意高的不交晚段实现。这个集合只规定小素数和损耗，不要求 $P(y)=P(x)d/d_x$。式 (2) 为逐素数 Lean 定理结合唯一分解的纸笔推论。

**任意高度的排除。** 若 $d_x=B_x$，任何 $y\ge x+k$ 都有 $M_y\ne M_x$。假如相等，小素数最高指数相同，上限使 $f_y\mid f_x$，但乘积严格增大要求 $f_y>f_x$，矛盾。[BandCap.exit](../LeanSmallProblems/Erdos677/BandCap.lean) 直接在逐素数形式上证明了此结论。相反若 $d_x<B_x$，取 $d=B_x$ 就能同时满足小素数最高指数不变、损耗严格增大、两段不交。因此**仅凭这三条要求能否排空**已有精确分界。

这确实强于只查绝对最大损耗 $f_x=(k-1)!$。无最高指数限制时 $B=\prod_{p\le k}p^{b-s}=L_k/k$，$f_0 B=(k-1)!$。取 $k=2^m-1$，$m\ge2$，要求全部 $a_p=b_p$。此时 $p=2$ 给出 $D=1$，局部上限比无条件上限少 $m-1$ 层。联合实现定理给出任意高的 $x$ 同时达到这组条件上限，此时 $f_x\le(k-1)!/2^{m-1}$，仍可排除所有晚段。这里比较的是两个判据的范围，其他已有方法可能也能处理这些早段。

反过来，若 $x\equiv0\bmod p^{b_p+1}$ 对每个 $p\le k$ 成立，则 $a_p=b_p,d_x=1$。任意 $k/2<p<k$ 的素数在 $k\ge5$ 时满足 $h_p(b_p)=1$，因为 $p\ge3$，$p<k<2p$ 且 $p^2-k\ge p$。因此严格大于一的合法损耗比至少有
$$
 2^{\,\#\{p:k/2<p<k,\ p\ {\rm prime}\}}-1
$$
个。按素数定理，该数量至少为 $\exp(c k/\log k)$，其中 $c>0$ 为绝对常数且 $k$ 充分大。[共同位置表](erdos677-band-model.md)允许把这些**实际可取**的比例全部放在同一个早段上测试。

## 4　闭合范围

给定最高指数，额外损耗的自由度由一个断点决定，即首次超过 $k$ 的素数幂是否必须避开窗口。只要越过这个断点，再增加最高指数不会多给任何低层自由度。所缺信息要从小素数最高指数与损耗之外获得。尤其不能将式 (2) 中每个比例各自有实现，替换为存在一个满足全表覆盖和乘积等式的晚段。
