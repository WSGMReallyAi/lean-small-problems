# 边缘预算变化时的两项量子损失

[绝对距离稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/12febdf3a2ffcbcbdab52a982875498937ac8fc0/notes/chsh-sign-size.md)把最差保留比例取等时的绝对 TV 化成两组的联合概率约束。[量子稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/45c995841c5eff3f8216110830985279e1ad1fd3/notes/chsh-sign-quantum.md)在固定正边缘预算下得到精确首项。本文令预算随字母数一起改变。

## 01　统一公式

伙伴两个输入各有 $2,m$ 个答案，$m\ge4$，两组大小 $p=\lceil m/2\rceil$，$q=\lfloor m/2\rfloor$。Alice 输出固定，允许共享随机性，无附加测试。$D(\tau)$ 是两情境 TV 预算之和为 $2D(\tau)$、第一输入边缘预算为 $2\tau D(\tau)$ 的最小距离，精确定义见绝对距离稿第 2 页。

固定 $D_m(\tau)/D(\tau)$ 达到最小值。对这些取等表，原始距离的量子上确界记作 $D_{\mathrm Q}$，无信号最大值记作 $D_{\mathrm{NS}}$。写
$$u_* = 1-D_{\mathrm Q}/D_{\mathrm{NS}},\qquad
 d_0=\frac{1+\tau}{2\tau p}.$$
**定理。** 对所有 $m\to\infty$、$0<\tau\le1$、$\tau p\to\infty$ 的序列，
$$\boxed{\frac{u_*}{d_0^2+2d_0/\sqrt p}\ \longrightarrow\ 1.}$$
有限维、空间张量积和交换算子模型分别成立。两项给一个总等价式。在其中一项更小时，不声称余项小于该较小项。第 5 页给构造。

## 02　有限规模下界

沿用
$$a=2(1+\tau),\quad b=2(1-\tau),\quad
 h_r=ra+b,\qquad l_r=a+(r-2)(a-b).$$
本篇先假定两组均有 $r l_r\ge h_r$，对所考虑的序列最终总会如此。令
$$H=h_p+h_q,\quad N=p l_p+q l_q,\quad d=H/N.$$
对单张取等表令 $s=D_m(\tau)/2,\ u=1-Ns$，所以 $u_*$ 是 $u$ 的下确界。用 $x_+=\max(x,0)$，定义
$$B=2d+4u,\qquad
 W=\left[(d(1-u)-\sqrt{5uB})_+^2-3u(u+B)\right]_+.$$
则
$$\boxed{u\ \ge\ W+2\sqrt{W/(p-1)}.}\qquad (1)$$
这一不等式只用到绝对距离稿中合并后的三个总量条件。设 $U,L$ 是本组符号点击率之和、正确字母漏报率之和，$J$ 是中心答错字母组的概率，$V$ 是同组其他字母点击概率之和。$Y$ 是正号投影，$P_0$ 是第二输入落在第一组的投影。$C$ 是旁观者的中心回答第一组的投影。态为单位向量 $\psi$，$F=Y+P_0-I$。三个条件为
$$\langle(2C-I)\psi,F\psi\rangle=U+L+d(1-u),$$
$$U+L+J\le u,\qquad V\le(p-1)(u-U-L).$$
实化后所有内积取实部。一般测量的投影扩张同量子稿第 3 页。接下来不需要不同旁观测量之间的任何交换关系。

## 03　保留误点击总量的分母

沿用量子稿，设 $c=\|F\psi\|^2$。对组 $G$ 写 $Y_G$ 为本组符号投影，$P_G$ 为该组字母投影之和。对 $i\in G$，令
$$x_i=P_i\psi,\qquad y_i=M_i P_G\psi,\qquad
 Z=\sum_i\|Y_G x_i\|^2.$$
此处求和下标 $i$ 自带所在组，$M_i$ 是第 $i$ 行的点击投影。量子稿第 8 页的分解给出
$$c\le\sqrt{UZ}+\sqrt{Lc}.$$
有 $\sum_i\|x_i\|^2=1,\ \sum_i\|y_i\|^2=1-L+V$。考虑 $B'=\sum_i\langle (I-Y_G)x_i,y_i\rangle$。柯西不等式给出
$$(B')^2\le (1-Z)(1+V).$$

另一方面 $\sum_i\langle x_i,y_i\rangle=1-L$。令 $e_i'=(I-M_i)x_i$。因为 $M_i$ 与 $Y_G$ 交换，且 $e_i'$ 属于 $P_i$ 像空间，
$$B'=1-L-c+\sum_i\langle e_i',P_iY_GP_G\psi\rangle.$$
这里用到了 $\sum_G\|Y_G P_G\psi\|^2=c$。末项的两组向量平方和分别为 $L$ 及至多 $c$，故 $2B'\ge2-3(L+c)$。以 $(B')^2\ge2B'-1$ 合并得到
$$\boxed{Z(1+V)\le V+3(L+c).}\qquad (2)$$
这个证明对任意大小的 $V$ 有效。若提前用 $1+V\ge1$ 消去分母，会丢掉第 1 页的平方项。

## 04　从测量到有限下界，再到极限

将中心投影 $C$ 改为 $P_0$ 时，第 2 页左边成为 $c$。两者之差为 $2t$，$t=\langle(C-P_0)\psi,F\psi\rangle$，$t^2\le Jc$。于是
$$c\le U+L+d+2\sqrt{Jc}\le U+L+d+c/2+2J,$$
即 $c\le B$。反过来，第 3 页给出
$$d(1-u)\le\sqrt{UZ}+\sqrt{Lc}+2\sqrt{Jc}
 \le\sqrt{UZ}+\sqrt{5uB}.$$
平方后用 (2)，得 $W(1+V)\le UV$。若 $V=0$ 则 $W=0$。否则
$$u\ge U+\frac{V}{p-1}\ge
 W+\frac{W}{V}+\frac{V}{p-1}\ge W+2\sqrt{\frac{W}{p-1}}.$$
这就证明了 (1)。

**极限下界。** 在定理范围内 $d\sim d_0\to0$。若结论的下界失效，就有一条取等表序列使得 $u/(d^2+2d/\sqrt p)$ 保持在某个严格小于一的数以下。这时 $u=o(d)$，$B=O(d)$，从而
$$\sqrt{5uB}=o(d),\quad 3u(u+B)=o(d^2),\qquad W\sim d^2.$$
代回 (1) 即得矛盾。对下确界可在每个规模选距下确界 $o(d^2+2d/\sqrt p)$ 的表，故无需假定有量子最大值。

**形式化入口。** Lean 的 SharedSignPVM、SharedSignCoherence、SharedSignScale 从两组实内积空间投影、单位态和第 2 页三条件证明 (2) 与 (1)，入口为 Pair.dephasing 和 Pair.two_scale_loss。一般表到这些前提的归约、极限与构造另需纸笔证明。

## 05　改用接近满秩时也可行的投影

对 $r=p,q$ 写 $d_r=h_r/(r l_r)\sim d$。令 $k$ 取最接近下式的整数，$g=k/r$，
$$r\,\frac{d_r\sqrt r}{1+d_r\sqrt r}.$$
它和它距 $r$ 的距离都趋于无穷，故 $g/(1-g)\sim d_r\sqrt r$。特别地 $d_r/g\to0$。量子稿第 9–10 页的构造仅需 $k<r-1,\ 4d_r<g$ 即能选到
$$0<t\le\frac g2(1-\sqrt{1-4d_r/g}),\quad
 t-t^2/g=d_r(1-\omega_r),$$
$$\omega_r=\frac{t^2}{g}
 +\frac{(t-g)^2}{(r-1)g(1-g)}.$$
由 $t=O(d_r)$ 得 $t/g=o(1)$，于是第二项与 $d_r/\sqrt r$ 等价。第一项为 $o(1)$，从而 $t\sim d_r$。再代入第一项可知
$$\frac{t^2}{g}\sim d_r^2+d_r/\sqrt r,\qquad
 \omega_r\sim d_r^2+2d_r/\sqrt r.$$

按量子稿以两组大小 $r l_r/(1-\omega_r)$ 为相对权重混合。每一组内取恒对角的秩 $k$ 投影，通过其两块谱构造态。每一张有限表都满足全部取等概率条件。总 $u$ 是两个 $\omega_r$ 的加权平均，故同时达到第 1 页公式的首项。这里选秩的比值 $g/(1-g)$ 可趋于零、常数或无穷。

**三种读法。** $\tau\sqrt p\to\infty$ 时恢复量子稿。若 $\tau\sqrt p\to c_0\in(0,\infty)$，则 $p u_*\to1/(4c_0^2)+1/c_0$。若 $\tau\sqrt p\to0$ 但 $\tau p\to\infty$，则 $u_*\sim1/(4\tau^2 p^2)$。$\tau p$ 有界还需单独分析。
