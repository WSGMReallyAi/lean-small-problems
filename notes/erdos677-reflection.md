# Erdős 677 的固定间距、反射根与严格递降

2026-12-28。接[固定平移与单位数位](erdos677-shift.md)。本页的主线是把任意模数的检验和正整数起点放在同一个方程里比较。另见[局部根的高度与例外间距](erdos677-local-roots.md)及[任意形状的重数层与联合实现](erdos677-layers.md)。原题仍未解。

用 $k\ge1,\ n\ge0,\ d\ge k$，写
$$
 P(T)=\prod_{i=1}^k(T+i),\quad P_n=P(n),\quad M_n=\operatorname{lcm}(n+1,\ldots,n+k),
 \quad f_n=P_n/M_n,\quad L_j=\operatorname{lcm}(1,\ldots,j),\quad L_0=1 .
$$
损耗 $f_n$ 的一个周期是 $L=L_{k-1}$。已知 $M_{n+d}=M_n$ 等价于
$$
 A P_{n+d}=B P_n,\qquad B/A=f_{n+d}/f_n ,
$$
其中 $A,B$ 可取既约的正整数。碰撞时必有 $A<B$。本文说“固定比值”均要求损耗比也取该值，除非明确只讨论乘积。主结果有三个不同量词。

* 每个模数各有解时，可以先固定同一个周期类、同一对损耗。对 $\mathbb Z$ 中的负反射位置，能否在该位置通过所有模数有准确判据。
* 任意长度 $k\ge3$、间距 $d\ge k^2$，若一个正向反例和一个负反射位置共享损耗比且该反射位置通过全部模数，必有右起点小于 $k^2$ 的更小间距反例。接入已有纸笔下界，可完全排除这种共享。更远时 Lean 直接排除，见 §4。§9 进一步去掉参考段的损耗匹配要求。
* 这种共享不会自动发生。存在无穷多个长度，每个长度固定一个间距和一个比值，同一个负反射位置通过全部有限检验，而任何非负起点都不能给出该比值的乘积等式。这里的有限检验包括任意精度乘积同余、两侧最小公倍数同余、任意预选有限素数上的全部镜像行和精确损耗。没有排除同一长度间距上的其他比值。

## 1. 先固定一个周期类

记正向检验为
$$
 (\forall q\ge1)(\exists n\ge0)\quad f_{n+d}>f_n,\quad M_{n+d}\equiv M_n\pmod q .
$$
[ShiftCompact](../LeanSmallProblems/Erdos677/ShiftCompact.lean) 证明它等价于
$$
 (\exists a\in[0,L))\quad f_{a+d}>f_a,\qquad
 (\forall q\ge1)(\exists n\ge0)\quad n\equiv a\bmod L,\quad
 f_a P_{n+d}\equiv f_{a+d}P_n\bmod q .                                      \tag{1}
$$
若每类各有失败模数，取它们的积就同时失败。这个有限集引理只用通过大模数能推出通过其因数。反向在 (1) 中换用 $q f_a f_{a+d}$，先用周期固定损耗，再约去两个因子。见证可以沿周期和模数的公倍数任意上移。没有交换无穷个起点与模数的量词。真实碰撞必通过此检验。

## 2. 一个反射位置通过全部模数的充要条件

固定 $a,b\ge0$，令
$$
 d=a+b+k+1,\qquad n_0=-a-k-1,\qquad n_0+d=b .
$$
这里 $a,b$ 表示两个参考起点，允许参考段重叠。下列等价性已由 [ShiftShadow](../LeanSmallProblems/Erdos677/ShiftShadow.lean) 和 [ShiftAnchor](../LeanSmallProblems/Erdos677/ShiftAnchor.lean) 核验。
$$
 \begin{split}
 &(\forall q\ge1)(\forall H)(\exists j\ge H)\quad
 j\equiv n_0\pmod q,\quad M_j\equiv M_{j+d}\pmod q\\
 &\hspace{35mm}\Longleftrightarrow\quad k\ \text{为偶数且}\ M_a=M_b .
 \end{split}                                                               \tag{2}
$$

取 $j>a$，$j\equiv n_0\bmod L_k f_a f_b q$。位置反序及周期给出 $f_j=f_a,\ f_{j+d}=f_b$。逐项相乘，第一段带符号 $(-1)^k$，约掉损耗得
$$
 M_j\equiv(-1)^kM_a,\qquad M_{j+d}\equiv M_b\pmod q.
$$
故左边强迫固定整数 $(-1)^kM_a-M_b$ 被所有正整数整除。反向取该等差数列中足够高的一项。进一步用 $M_a q$ 代替 $q$，两侧最小公倍数都同余于 $M_a\bmod M_a q$，所以对每个 $p\mid q$ 两侧的精确指数都等于 $v_p(M_a)$，全部镜像行在这些素数上无缺额。要读更多单位数位可预先把模数放大。所有读数在同一个 $j$ 上取得。

定义 $\operatorname{linked}(a,k,d,n)$ 为 (2) 左式再要求每次见证满足 $f_{j+d} f_n=f_j f_{n+d}$。[ShiftDescent.link_iff](../LeanSmallProblems/Erdos677/ShiftDescent.lean) 把它准确化为 (2) 右式再加
$$
 f_b f_n=f_a f_{n+d}.                                                        \tag{3}
$$
固定模数 $L_k f_a f_b$ 读一次即可恢复这条附加等式。若 $n$ 是真碰撞，(2)(3) 给出
$$
 P_{n+d}P_a=P_nP_b .                                                        \tag{4}
$$
在正向乘积方程中，所有负整数根都落在这种一负一非负的位置类型。若有一段含零，另一段不含零，乘积不可能相等。若两段都严格负，后段乘积的绝对值更小。这个分类只给位置类型，单是负整数根不保证真实损耗匹配。

## 3. 乘积平衡点的严格间隔

[ShiftMean](../LeanSmallProblems/Erdos677/ShiftMean.lean) 和 [ShiftChord](../LeanSmallProblems/Erdos677/ShiftChord.lean) 只用有限实数族。令 $u_i\in[0,T]$ 不全相同，均值 $\mu$，$A_i,B_i>0$，且
$$
 \prod A_i=\prod B_i,\qquad A_i-B_i=C(W-u_i),\qquad C>0.
$$
若 $B_i=B(u_i)$，$B$ 在区间上正且严格递减，则 $W>\mu$。事实上由 $\log x\le x-1$ 得到
$$
 \sum_i (W-u_i)/B_i\ge0,\qquad \sum_i (u_i-W)/A_i\ge0.
$$
若 $W\le\mu$，第一式左边至多为 $\sum_i(\mu-u_i)/B_i$，逐项与 $(\mu-u_i)/B(\mu)$ 比较，非均值项严格小，后者总和为零。

上界只要求 $A_i\le U,\ TU\le(T+R)A_i$，$T,U>0$。任取 $0\le w\le\min(W,T)$，用
$T(u_i-w)=(T-w)u_i-w(T-u_i)$ 的两项分别套用分母界，得
$$
 \frac{u_i-W}{A_i}\le
 \frac{(T+R)(T-w)u_i-Tw(T-u_i)}{T^2 U},
 \qquad T^2(w-\mu)\le R\mu(T-w).                                           \tag{5}
$$
右式只须将左式相加。正有限测度、$\int\log(A/B)=0$、上述各项可积、$u$ 几乎处处有界且方差非零时同证，用概率归一化后的积分取代平均。这个连续版本是纸笔推论。

对 $A_i=(x-u_i)(y-u_i)$，若 $T\ge9,\ x-T\ge4T^2,\ 4(y-T)\ge T^2$，则可取 $U=xy,\ R=5$。事实上
$$
 \frac{xy}{(x-T)(y-T)}\le(1+1/(4T))(1+4/T)\le1+5/T.
$$
取 $\mu=(T-1)/3$。若 $3W\ge T+3$，在 (5) 中取 $w=(T+3)/3$，左边为 $4T^2/3$，右边至多 $5T^2/4$。故
$$
 T-1<3W<T+3 .                                                               \tag{6}
$$
先得到的对称版本用 $x,y\ge4T^2$，可把右端换成 $T$。见 [ShiftSquares](../LeanSmallProblems/Erdos677/ShiftSquares.lean)。不对称版本给出的间隔稍宽，但能与已有的中心比上界直接连接。

## 4. 接回原题并消去共享反射位置的一整支

令 $T=k^2,\ X=2n+d+k+1,\ h=b-a$，取 $u_i=(2i-k-1)^2,\ 1\le i\le k$。当 $k\ge3$ 时这些偏移不恒定，均值恰为 $(T-1)/3$。由反向配对
$$
 \prod_i ((2n+k+1)^2-u_i)=4^kP_n^2 .
$$
因此 (4) 使下面两族乘积相等。
$$
 A(u)=((X+d)^2-u)((d-h)^2-u),\qquad
 B(u)=((X-d)^2-u)((d+h)^2-u).
$$
它们均为正且递减，并有恒等式
$$
 A(u)-B(u)=4d(X-h)(d^2-hX-u).
$$
故 $W=d^2-hX$ 是整数。若 $d\ge k^2$ 且 $4(2a+k+1)\ge2k^2+k+1$，则 $X+d\ge2k^2+k+1,\ d-h=2a+k+1$。平方后满足 §3 的两个界。式 (6) 却使整数 $3W-k^2+1$ 只能为 $1,2,3$。代入 $d=a+b+k+1$ 得
$$
 3W-k^2+1=2\{k^2+3k+2+3a(d+k+1)-3(b-a)n\}.
$$
只剩 $2$，这会要求 $k^2\equiv2\bmod3$，矛盾。这里排除的是 (4) 本身，无需损耗假设。

[ShiftBarrier.reduce](../LeanSmallProblems/Erdos677/ShiftBarrier.lean) 证明，若 $k\ge3,\ d\ge k^2$，真实碰撞与上述反射位置满足链接，则必有
$$
 4(2a+k+1)<2k^2+k+1,\qquad
 a+k\le b<k^2,\qquad M_b=M_a,\qquad 8d<5(2k^2+k+1).                       \tag{7}
$$
第一式已证，结合 $d=a+b+k+1\ge k^2$ 得 $a+k\le b$。于是 [RatioGap.center_le_four](../LeanSmallProblems/Erdos677/RatioGap.lean) 给出 $2b+k+1\le4(2a+k+1)$，即得其余各式。新间距 $b-a<d$。由此得到三种闭合方式。

1. 只用 Lean，即可在 $8d\ge5(2k^2+k+1)$ 时直接排除。若取最小间距反例，$d\ge k^2$ 也已足够。
2. 接入[低处整除排除](erdos677-low-gap.md)的全长度纸笔结果 $M_b\mid M_a,\ b\ge a+k\Rightarrow b>k^2$，则 $d\ge k^2$ 时无须最小性。外部素数估计和既有有限核验没有在本轮形式化。
3. 接入[六个余弦和](erdos677-sums.md)的纸笔渐近结论，充分大 $k$ 的任何反例都有 $d>k^2$。故沿 $k\to\infty$ 的反例不可能与这样的负反射位置共享损耗比。没有给出该渐近结论的显式起始长度。

严格递降有明确的入口条件。不能令任意反例自动获得 (2)(3)，也没有证明减小间距后还能再次反射。式 (7) 已将有入口的那一支直接送到已知低处排除区，避免了第二次入口问题。

## 5. 不假设有反射位置的全高度分子障碍

[ShiftGap](../LeanSmallProblems/Erdos677/ShiftGap.lean) 和 [ShiftRoot](../LeanSmallProblems/Erdos677/ShiftRoot.lean) 证明，对 $k\ge3,\ d>0,\ 0\le A<B$，若 $A P_{n+d}=B P_n$，令
$$
 \frac{c}{e}=\frac{d(B-A)}{k(B+A)},\qquad c,e\in\mathbb Z_{>0},
 \qquad\text{则}\qquad d<2c^2 k^2.                                        \tag{8}
$$
最简分子给出最强版本。$c$ 依赖 $d,A,B$，不能把 (8) 当成仅由 $k$ 决定的间距上界。

反设 $d\ge2c^2 k^2$，记 $K=k^2-1,\ X=2n+d+k+1$。用[已有末项为零的递推](../LeanSmallProblems/Erdos677/Joint.lean)，把前三个余项乘以 $c/(B-A)$，依次得到整数
$$
 w=e d^2-cX,\quad y=cK(d^2-1)-3Xw,\quad z=(K-3)(d^2-4)w-5Xy .
$$
逆推正性给出 $w,y>0,\ z\ge0$ 和 $7Xz\le(K-8)(d^2-9)y$，$k=3$ 时 $z=0$。由 $3Xw<cK(d^2-1)$ 及 $X>d>2c^2 K$ 得 $2w<d^2$。故
$$
 e d^2<2cX,\qquad X>2e c^3K^2,\qquad w<c^2K,
 \qquad 5e y<2cKw,\quad 7e z\le2cKy .
$$
把第一式代入后两项的关系可得
$$
 X(c^2K-3ew)=e y+cK(e-w).
$$
右边严格介于 $-cKw$ 和 $cKe$ 之间，两侧绝对值都小于 $X$。故 $3ew=c^2K,\ e y=cK(w-e)$，从而 $e<w<5e/3,\ y<cK$。再代入下一式，
$$
 cX((K-3)w-5K(w-e))=e z+(K-3)(4e-w)w .
$$
右边为正，且小于 $(2/7+4/3)c^2K^2<2c^2K^2<X$，左边是 $X$ 的整数倍，矛盾。这个证明连同适用于实际周期系数的推论均已形式化。

## 6. 固定间距的分离族

[ShiftOverlap](../LeanSmallProblems/Erdos677/ShiftOverlap.lean) 用删端判据证明
$$
 M_{x-1}=M_x\quad\Longleftrightarrow\quad x\mid L_k,\quad x+k\mid L_k\qquad(x\ge1).
$$
取偶数 $k$，$a=x-1,\ b=x,\ d=2x+k$。若满足两条整除，则 (2) 成立且 $f_b/f_a=(x+k)/x=(d+k)/(d-k)$。这个比值在 (8) 中给 $c=e=1$，故 $k\ge4,\ d\ge2k^2$ 时，任意非负 $n$ 都有 $xP_{n+d}\ne(x+k)P_n$。即使只用 §4 的乘积比较，也能对 $d\ge k^2$ 排除此比值，因为 $h=1$。两条路线分别使用系数约分与两组平方偏移，共享的是同一个实根须落入整数格的要求。

[ShiftWitness.family](../LeanSmallProblems/Erdos677/ShiftWitness.lean) 给出完全显式的一族。对每个整数 $r\ge2$，取
$$
 t=2r^2,\quad k=2t,\quad x=t(t^2-1),\quad d=2t^3=k^3/4 .
$$
这里 $t^2-1=(t-1)(t+1)$，$t^2+1=(t-2r+1)(t+2r+1)$。每一分解内部两因子互素，均不超过 $2t$，各乘积又与 $t$ 互素，所以 $x,x+k$ 分别整除 $L_k$。写 $M=M_{x-1}$。任意给定 $q\ge1$ 和高度下限 $H$，有一个 $j\ge H$ 同时满足
$$
 \begin{gathered}
 q\mid j+x+k,\qquad x f_{j+d}=(x+k) f_j,\qquad
 M_j\equiv M_{j+d}\equiv M\pmod {Mq},\\
 xP_{j+d}\equiv(x+k)P_j\pmod {f_x x M q}.
 \end{gathered}
$$
每个 $p\mid q$ 的全部镜像行都通过。$q$ 可先吸收任意多项有限精度请求。也能用 $j\equiv-x-k$ 给出一套相容的剩余类，覆盖所有模数。它们的共同有符号整数代表为负数。固定比值的非负整数等式无解，不能由此推断同一 $k,d$ 的全部比值无解。

## 7. 范围还能放大多少（纸笔）

**每个充分大偶数长度。** 固定 $0<\epsilon<1$，令 $t=k/2,\ R=k^{1-\epsilon}$，取不同素数 $p,q\in(R,2R)$ 均不整除 $t$。素数定理保证有足够选择。求
$$
 kR/3\le v\le kR/2,\qquad p\mid v,\quad q\mid v+2 .
$$
中国剩余定理给出一个模 $pq$ 的类，其中有 $\gg k^\epsilon$ 个连续的进程参数。去掉 $p^2\mid v,\ q^2\mid v+2$ 各对应的一个参数类，再对每个 $\ell\mid t$ 的素因子去掉 $v=0,-2\bmod\ell$ 的参数类，在二处合并。余下密度至少 $3^{-\omega(t)}/4$，逐素数容斥的计数误差至多 $4\cdot3^{\omega(t)}$。由 $\omega(t)!\le t$ 得 $\omega(t)=o(\log k)$，故仍有解。于是 $v=p(v/p)$ 与 $v+2=q((v+2)/q)$ 的各自两因子互素且都不超过 $k$，且 $t$ 与两乘积互素。取 $x=tv$，得到 $d\asymp k^{3-\epsilon}$ 的同类分离。

**间距超过任意预给的固定次幂。** 先固定奇数 $N$ 使 $\varphi(N)/N$ 足够小，取连续奇素数之积即可。令整数 $u$ 趋于无穷，$t=u^{3\varphi(N)},\ k=2t,\ v=u^{2N}-1,\ x=tv$。有 $v(v+2)=u^{4N}-1$。将后者分成 $\Phi_j(u),\ j\mid 4N$。各次数不超过 $\varphi(4N)=2\varphi(N)$，不同多项式的结式为固定非零整数。对于任意素数，取赋值最大的一个因子，其余因子的该素数幂分别整除它们与所选因子的结式。因此乘积的每个素数幂至多 $C_N u^{2\varphi(N)}\le k$，其中常数与 $u$ 无关。$t$ 与该乘积互素，故 $x,x+k$ 均整除 $L_k$。此时
$$
 d=k u^{2N},\qquad \lim_{u\to\infty}\frac{\log d}{\log k}=1+\frac{2N}{3\varphi(N)} .
$$
右侧可预先取得任意大。这个量词不保证越过[六和法](erdos677-sums.md)随 $k$ 变化的整个超多项式排除区。

## 8. 下一步的逻辑边界

(2) 处理普通负整数所代表的相容类。(1) 只给出每个素数上的局部根，未保证这些根来自同一个普通整数。真实碰撞自己就给出一套非负类，因此不能把“存在相容类”擅自换成“存在第二套负反射类”。[局部根笔记](erdos677-local-roots.md) 进一步研究无负反射假设时哪些间距可以通过 (1)，以及穿过精度限制所需的最小高度。

## 9. 去掉第二个根的损耗匹配要求

**Lean 加强。** [ShiftTwin](../LeanSmallProblems/Erdos677/ShiftTwin.lean) 的 separate 定理只假定 $k\ge3$，$0<A,\ B\le4^k A$，$d=a+b+k+1$，以及
$$
          8d\ge5(2k^2+k+1),\qquad A P_{n+d}=B P_n .
$$
则 $A P_b\ne B P_a$。**不要求** $M_a=M_b$，也无需知道两个参考损耗。事实上若两式同时成立，则有 (4)，而且 $P_b\le4^kP_a$。当 $b\ge a$ 时，由 [RatioGap.center_power](../LeanSmallProblems/Erdos677/RatioGap.lean)
$$
            (2b+k+1)^k P_a\le (2a+k+1)^k P_b ,
$$
就有 $2b+k+1\le4(2a+k+1)$，当 $b<a$ 时也自动成立。现在可复用 §4 的乘积比较。实际周期系数满足所需上界，由 unique 定理直接给出排除。

因此对上述远间距和实际碰撞，乘积方程在**全体整数**中只有原来的非负根。这里从 Lean 结论到全体整数的最后一步用到 §2 的符号分类以及 $\prod_i(1+d/(n+i))$ 关于非负 $n$ 的严格递减。特别是，若另有一个负整数根即可产生矛盾，无需再校正其损耗。奇数 $k$ 时异号的两段先被符号排除。

**有理分母版（纸笔）。** 设 $k\ge3,\ d\ge2k^2$，$1<B/A\le4^k$，已知一个非负整数根 $n$。对任何夹在两块中间的有理根 $s\in(-d-1,-k)$，令
$$
 a=-s-k-1,\qquad b=s+d,\qquad v=\operatorname{den}(s).
$$
这里 $a,b>-1$，两段乘积都为正，必有偶数 $k$，且 $b>a$。中心比估计对实数 $a,b>-1$ 仍成立，由每一对反向因子的公式逐项比较得到。故
$$
 y=(2a+k+1)^2\ge4d^2/25,\qquad x=(2n+2d+k+1)^2\ge4d^2.
$$
沿用 §3 的 $T=k^2,\ \mu=(T-1)/3$。有 $T/d^2\le1/36$，从而
$$
 \frac{xy}{(x-T)(y-T)}
 \le \frac1{(1-T/(4d^2))(1-25T/(4d^2))}
 \le 1+8T/d^2 .
$$
最后一步用 $1/(1-13t/2)\le1+8t$，$0\le t\le1/36$。乘积相等强迫 $W\le T$，否则每项都更大。在 (5) 中取 $w=W,\ R=8T^2/d^2$，得
$$
 0<W-\mu\le 8\mu(T-\mu)/d^2\le 2k^4/d^2 .
$$
而 $v(3W-k^2+1)$ 是正整数，故 $v\ge d^2/(6k^4)$。由有理根定理 $v\mid B-A$（$A,B$ 取正整数）。特别地，若 $d^2>6k^4(B-A)$，夹在两块中间的有理根也不存在。

结合[局部根笔记](erdos677-local-roots.md) §5 对实际损耗比的极点块、零点块排除，可见偶数 $k$ 的远间距若有真实碰撞，另一个实根在中间开区间且唯一。该处 $R(T)=P(T+d)/P(T)$ 的对数导数严格为正，$R$ 的两端极限分别为零和正无穷。满足分母排除式时，这个实根的不可约因子次数是至少三的奇数，因为其余共轭根都是非实复数。换言之，若在这组条件下只剩有理线性因子与偶数次不可约因子，则可排除碰撞。没有证明所有候选都满足这一分解限制。
