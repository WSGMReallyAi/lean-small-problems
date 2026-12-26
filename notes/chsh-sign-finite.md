# 有限字母数的严格损失与临界区

[联合曲线稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/92bc8eba7bc26b865bea643c1f55dfbecab2cb29/notes/chsh-sign-limit.md)给出了最差保留比例上量子最大距离的极限曲线。本篇问有限字母数到这条曲线还差多少。即使已经达到正确的极限，所缺的一项仍然能区分三个区间。

## 01　结论

固定 Alice，无附加测试，允许共享随机性。沿用前稿，伙伴两个输入有 $2,m$ 个答案，$p=\lceil m/2\rceil,\ q=\lfloor m/2\rfloor$。边缘预算 $0<\tau\le1$。对满足最差比例取等的表用尺度 $x=Hs$，$x_{\mathrm Q}$ 为量子上确界。本篇使用**有限菜单的准确系数**
$$\beta=\max\{1,(p l_p+q l_q)/H\},\qquad
 \Delta=X(\beta)-x_{\mathrm Q}.$$
$X$ 为前稿第 2 页的单变量函数。设 $B_c=1+1/(2\sqrt2)$，$B_d$ 为前稿的大参数闭式起点。

**定理。** 对任何有限 $m$，只要 $\beta>B_c$，就有 $\Delta>0$。对随 $m$ 调整的预算，只要 $\beta$ 留在 $(B_c,\infty)$ 的任一固定紧子区间内，就有
$$\boxed{\Delta\asymp
 \begin{cases}
 \displaystyle\frac{1}{p(B_d-\beta+p^{-1/3})},&\beta\le B_d,\\[4pt]
 \displaystyle\sqrt{\frac{\beta-B_d+p^{-1/3}}p},&\beta\ge B_d .
 \end{cases}}$$
常数只依赖所选紧区间，适用于有限维、空间张量积及交换模型。特别地，在固定的中间段、分界点及固定的大参数段，量级依次为 $p^{-1},p^{-2/3},p^{-1/2}$。此处求的是到曲线的额外损失。

## 02　记号与一个独立的有限字母结论

令 $a=2(1+\tau), b=2(1-\tau), h_r=ra+b,\ l_r=a+(r-2)(a-b), H=h_p+h_q$。前稿的共同概率条件给出
$$x=T-E,\qquad z=1-2J-T,\qquad
 b_0=1-E-J-\beta x\ge0.$$
$T=\langle SF\rangle,\ z=\langle SG\rangle,\ F=Y+P_0-I,\ G=P_0-Y$。$Y,P_0$ 是伙伴第一输入正号、第二输入第一组的投影。$S$ 是中心的二值反射。$J$ 为中心组错误率，$E$ 为各行的漏报与本组符号误报之和。同组其他字母点击总量记为 $V$。$E,J,V$ 均非负。$\beta>1$ 时
$$V\le(p-1)(1-E-\beta x)=(p-1)(b_0+J).$$

取 $0<v<1/2$，用前稿的 $k=k(v),t_0=t_0(v)$。定义联合 Bell 分数的缺口
$$\delta=1-v-\frac{2k}{1+k}-[(1-v)T+v z-E].$$
**引理。** 只要 $v$ 留在 $(0,1/2)$ 的紧子区间内，就有
$$\boxed{\delta(1+V)\ge c>0.}\qquad (1)$$
这个结论不需要最差比例取等或删行约束。两组各至多 $p$ 个字母时 $V\le p-1$，所以任何有限菜单都达不到联合 Bell 上确界。前稿第 9 页取小块重数一，缺口至多 $1/(p-1)$。故此 Bell 问题本身的有限规模损失恰为 $1/p$ 阶。

本篇的 $\lesssim,\gtrsim,\asymp$ 允许依赖所选紧区间的常数。先在 $v$ 上使用，随后换成 $\beta$。

## 03　接触点及谱的集中

写 $D=1-2v,\ h(t)=\sqrt{v^2+Dt^2}$，$y_0=t_0^2$，
$$e_k(t)=\frac{t^2-k^2-(t-k)_+^2}{1-k^2},\quad
 f(t)=1-v-\frac{2k}{1+k}-h(t)+e_k(t).$$
记 $|F|$ 在单位态 $\psi$ 上的谱分布为 $\mu$。由前稿
$$\delta=\int f\,d\mu+
 \left(E-\int e_k\,d\mu\right)+
 \left(\int h\,d\mu-(1-v)T-v z\right).$$
三项均非负。$f$ 的零点恰为 $t_0,1$。事实上在 $[0,k]$ 上 $f$ 对 $t^2$ 严格凸。在 $[k,1]$ 上对 $t$ 严格凹。若 $t_0=k$，则 $f'(k)\le0$，严格凹性将给出 $f(1)<0$，矛盾。所以上述两个点一致分开，$k-t_0$ 在所选紧区间上也有正下界。

**低角部分必须占正质量。** 取 $t_*=(k+t_0)/2$。有 $\delta$ 足够小时 $\mu([0,t_*])\gtrsim1$。为证明它，另取 $k'=(1+k)/2$，由前稿谱界
$$\delta\ge E-\int e_k\,d\mu\ge\int(e_{k'}-e_k)\,d\mu.$$
在 1 附近右侧被积函数一致严格为正，在其余部分一致有界。排除这个邻域及 $[0,t_*]$ 后，$f$ 有一致正下界，故中间谱质量至多 $O(\delta)$。若低角质量也任意小则得到矛盾。以下用 $\Pi$ 表示 $|F|$ 的 $[0,t_*]$ 谱投影。它与组投影、第一测量及所有旁观测量交换。

## 04　近饱和迫使低角部分具有小的逐字母范数

沿用前稿的 $K=F/\max(k,|F|)$。组 $L$ 中第 $i$ 个字母的投影为 $P_i$，对应点击为 $M_i$。写
$$x_i=P_i\psi,\quad b_L=\sigma_L K Y_L\psi,\quad y_i=P_i b_L,
 \qquad u_i=x_i-k y_i.$$
$b_L$ 在 $P_L$ 像空间内。由前稿的两平方和展开，令 $D_E=E-\int e_k\,d\mu$，则
$$\begin{aligned}
 (1-k^2)D_E={}&\sum_i\|M_i(kx_i-y_i)\|^2
 +\sum_i\|(I-M_i)u_i\|^2\\
 &+(1-k^2)\sum_i\big(\|M_i Y_L\psi\|^2-\|M_i y_i\|^2\big).
\end{aligned}$$
最后每个括号为
$$\|(I-K^2)^{1/2}M_iY_L\psi\|^2+
 \|M_i(b_L-y_i)\|^2.$$
在 $\Pi$ 上有 $\|K\Pi\|\le t_*/k<1$，比值一致远离一，故
$$\sum_i\|\Pi M_i b_L\|^2\lesssim D_E,\quad
 \sum_i\|\Pi M_i y_i\|^2\lesssim D_E.$$
这里未将 $\Pi$ 穿过 $P_i$，它们未必交换。再用恒等式
$$k M_i u_i=M_i(kx_i-y_i)+(1-k^2)M_i y_i$$
以及 $k$ 一致远离零，得到
$$\sum_i\|\Pi u_i\|^2+\sum_i\|(I-M_i)u_i\|^2\lesssim D_E\le\delta.$$

## 05　为何控制缺口的是误点击总量

写 $d_L=\Pi P_L\psi$。对同一组有
$$\sum_{i\in L}u_i=P_L\psi-k b_L,\qquad
 \sum_L\|d_L\|^2=\mu([0,t_*]).$$
因 $K$ 与 $\Pi$ 交换，$\sum_L\|\Pi b_L\|^2\le\mu([0,t_*])$，故
$$\sum_i\operatorname{Re}\langle u_i,d_L\rangle
 \ge(1-k)\mu([0,t_*]).$$
此时若直接逐字母用柯西，只能得到 $p$ 的上界。改为在每个内积中插入 $M_i$ 与其补投影。

在点击部分，利用 $M_i$ 与 $\Pi$ 交换，得
$$\left|\sum_i\langle u_i,M_i d_L\rangle\right|
 =\left|\sum_i\langle\Pi u_i,M_i P_L\psi\rangle\right|
 \lesssim\sqrt{\delta(1+V)}.$$
这是因为 $\sum_i\|M_i P_L\psi\|^2$ 为正确点击概率加同组误点击概率。其余部分有
$$\left|\sum_i\langle(I-M_i)u_i,d_L\rangle\right|
 =\left|\sum_i\langle(I-M_i)u_i,P_i d_L\rangle\right|
 \lesssim\sqrt\delta.$$
第二式用到 $u_i$ 在 $P_i$ 的像空间中，且同组 $P_i$ 相互正交。

用第 3 页的低角质量下界，就得到 $\delta(1+V)\gtrsim1$。若 $\delta$ 本身离零有正距离，结论自动成立。这证明了 (1)，没有使用存在量子最优点的假设。

## 06　两个参数的对应和低角曲率

取前稿第 6–7 页的 $B(v)$，使 $B(v)=\beta$。在 $(0,1/2)$ 上这是 $(B_c,\infty)$ 的严格递增连续参数。为说明单射，先注意 $k(v)$ 严格递减，因为对固定 $t<1$，$v+h_v(t)$ 随 $v$ 严格递增。再看 $v_2>v_1$ 的取等构造。其极限谱在 $1,t_0(v_2)$ 质量为 $w,1-w$。对 $k'\ge k(v_2)$，
$$w e_{k'}(1)+(1-w)e_{k'}(t_0(v_2))$$
在左端导数为零，其后严格递减。若两种参数有同一 $\beta$，该谱必须也饱和 $v_1$ 处的上界，与 $k(v_1)>k(v_2)$ 矛盾。连续性及端点见前稿。

令
$$\lambda=\left(\frac1{1-k^2}-\frac{D}{2v}\right)_+.$$
它仅在 $y_0=0$ 时才可能为正。对 $0\le t\le k$，$f(t)$ 作为 $y=t^2$ 的函数，二阶导数为 $D^2/(4h(t)^3)$，故
$$f(t)\gtrsim (t^2-y_0)^2+\lambda t^2.$$
在 $[k,1]$ 上由凹性及 $f(k)>0$ 得 $f(t)\gtrsim1-t$。这些下界对所选紧区间一致。

令 $S_*=((1-v)F+vG)/h(|F|)$。它是与 $S$ 交换的反射。第 3 页第三项等于 $\langle h(|F|)(I-SS_*)\rangle$，故 $\|(S-S_*)\psi\|^2\lesssim\delta$。

## 07　把中心错误率也放入下界

在态上将中心由 $S$ 改为 $S_*$，组错误率变为 $\int j(t)\,d\mu(t)$，其中
$$j(t)=\frac12\left(1-\frac{v+Dt^2}{h(t)}\right)
 =\frac{D^2 t^2(1-t^2)}{2h(t)(h(t)+v+Dt^2)}.$$
这是因为 $F+G=2P_0-I$ 且 $FG+GF=0$。由
$J=\|(S-(2P_0-I))\psi\|^2/4$ 及第 6 页估计可得
$$J\lesssim \delta+\int_{[0,k]}t^2\,d\mu(t)
 \lesssim \delta+y_0+\sqrt\delta.$$
当 $\lambda>0$ 时还可取 $J\lesssim\delta/\lambda$。

对任意取等表，写 $e=X(\beta)-x$。因为参数选在接触点，
$$[1+2v(\beta-1)]e=\delta+2v b_0.$$
立刻有 $e\gtrsim1/p$，每个有限 $\beta>B_c$ 都有正的统一距离损失。再用 $V\le(p-1)(b_0+J)$ 及 (1)，
$$1\lesssim e(1+p(y_0+\sqrt e+e)).$$
$\lambda>0$ 时同时有
$$1\lesssim e(1+p e/\lambda).$$
由于 $e$ 有界，这两式给出
$$\boxed{e\gtrsim
 \begin{cases}
 1/[p(y_0+p^{-1/3})],&\lambda=0,\\
 \sqrt{(\lambda+p^{-1/3})/p},&y_0=0 .
 \end{cases}}$$
例如第一段，若 $e\ge p^{-2/3}$ 已足够，否则把 $\sqrt e$ 换成 $p^{-1/3}$ 即得。在交界处两式相同。

## 08　临界变量与原始预算的比较

令 $v_d$ 为 $B(v_d)=B_d$ 的解。则在固定紧区间上
$$y_0\asymp (B_d-\beta)_+,\qquad
 \lambda\asymp(\beta-B_d)_+.$$
现补上交界处斜率核查。交点方程用 $y=t^2$ 求最大。最优 $y$ 由前稿的显式公式给出，当它碰到零时，一阶偏导关于 $y$ 为零。故两侧拼接的最大值函数关于 $v,k$ 是连续可微的。交点处左减右关于 $k$ 的偏导严格正，关于 $v$ 的偏导也严格正，于是 $k'(v_d)<0$ 且有限。

因此 $1/(1-k^2)-D/(2v)$ 在 $v_d$ 有严格正导数。在左侧，负的这个数经第 6 页的一阶最优条件和二阶导数上下界，恰与 $y_0$ 同阶。右侧由定义就是 $\lambda$。

还须确认 $B(v)$ 本身的变化率。把低角平方暂记为 $y$，写 $h=\sqrt{v^2+Dy}$。前稿的接触预算成为
$$\mathcal B(v,k,y)=1+
 \frac{1+(v-y)/h}{2[k(1-y)/(1-k)+y((1-v)/h-1)]}.$$
在 $y=0$ 它为 $1/k$。临界点对 $y$ 的偏导严格负，因分子导数为 $-1/(2v^2)$，方括号导数为 $D/v-k/(1-k)>0$。最后一个不等式由临界条件 $D/v=2/(1-k^2)$ 给出。结合上面的 $k'<0$ 及左侧 $y_0'<0$，两侧 $B(v)$ 的单侧导数均为有限正数。离开交界用连续性、单射及紧性即可。第 1 页下界得证。

## 09　给低角增加小的正质量代价

为匹配下界，沿用前稿两角构造，允许低角平方从 $y_0$ 调到 $y$，并将大块的配重参数从 $k$ 调到 $k'$。中心仍用参数 $v$。写
$$w'=\frac{k'(1-y)}{(1-k')^2+k'(1-y)},\qquad
 E'=w'k'+(1-w')y.$$
$T',z',J',x'$ 全用前稿第 6 页的公式，把 $t_0^2,w,k$ 换为 $y,w',k'$。这些量先指小块占比趋于零的极限统计量。要求
$$\mathcal B(v,k',y)=\beta.$$
当 $y_0$ 充分小时，$\mathcal B$ 关于 $k'$ 的偏导在 $y=0$ 为 $-1/(k')^2$，故可对所有充分接近 $y_0$ 的 $y$ 唯一地在局部选 $k'$，且
$$|k'-k|\lesssim |y-y_0|.$$
所选紧区间上可统一取邻域。当 $y_0$ 离零有固定距离时直接不改参数。

只取 $y\ge y_0$ 且改动足够小，使 $\sqrt y<\min(k,k')$。此时
$$0\le X(\beta)-x'\lesssim(y-y_0)^2+\lambda y,\qquad J'\asymp y.$$
确实，预算等式使第 7 页的 $b_0=0$。中心也始终最优。谱缺口是 $(1-w') f(\sqrt y)$，二阶展开给所需上界。剩余缺口为
$$E'-w'e_k(1)-(1-w')e_k(\sqrt y).$$
将后两项中的 $k$ 改成 $k'$ 后差为零，对截断参数的导数也为零，故该差至多常数乘 $|k-k'|^2$。另外 $J'=(1-w')j(\sqrt y)$，给出错误率的量级。

## 10　按允许的误点击选择小块重数

取 $r=q$，先用前稿第 8–9 页的两角量子表。令小块重数
$$l=\lceil C/y\rceil$$
其中 $C$ 是只依赖紧区间的充分大常数。下页的选参总会保证 $l=o(r)$。谱构造使 $J_L=J'/2$ 保持，且 $V_L/(r-1)\lesssim1/l$，故这个误点击项可以压到 $J_L$ 以下。跨组 $W_L/r\lesssim1/l$，而由取等所需的跨组上界中 $b r_{\bar L}s$ 一致远离零。增大 $C$ 便可保证该条件。点击代价 $E$ 与 $E'$ 相差 $O(l/p)$，两组增益起初相等。

按前稿第 10–11 页对奇数菜单补一字母并补偿组差。这只需 $O(1/p)$ 权重。两个组的增益比例恰为 $h_p:h_q$。使用准确的 $\beta$，有
$$r_L l_{r_L}/H=\beta/2+O(1/p).$$
这是因为 $\beta$ 落在 $(B_c,\infty)$ 的紧区间内，$\tau=O(1/p)$，两个组的 $r l_r$ 只差常数量级。$E'+J'+\beta x'=1$，所以各项必要余量的亏损至多 $O(l/p)$。用前稿同一张局域表按实际缺额混合，再在组内重标号，全部取等条件精确成立。

综上，**同一张有限维表**给出
$$X(\beta)-x\lesssim (y-y_0)^2+\lambda y+\frac1{p y}.$$
这里小块增大会减少交叉点击，代价是对本组符号的误报增加。$y$ 则改变中心原本可以容许的误点击预算。两者必须一起选。

## 11　统一选参及量纲

若 $\lambda=0$，取 $y=\max(y_0,p^{-1/3})$。若 $y_0$ 较大，代价至多 $O(1/(p y_0))$。若 $y_0$ 较小，前页的上界为 $O(p^{-2/3})$。若 $y_0=0$，取
$$y=[p(\lambda+p^{-1/3})]^{-1/2}.$$
此时 $y^2\le p^{-2/3}$，后两项都至多为常数乘 $\sqrt{(\lambda+p^{-1/3})/p}$。两种选择都保证 $l=O(\sqrt p)$。第 8 页把它们代回原始参数，得到第 1 页上界。

**换回真实距离。** $N=\sum_{L=P,Q}\max(h_{r_L},r_L l_{r_L})$，$\widehat\beta=N/H$，$R$ 是最差保留比例。若关心 $D_{\mathrm Q}$ 到曲线上限的绝对差，或它相对于 $D_{\mathrm{NS}}$ 的差，分别为
$$\frac{2}{RH}\Delta,\qquad
 \widehat\beta X(\beta)-D_{\mathrm Q}/D_{\mathrm{NS}}=\widehat\beta\Delta.$$
在本文的紧区间内，后者与 $\Delta$ 同阶，前者需再除以 $p$ 的量级。若只固定 $\beta$ 的极限值，却不控制接近速度，使用第 1 页的移动参数式才不会混淆临界区。

**边界。** 常数未要求在 $\beta\downarrow B_c$ 或 $\beta\to\infty$ 时一致。前一端在偶数组且 $\beta\le B_c$ 已可严格达界。后一端的总相对缺口见前稿。本文给出有限损失的阶，不声称已确定每个有限菜单的精确值或阶前常数。

**核验范围。** 论证使用前稿的谱界、角度构造与组内重标号。除上游有单列说明的 Lean 结果外，本篇为纸笔证明，未完成独立同行复核。
