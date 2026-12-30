# Erdős 677　方向的大小比较何时可能接近等号

2026-12-30。接[精度定理](erdos677-power-window.md)及[方向整除](erdos677-direction-crt.md)。本页为纸笔证明。所有对数均为自然对数。结论描述一种证明策略的余量，不保证反例存在。

设 $0\le x,\ y\ge x+k$，$M_x=M_y=M$，$L=L_k$，$Q=M/L$。取非轴本原方向 $(u,v)$，忽略整体符号，记

$$
 H=\log(y+1),\quad D=uy-vx,\quad h=\max(|u|,|v|),\quad T=\max(h,|D|),
$$
$$
 W=\operatorname{lcm}_{i,j}|D+uj-vi|,\qquad
 S=\gcd(Q,uR_x-vR_y),\qquad
 \Delta=\frac{\log(W/(MS))}{kH}.
$$

只讨论全部线值非零者。有零项时右端最小公倍数为零，不能靠其过小得到矛盾。轴向给 $W=M,S=1$。非本原倍数不会降低 $W/S$。真实同值给 $MS\mid W$。本页问该必要条件在大小上有多松。

**主结论。** 令 $k\to\infty,\ H/\log(2k)\to\infty$。按[六频下界](erdos677-sums.md)的纸笔部分，后一个条件对假想不交同值序列自动成立。也可以只把它作为显式前提，以下不再用素数和估计。

1. 不用 abc 或移动多项式估计，充分大时至多一个无向方向满足 $\Delta<1/40$。这对前述全体非轴、无零线值的本原方向同时成立，不要求 $H\gg k^2$。若差方向 $(1,1)$ 上 $\Delta\to0$，则必有 $\log(y-x)/H\to2/3$，并有下文指定的四个投影分布。
2. 另用独立形式化包中的[固定次数多项式估计](../formalizations/moving-binary-forms/MovingPolynomial.lean)（其二次特例也提供下文的有理 abc），满足 $\Delta<1/40$ 的方向若沿序列存在，则必有
$$
 T\le k^{O(1)},\qquad H\ll \min(h,k)\log(2k),\qquad h\to\infty .
$$
这要求两个窗口的全部素因子都至多为 $k^{O(1)}$，且**同一个**小整数方向使整表落在多项式大小以内。固定方向全部不够，在 $H/(k\log k)\to\infty$ 时移动方向也全部不够。这里的结论仍是单方向大小证明能力的边界。
3. 使用同一固定次数估计，原差方向还有
$$
 \liminf \Delta_{1,1}\ \ge\ 2/\sqrt3-1 .
$$
这里的固定次数可以按所需误差选定，再送 $k$ 到无穷。没有使用次数随 $k$ 改变的一致常数。

## 1　同一个最高素数幂同时占用几条线

令 $P(t)=\prod_{i=1}^k(t+i)$。由 $1<P(y)/P(x)=B/A\le L\le4^k$ 及几何均值知 $x\asymp y$，$y=\alpha x+O(k)$，$\alpha=(B/A)^{1/k}$。并且
$$
 (y+1)^k/(k-1)!\le M\le(y+k)^k,\qquad
 \log M\sim\log Q\sim kH.
$$
对每个 $p\mid Q$，令 $a=v_pM,\ l=v_p L,\ t=a-l,\ s=v_p S$。令 $(i,j)$ 为两个唯一最高位置，故 $0\le s\le t$，且
$$
 p^{a+s}\mid D+uj-vi.
$$
这是[最高格公式](erdos677-direction-crt.md)。在这个格上放质量 $t\log p/(kH)$，同时为选定的方向再记余量 $s\log p/(kH)$。将位置写成
$$
 X=(i-(k+1)/2)/k,\qquad Y=(j-(k+1)/2)/k .
$$
记全部质量之和所成的测度为 $\mu_k$。其总质量趋于一，任一行或列的质量至多为 $\log(y+k)/(kH)$，因为对应素数幂互素且其积整除该位置的整数。故任一弱极限 $\mu$ 的 $X,Y$ 边缘都均匀于 $[-1/2,1/2]$。以下均可在紧方形和紧区间上取共同收敛子列，额外质量测度不超过基本质量测度。只需有限次同时取子列。

尤其 $Z=Y-X$ 与 $V=Y+X$ 的极限密度都至多为一。确实每个投影值的基本质量受相应差或和的对数除以 $kH$ 控制，值间距至少 $1/k$。在任意固定区间上求和，取极限即得密度上界。更一般地，每个固定整数线性投影在相应线值非零且对数至多 $H+o(H)$ 时也有此上界。若有一条值为零，须另外排除其质量，不能直接套用此论证。

密度至多 $b>0$ 的概率测度有二次矩至少 $1/(12b^2)$，等号要求密度为最居中的高 $b$ 矩形。比较函数 $t^2-1/(4b^2)$ 在矩形内外异号即可得到。于是
$$
 \mathbb E Z^2+\mathbb E V^2=1/3,\qquad
 1/12\le\mathbb E Z^2,\mathbb E V^2\le1/4,\qquad
 |\mathbb E XY|\le1/24.                                           \tag{1}
$$
若 $\theta=\lim\log(y-x)/H$，差线密度至多 $\theta$，因而 $\theta\ge1/\sqrt3$。这亦为[已有两段分离](erdos677-translates.md)的指数。这里只从投影重推，以便把同一套极限量用于移动方向。


## 2　单位方向的定量余量与临界模型

取 $h=1$。把待测投影记为 $Z_*$，即差或和，另一个投影记为 $V_*$。记 $\theta=\lim\log|D|/H$，和方向时为一。基本与额外质量在 $Z_*$ 上的极限密度为 $f,g$，则
$$
 0\le g\le f,\qquad f+g\le\theta,\qquad \int_{-1}^1 f=1.
$$
加法上限来自同一格的 $p^{a+s}$ 整除。线值恰为 $2k-1$ 个连续整数，绝对值的对数均为 $(\theta+o(1))H$。最小公倍数与其积的对数差至多 $\log((2k-2)!)$。因此沿子列
$$
 \Delta\to\delta=2\theta-1-\int g=\int_{-1}^1 e,\qquad
 e=\theta-f-g\ge0.
$$
取 $b=(1-\theta)/\theta$，在 $[-1,1]$ 上设
$$
 f_0=\frac{\theta}2(1+\mathbf 1_{|z|\le b}).
$$
它也是概率密度。内侧有 $f\le f_0$，外侧有 $f\ge f_0-e/2$。乘以 $z^2-b^2$ 再积分得到
$$
 \frac14\ge \int z^2 f
 \ge\frac{\theta+(1-\theta)^3/\theta^2}3-\frac{1-b^2}2\delta
 =\frac14+\frac{(3\theta-2)^2}{12\theta^2}-\frac{1-b^2}2\delta.
$$
特别有
$$
 \boxed{\delta\ge (3\theta-2)^2/(6\theta^2)}.                       \tag{2}
$$

若 $\delta=0$，则 $\theta=2/3$，$Z_*$ 只能是差方向。各处必须取等，故 $f=f_0$ 几乎处处，中心半区间密度 $2/3$、两翼 $1/3$。且 $g=\theta-f$，全部新增质量恰好落在两翼，$\log S\sim kH/3$。另一个和投影 $V$ 的二次矩恰为 $1/12$，所以均匀于 $[-1/2,1/2]$。这是极限质量陈述，不声称每一个外侧格都恰取平方。

**充分性检验。** 这四个边缘与 $g$ 相容。取独立公平符号 $\epsilon$ 和均匀 $X$，令 $Y=-X/2+\epsilon/4$，两翼的额外测度取原测度在两翼的限制。直接代入验证所有要求。但 $X+2Y$ 集中于两个点，真实窗口在该方向有密度上限一，故此例不能提升成真点。[等号模型与矩缺口](erdos677-projection-model.md)进一步证明，加入 $X+2Y,2X+Y$ 两方向会使某个三次矩至少下降 $1/1620$，没有证明四边缘要求它必须取最大值。这个反例区分了四投影的相容性和全套有理投影的相容性。

## 3　为何任意长、任意高时至多留下一个方向

这里的任意高指在前述 $H/\log(2k)\to\infty$ 范围内，不再加 $H/k$ 下界。先把 $W$ 对小方向的阶乘损失改成和不同偏移数同阶。

设 $1\le h<k$，$\mathcal C=\{uj-vi:1\le i,j\le k\}$，$N=|\mathcal C|$，$R=|u|+|v|$。同偏移的格子沿步长 $(u,v)$ 排成链。数点数减边数得
$$
 N=kR-|uv|,\qquad kh\le N\le2kh,\qquad |\mathcal C-\mathcal C|\le4kh+1 .
$$
逐素数幂看，若有 $m\ge1$ 个不同偏移命中同一层，取其中最小者作基准，至少 $m-1$ 个不同正差命中该层。故
$$
 \frac{\prod_{c\in\mathcal C}|D+c|}{W}\ \mid\
 \prod_{\substack{e\in\mathcal C-\mathcal C\\ e>0}}e.
$$
右边对数 $O(N\log(2k))$。若 $\log|D|/\log k\to\infty$，一致得到
$$
 \log W=N\log|D|+O(N\log(2k)).                                    \tag{3}
$$

若 $T\ge e^{4H/5}$，分三类。

* $h=1$ 时，任意极限 $\theta\ge4/5$，(2) 给 $\liminf\Delta\ge1/24$。
* $2\le h<k$ 时，$N\ge3k-2$。用 (3) 和 $MS\le M^2$ 得 $\liminf\Delta\ge2/5$。
* $h\ge k$ 时，[整数线性阵列下界](erdos677-direction-gap.md)给
  $\log W\ge (k^2-1)\log T/10-O(k^2\log(2k))$，因而 $\Delta\to\infty$。

所以若 $\Delta<1/40$，最终只有 $T<e^{4H/5}$。为作行列式比较，还要限制 $h$ 本身。当 $h<k$ 有 $\log h=o(H)$。当 $h\ge k$，同一阵列下界与 $\log W\le(2+1/40+o(1))kH$ 给
$$
 \log T\le O(H/k+\log(2k))=o(H).                                  \tag{4}
$$
若同时有两个方向，则
$$
 x|uv'-u'v|=|u'D-uD'|\le 2\exp((4/5+o(1))H)<x .
$$
故行列式为零，两个本原方向仅差整体符号。整个论证允许看过输入后再选任意多个方向。若存在此例外方向，其 $u,v$ 同号，且 $v/u=y/x+o(1)\in[1-o(1),4+o(1)]$。


## 4　外部算术输入能把这个例外方向定位到哪里

本节只需上述一个外部多项式定理。它有独立的 Lean 形式化，本次没有在主项目重建其依赖，也没有把本节纸笔桥梁算作 Lean 定理。

**固定次数的去重。** 取任一长度 $n\to\infty$ 的连续整数段，其中每项绝对值的对数一致为 $J+o(J)$，$J\to\infty$。设绝对值乘积为 $U$。用[移动式定理](../formalizations/moving-binary-forms/MovingPolynomial.lean)在固定整式 $\prod_{a=0}^{r-1}(X+a)$、整数起点、$\eta=1$ 上的特例。每整块的不同素因子对数和至少为 $(r-2)(J+o(J))-O_r(1)$。要相加时只可直接给逐块重复量估计。令 $E(a)=\log(a/\operatorname{rad} a)$。则
$$
 \sum_{\text{各项 }z} E(|z|)=o(nJ)
 \quad\text{即}\quad \frac{\sum_z E(|z|)}{nJ}\longrightarrow0.         \tag{5}
$$
因为每块的逐项和至多为整块的 $E$，尾块至多 $r(J+o(J))$。先固定 $r\ge3$，得上极限至多 $2/r$，再令 $r$ 任意大。无需跨块去重。若整个偏移集包含在此段内，则 $\log S\le\sum_z E(|z|)$，因为 $p\mid S$ 时某一项已含 $p^{a+s}$ 且 $a\ge1$。对 $D=y-x$，用 (1) 及 $n=2k-1$，得到 $\log S=o(kH)$，从而 $\liminf\Delta\ge2/\sqrt3-1$，给出原差方向的结论。

**情形一，$h\ge k$。** 反设沿例外方向有 $\log T/\log(2k)\to\infty$。由 (4) 得 $H/(k\log(2k))\to\infty$、$\log h\le\log T=O(H/k)$。同取 $u,v>0$，由 $y=\alpha x+O(k)$ 得
$$
 |v/u-\alpha|\ll kT/x,\qquad
 0<\frac{|A v^k-Bu^k|}{\max(A v^k,Bu^k)}\le\exp(-H+o(H)).
$$
严格非零来自 $\alpha$ 无理。因 $B>1$ 且 $B\mid L_k$，某个素数在 $B$ 中的次数在 $1$ 到 $\lfloor\log_2 k\rfloor$ 之间，不能是 $k$ 的倍数。相对误差上界来自两边除以 $\alpha$ 后取 $k$ 次幂，$k^2T/x=o(1)$。

先除去 $A v^k,Bu^k$ 的最大公因数，记所得两整数的较大者为 $Z_0$，差的绝对值为 $c>0$。有 $\log Z_0\le k\log h+O(k)=O(H)$。两项及差的根基至多 $ABuvc$。取同一移动式定理的固定二次式 $X(X-1)$，在既约点 $(Z_0-c)/Z_0$ 代入，其清分母取值恰为 $-(Z_0-c)cZ_0$。故对每个固定 $0<\eta<1$，
$$
 (1-\eta)\log Z_0\le \log c+O(k+\log h)+O_\eta(1).
$$
左移 $\log c$ 后，$H-o(H)\le\log(Z_0/c)\le\eta\log Z_0+o(H)$，其中 $\log Z_0=O(H)$ 的常数与 $\eta$ 无关。先选充分小的固定 $\eta$ 即矛盾。这一步也可以用[有理 abc 的显式接口](../formalizations/openai-abc/OpenAIAbc.lean)，无需同时假设两条外部估计。这里亦可用[幂次逼近](erdos677-peak-precision.md)的有理数情形。它处理所有 $d_\alpha$。

**情形二，$1\le h<k$。** 同样反设 $\log T/\log(2k)\to\infty$，此时 $J=\log |D|=\log T$。由 (3) 及例外方向的上限，
$$
 NJ\le(2+1/40+o(1))kH .
$$
如果 $h/k$ 沿子列有正下界，则 $H/k\gg J\gg\log k$ 且 $J=O(H/k)$。上段的有理 abc 证明原样适用。故只余 $h=o(k)$，于是 $N\sim kR$。全部偏移含于一个长度至多 $kR+1$ 的连续段，故 (5) 给 $\log S=o(kR J)=o(kH)$。由 $MS\mid W$ 和 $\Delta<1/40$，取子列使
$$
 RJ/H\to\gamma\in[1,1+1/40],\qquad u/R\to a,\quad v/R\to b,
 \quad a+b=1,\quad 1\le b/a\le4.
$$
这里已统一方向符号。把基本质量投到 $(uY-vX)/R$。每个投影值的质量至多为 $(J+o(J))/(kH)$，不同值间距至少 $1/(kR)$。线性映射在紧方形上一致收敛，故极限 $aY-bX$ 的密度至多 $\gamma$。由 (1) 的协方差界，
$$
 \frac1{12\gamma^2}\le\mathbb E(aY-bX)^2
 \le \frac{a^2+b^2+ab}{12}
 =\frac{1-ab}{12}\le\frac{21}{300}.
$$
这要求 $\gamma\ge5/\sqrt{21}>1+1/40$，矛盾。此步使用了同一对位置的和、差两投影，没有把各方向当成独立输入。

若 $\log T/\log(2k)$ 无界就能抽出以上两情形之一，因此它有界。最后全部线值至多 $(2k+1)T$。由 $\log M\sim kH$ 和不同线值数至多 $\min(k^2,2kh)$ 得
$$
 H\ll\min(k,h)\log(2k).
$$
每个素因子都整除某个非零线值，因为 $M\mid W$。这同时证明小系数、小位移、素因子上限三个必要条件。没有计算隐常数的有效值。

## 5　应当怎样使用这个边界

不应把 $\Delta<1/40$ 作为反例必备条件。若每个方向都有很大余量，反例依然可能通过所有整除检查。结论限定的是谁还能通过该项大小比较逼近临界值。特别是，即使把这里的唯一例外也证明为不存在，完成的仍只是对这种大小方法的否定判断。

真正可能有用的新输入必须对同一起点的**多个不同**线值关联作出预测，且该预测要比逐方向的 $MS\mid W$ 更强。[方向联合构造](erdos677-direction-crt.md)说明允许任意大系数时，单作跨方向的最大公因数也会精确取等。一个可检验的下一问题是，若把系数与截距同时限制在小范围，能否由真实同值本身强迫某个**非轴、全表非零**的整数方向满足 $W<MS$，或者不用这种比较，直接从同一对整数强制的余因子加法关系得到矛盾。前一种设想至少要先越过本页的统一余量。现有定理均未给出这种强迫。
