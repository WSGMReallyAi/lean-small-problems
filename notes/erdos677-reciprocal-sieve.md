# Erdős 677 的公因数位置和整数倒数和

本页为纸笔证明。接[全长度二次下界](erdos677-low-gap.md)及[六频法](erdos677-sums.md)。取整数 $k\ge2,\ n\ge0,\ m\ge n+k$，记 $M_z=\operatorname{lcm}(z+1,\ldots,z+k)$，$d=m-n,\ R=m/k,\ \lambda=\log R$。下文对数均为自然对数。只假定 $M_m\mid M_n$。

* 若 $\lambda\ge 2^{25}$，有
  $$
  \boxed{\quad m>\frac{k^3}{2^{22}\lambda^2},\qquad
           d>\frac{k^2}{2^{11}\,4e\,\lambda}.\quad}                  \tag{1}
  $$
  特别地 $\log k\ge2^{25}$ 时，可分别把右端的 $\lambda$ 换成 $2\log k$。§6 保留同一界，将两处门槛都从 $2^{25}$ 降到 $2048$。另列出 $4096$ 开始可用的更强常数。
* 用经典指数对，还能无对数损耗地得到
  $$
  \boxed{\quad m\gg k^{82/27},\qquad d\gg k^{109/54}.\quad}          \tag{2}
  $$
  此处没有计算隐常数。

两条结果都弱于六频法的超多项式渐近下界。那篇没有算出开始适用的长度。这里给出一条不需要素数指数和的独立路径，显式部分超过原方向筛的二次乘平方对数阶。没有得到高于六频法的渐近阶。

## 1. 需要多少个不同的最大公因数

置 $h=\lfloor k\lambda/4\rfloor$，暂取 $\lambda\ge2^{25}$。为证明 (1) 可设 $m\le k^3$，否则第一式已经成立，间距界见 §5。现在 $\log k\ge\lambda/2$，由[方向筛 §3 的显式界](erdos677-cofactor-sieve.md)有 $m>k^2\lambda^2/128>k^2$，故 $\log k<\lambda$。只有将 $\log k$ 的门槛转成 $\lambda$ 的门槛时另用[全长度二次下界](erdos677-low-gap.md)。定义集合

$$
 \mathcal C=\{\gcd(m+i,n+j):1\le i,j\le k\},\qquad
 N=\#\{c\in\mathcal C:c\ge h\}.
$$

对每个整除 $M_m$ 的素数幂，两段各有一个承载项，故该幂整除某个 $c$。若该幂小于 $h$，则直接归入 $L_h=\operatorname{lcm}(1,\ldots,h)$。于是

$$
 \frac{m^k}{(k-1)!}\le M_m\le L_h (m+k)^N .
$$

用 $\log L_h\le h\log 4$ 及 $\log(m+k)\le 2\lambda+1$，有

$$
 N\ge\frac{k\lambda-h\log 4}{2\lambda+1}>0.32 k .                  \tag{3}
$$

对 $c\ge h$，$m+i=uc,\ n+j=vc$ 中两个位置唯一，且 $u>v\ge1$，$\gcd(u,v)=1$。这正是按实际最大公因数计数的用处。若只数两个成员的任意共同约数，下一节不能用一个方向控制全部例外。

## 2. 全部低频例外只需支付一个方向

按 $D=2^s h$，$s=0,1,\ldots$，分成 $D\le c<2D$ 的块。称该块例外，若有整数 $(a,b)\ne(0,0)$ 使

$$
 |a|,|b|\le D/(4k),\qquad |am+bn|<D/2 .                           \tag{4}
$$

这包括 $m-n$、$m+n$ 及任意其他允许的线性组合。此时对**所有** $c\in\mathcal C$ 且 $c\ge D$ 都有

$$
 |au+bv|\,c=|am+bn+ai+bj|<D,
$$

故 $au+bv=0$。从第一个例外块开始，所有后面的实际公因数共用同一对既约方向。若没有实际命中，直接忽略。否则由 [DirectionHeight.direction](../LeanSmallProblems/Erdos677/DirectionHeight.lean) 可得

$$
 m+1\le(k-1)4^{u+v+\mathbf1_{v=1}}\le(k-1)4^{2u}.
$$

因 $m<uc\le m+k$，整个例外尾部对 $N$ 的贡献至多

$$
 1+k/u\le1+(2\log4)k/\lambda .                                    \tag{5}
$$

## 3. 非例外块的二维检测

取 $H=1+\lfloor D/(8k)\rfloor$，$e(z)=\exp(2\pi i z)$。定义

$$
 K_H(z)=H^{-1}\left|\sum_{s=0}^{H-1}e(sz)\right|^2
       =\sum_{|a|<H}(1-|a|/H)e(az).
$$

若 $z$ 离整数至多 $k/D$，所有向量在张角至多 $\pi/4$ 的扇区内，故 $K_H(z)\ge H\cos^2(\pi/8)>4H/5$。每个实际命中都同时满足 $m/c,n/c$ 离整数至多 $k/D$，所以该块贡献满足

$$
 N_D\le\frac2{H^2}\sum_{|a|,|b|<H}|T_D(am+bn)|,\qquad
 T_D(A)=\sum_{D\le c<2D}e(A/c),                                    \tag{6}
$$

右侧求和已经放宽到所有整数 $c$。非例外性保证所有频率 $am+bn$ 两两相差至少 $D/2$。这是把 (4) 的坐标范围取到两倍的原因。

### 两个显式和估计

对 $A>0$ 有

$$
 |T_D(A)|\le
 \begin{cases}
  4D^2/A & A\le D^2/2,\\
  64\sqrt{A/D} & A>D^2/2 .
 \end{cases}                                                       \tag{7}
$$

这里给出细节。若相位 $f$ 的导数单调且在某两个相邻整数之间、离端点均至少 $\delta\in(0,1/2]$，对应整数区间上的和的绝对值至多 $1/\delta$。事实上令 $\theta_j=f(j+1)-f(j)$，用

$$
 e(f(j))=\frac{e(f(j+1))-e(f(j))}{e(\theta_j)-1}
$$

对末项以前的项分部求和，并将末项合入右端点。由于 $1/(e(z)-1)=-1/2-(i/2)\cot(\pi z)$，两端的绝对值之和至多 $\csc(\pi\delta)$，中间的总变差至多 $\cot(\pi\delta)$。两者之和 $\cot(\pi\delta/2)\le1/\delta$。单项也满足该界。

对 $f(x)=-A/x$，在 $[D,2D]$ 上导数介于 $A/(4D^2)$ 与 $A/D^2$ 间，故得第一式。第二式令 $\delta=\sqrt{A/D^3}$。若 $\delta\ge1/4$，平凡界 $D$ 已足够。否则 $|f''|\ge\delta^2/4$，把导数离某个整数小于 $\delta$ 的区间切出。每个切出区间长至多 $8/\delta$，含整数至多 $9/\delta$。设 $B_0=A/D^2>1/2$，切出区间至多 $B_0+2\le5B_0$ 个，剩余区间至多 $B_0+3\le7B_0$ 个。对剩余区间用前述一阶估计，合计至多 $52 B_0/\delta\le64\sqrt{A/D}$。负频率取共轭即可。

### 非例外块的总费用

零频率贡献 $D$ 到 (6) 中的和。正频率中第 $r$ 小者至少 $rD/2$，频率总数至多 $4H^2$。由 (7)，非零且绝对值至多 $D^2/2$ 的频率合计至多 $16D(1+\log(4H^2))$。其余频率有 $|am+bn|\le Dm/(4k)$，每项至多 $32\sqrt R$。因 $D/(8k)\le H\le D/k$，得到

$$
 N_D\le 6144\frac{k^2}{D}(1+\log(D/k))+256\sqrt R .               \tag{8}
$$

将第一项对所有 $D$ 求和，用 $h\ge k\lambda/5$，得到

$$
 12288\frac{k^2}h(1+\log(h/k)+\log2)
 \le 61440 k\,\frac{2+\log\lambda}{\lambda}<0.04 k .
$$

非空块数至多 $1+\log_2((m+k)/h)\le2\lambda$。结合 (3)、(5) 得
$512\lambda\sqrt R>0.25k$，这就证明了 (1) 的第一式。

## 4. 在较大块切回实际交长

要得到 (2)，只需考虑 $k\to\infty$ 且 $m\le k^{82/27}$。由 $m>k^2$，$\lambda\to\infty$。(3) 至 (8) 在此范围仍适用，因其估计只要求 $m>k^2$、$\lambda$ 和 $k$ 充分大。例外尾部、零频率和小频率合计为 $o(k)$。对 $D\ge16\sqrt m$ 的整个尾部不再使用 (8)。设 $h'$ 为达到该阈值的首个块起点。由[交长估计 (6)](erdos677-low-gap.md)，以 $U'=(m+k)/(h'-1)$ 计，实际公因数总数除以 $k$ 至多

$$
 \frac{2\log4}{\lambda}+U'\log(1+1/R)+\frac1k+\frac{2(U')^2}m
 \le\frac1{16}+\frac{2}{16^2}+o(1)<0.08 .
$$

这里用 $h'-1$ 保留端点。该交长估计用实际方向的个数控制取整误差，故不依赖幂次范围 (2) 中的常数。

其余各块的高频采用经典指数对。按 [Trudgian 与 Yang，Toward optimal exponent pairs，式 (1.1)–(1.2)、(1.10)–(1.11)](https://arxiv.org/abs/2306.05599v3) 的指数对定义和 $A,B$ 过程，$(1/2,1/2)$ 经三次 $A$ 后变为 $(1/30,13/15)$，再经 $B$ 得 $(11/30,8/15)$。在 $|A|\ge D^2$ 的倒数相位上，相应估计为

$$
 |T_D(A)|\ll (|A|/D^2)^{11/30}D^{8/15}.
$$

具体取 $f(x)=-|A|/x$，$f'(x)=|A|x^{-2}$，对应文中的 $\sigma=2,\ y=|A|,\ N=D$，恰有 $y\ge N^\sigma$。正负相位可取共轭，求和区间的开闭端点差至多两项。对 $D^2/2<|A|<D^2$，由 (7) 的 $O(\sqrt D)$ 也满足此界。代入 $|A|\le DR/4$，(6) 的高频贡献为 $O(R^{11/30}D^{1/6})$。按块是几何级数，总贡献

$$
 \ll R^{11/30}m^{1/12}=m^{9/20}k^{-11/30}.
$$

由 (3) 这至少为常数倍的 $k$，故 $m\gg k^{82/27}$。

一般地，对任何满足该定义的指数对 $(\kappa,\ell)$ 且 $\kappa<\ell$，相同推导给出
$$
 k\ll R^\kappa m^{(\ell-\kappa)/2},\qquad
 m\gg k^{2(1+\kappa)/(\ell+\kappa)}.
$$
这里求和时 $D^{\ell-\kappa}$ 的指数为正，相当于几何级数。先把 $m$ 限在所声称的幂界以内即可保证 $\log k$ 和 $\lambda$ 同阶。所有隐常数均允许依赖所取的固定指数对。使用带 $\varepsilon$ 的指数对时必须将损失一并带入。

## 5. 间距结论和范围

对整除 $M_m$ 的每个素数幂，取两个承载项作差，它整除 $d+i-j\in(d-k,d+k]$ 中一项。由[方向筛的单区间上界](erdos677-cofactor-sieve.md)，

$$
 (m/k)^k\le M_m\le L_{2k}\binom{d+k}{2k}
 \le (4e d/k)^{2k}.
$$

故 $d\ge\sqrt{km}/(4e)$，代入即得 (1)、(2) 的间距界。若用 $m\le k^3$，则 $\lambda\le2\log k$。若 $m>k^3$，从 $d\ge\sqrt{km}/(4e)$ 直接得到更强结论。同样，$M_m\mid M_n$ 时由中心比至多 $4$ 得 $n\ge m/4-3(k+1)/8$。以上结果也适用于右段长度至少 $k$，只需先取其前 $k$ 项。

本页未重新运行候选枚举。依赖的全长度起点下界、解析求和与常数推导尚未形式化。经典指数对只用于 (2)，式 (1) 没有使用其隐常数。原问题仍未证明。

## 6. 保留共线频率的共同相位，降低显式门槛

**加强。** 式 (1) 在 $\lambda\ge2048$ 时已经成立。若 $\lambda\ge4096$，还有

$$
 \boxed{\quad m>\frac{k^3}{2^{20}\lambda^2},\qquad
           d>\frac{k^2}{2^{10}\,4e\,\lambda}.\quad}                \tag{9}
$$

两条界都可分别在 $\log k$ 达到相应门槛时将右端的 $\lambda$ 换为 $2\log k$。如 §1 所述，先设 $m\le k^3$，从而 $\log k\ge\lambda/2\ge1024$。该节用到的[显式方向筛](erdos677-cofactor-sieve.md)只要求 $\lambda\ge32$ 和 $k\ge32$，故仍有 $m>k^2$，(3) 也仍然成立。保留同一个 $h=\lfloor k\lambda/4\rfloor$，于是 $D\ge512k$。

### 中点和频率范围

取 $\xi=m+k/2,\ \eta=n+k/2$。将 (4) 的例外条件改为存在整数 $(a,b)\ne(0,0)$ 满足

$$
 |a|,|b|\le D/(2k),\qquad |a\xi+b\eta|<D/2 .
$$

此时对所有 $c\ge D$ 的实际命中都有
$|au+bv|c=|a\xi+b\eta+a(i-k/2)+b(j-k/2)|<D$，故例外尾部的 (5) 完全保留。

在非例外块中，允许整数 $1\le H\le 1+D/(2k)$。每个实际命中都满足 $\xi/c,\eta/c$ 离整数至多 $k/(2D)$。对这样的自变量 $z$，取离零最近的代表，记 $w=\pi H|z|$，则 $w<0.251\pi$。由
$\sin w\ge w-w^3/6$ 得 $(\sin w/w)^2>4/5$（在零取连续值）。由核的正弦比公式 $K_H(z)\ge4H/5$。所以

$$
 N_D\le\frac{25}{16H^2}
 \sum_{|a|,|b|<H}\omega_{ab} T_D(a\xi+b\eta),\qquad
 \omega_{ab}=(1-|a|/H)(1-|b|/H).                                \tag{10}
$$

这里先由非负性把 $c$ 放宽到所有整数，再展开乘积，整和为实数。此时的频率可以是半整数，(7) 对任意实频率适用。

### 前段的低频全部共线

先取 $D\le k^{6/5}$，
$H=1+\lfloor D/(2k)\rfloor$。满足 $|a\xi+b\eta|\le100 D H^2$ 的指标全部在同一条过原点的直线上。事实上，任意两个此类指标的行列式满足

$$
 |ab'-a'b|\,\xi\le200 D H^3\le200D^4/k^3\le200 k^{9/5}<m,
$$

所以行列式为零。若只有零向量，其贡献仅 $D$。否则取该直线的本原整数向量 $(a_0,b_0)$，选符号使 $A_0=a_0\xi+b_0\eta>0$。由非例外性和该向量可通过约分得到，
$\tfrac12\le\alpha=A_0/D\le100 H^2$。

将范围内**整条线**的频率一起计算，包括线上可能超过上述门槛的频率。令

$$
 V(z)=\sum_{|ta_0|,|tb_0|<H}\omega_{ta_0,tb_0}e(tz).
$$

它周期为 $1$，均值为 $1$，并且非负。具体地，取 $ra_0+sb_0=1$，则

$$
 V(z)=\int_0^1K_H(rz+b_0w)K_H(sz-a_0w)\,dw .
$$

展开积分时只保留 $ab_0=ba_0$ 的项。又 $|V'|\le2\pi H^2$，因此整条线的总贡献满足

$$
 \begin{aligned}
 \sum_{D\le c<2D}V(A_0/c)
 &\le \int_D^{2D}V(A_0/x)\,dx+\pi H^2\alpha\\
 &\le \frac{4D}{\alpha}\lceil\alpha/2\rceil+100\pi H^4
 <8.01 D .
 \end{aligned}
$$

第一步对每段 $[c,c+1]$ 用相位变化量乘导数上界，变化量相加为 $\alpha/2$。第二步换元到 $[\alpha/2,\alpha]$，用非负性和均值。最后用 $\alpha\ge1/2$ 及 $H^4/D\le D^3/k^4\le k^{-2/5}$。

其余绝对值至多 $D^2/2$ 的频率均有绝对值大于 $100 D H^2$，由 (7) 合计至多 $0.16D$。故在 (10) 中，整条线与线外这些低频合计对 $N_D$ 贡献至多

$$
 (25/16)(8.01+0.16)D/H^2\le52 k^2/D .
$$

### 后段与全部高频

当 $D> k^{6/5}$，取回 $H=1+\lfloor D/(8k)\rfloor$。非例外性使任意两个频率相差至少 $D/2$，因为指标差仍在新例外条件的范围中。因此 (8) 证明中的低频部分原样适用，(10) 的前置常数也不大于 (6) 的常数。合计对 $N_D$ 贡献至多 $6144(k^2/D)(1+\log(D/k))$。

两段尚未计入的高频均有 $D^2/2<|A|\le D(R+1)$，由 (7) 每项至多 $64\sqrt{R+1}$。用 $\sum_{|a|,|b|<H}\omega_{ab}=H^2$，每块对 $N_D$ 的高频贡献至多 $101\sqrt R$。

前段的 $52k^2/D$ 求和至多 $104k^2/h\le417k/\lambda$。从 $D>k^{6/5}$ 开始，后段低频求和至多

$$
 12288 k\,\frac{2+(\log k)/5}{k^{1/5}}<0.001k,
$$

其中用到 $(2+\log z)/z$ 在 $z\ge1$ 递减及 $\log k\ge1024$。非空块数至多 $1+\log_2((m+k)/h)\le1.5\lambda$。结合 (3)、(5) 得

$$
 0.32k<(417/\lambda+0.003)k+152\lambda\sqrt R .
$$

当 $\lambda\ge2048$ 时，推出 $\lambda\sqrt R>k/2048$。当 $\lambda\ge4096$ 时，推出 $\lambda\sqrt R>k/1024$。再用 §5 的间距不等式即得本节结论。
