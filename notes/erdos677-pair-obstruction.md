# Erdős 677 的两个中心对在同一倍高带内不能同时通过严格读数

**结论（纸笔）。** 固定 $k\ge5$ 及互素正整数 $A<B$，$AB\mid\operatorname{lcm}(1,\ldots,k-1)$。沿用[候选数与共同精度](erdos677-count-read.md)的严格五系数条件 $\mathcal C_*$。在每个 $T\le Y\le 2T$、$T\ge k^{24}$ 的闭带中，至多有一对整数 $X>Y$ 满足 $1<X/Y<\xi=(B/A)^{1/k}$ 及 $\mathcal C_*$。这里不用同一周期剩余类、同一公因数或完整碰撞。关键整数关系在 §2。

因此[二阶选行](erdos677-bent-rows.md)的两条独立整数行所给的两种有理方向在该带中不可能同时通过。本文独立证明唯一性，选行另见所引文，仍未排除唯一的候选。更换 $A,B$ 后须重新计数。

## 1. 候选与解析曲线的距离

取 $h=k^2,\ m=(h-1)/3,\ r=\xi^2,\ M=m(\xi-\xi^{-1})/2$。本页 $m$ 用作二阶矩。由 Rosser–Schoenfeld 定理 12（另见 [Broadbent 等式 (3.20)、(3.23)](https://arxiv.org/pdf/2002.11068#page=12)），
$$
 \log \operatorname{lcm}(1,\ldots,k-1)<1.03883(k-1)<\tfrac32 k\log2,
$$
故 $1<r<8$。定义
$$
 \phi(y)=\exp\left(\frac1k\sum_{i=1}^k\log(1-\tau_i^2y)\right),\qquad
 \tau_i=k+1-2i,
$$
其中对数由零点处幂级数定义。$P(y)=\prod_{i=1}^{\lfloor k/2\rfloor}(1-\tau_i^2 y)$ 满足 $\phi(y)=P(y)^{2/k}$（正实小 $y$）。对候选设 $y=Y^{-2}$，$B_*=(X/Y)^2$。由前篇 §2 式 (1) 和 §4 取对数的估计，令 $z_0=k(k^2-1)/(6Y^2)$，有
$$
 |XY-\xi Y^2+M|\le4M/Y,\qquad
 \left|\log\frac{B_*\phi(y/B_*)}{r\phi(y)}\right|
 \le 12z_0^5/k . \tag{1}
$$
第二式直接由 $\left|\log[P(y)/((X/(\xi Y))^kP(1/X^2))]\right|\le 6(1-r^{-1})z_0^5$ 得出。

令 $B(y)$ 满足
$$
 B(y)\phi(y/B(y))=r\phi(y),\qquad B(0)=r,\qquad L(y)=\sqrt{B(y)},\quad L(0)=\xi .
$$
当 $|y|\le1/(10h)$ 时，$B,L$ 都解析，$|B|<12,\ |L|<4$。确实由对数级数有 $|\phi(v)-1|\le h|v|/(1-h|v|)$。在 $|B-r|=r/2$ 上，方程左减右与 $B-r$ 的差至多 $1/8+r/9<r/2$。由 Rouché 定理仅有一个单根落在圆内，故解析，平方根也可取解析分支。小正实 $y$ 时根为正实。实函数 $\log(B\phi(y/B))$ 对 $B$ 的导数至少 $1/B$，因此由 (1) 及中值定理
$$
 |B_*-B(y)|\le144z_0^5/k\le h^7 y^5,\qquad
 |X/Y-L(y)|\le h^7 y^5. \tag{2}
$$

## 2. 一个有固定分母的量

反设有两对不同的候选，以 $Y_1<Y_2$ 排序。同一 $Y$ 下 $X$ 唯一，由 (1) 即见。同一方向由 $\lfloor q\sqrt U\rfloor=Y$ 确定唯一高度，因此两方向不同。写
$$
 z=Y_2/Y_1\in(1,2],\quad \epsilon=(Y_1Y_2)^{-1}\le h^{-24},
 \quad S=z+z^{-1},\quad l=z-z^{-1},\quad v=r+r^{-1}-2,\quad t=l^2.
$$
定义两个行列式和两个和式
$$
 \begin{aligned}
 D&=X_2Y_1-X_1Y_2,& J&=X_2Y_1+X_1Y_2,\\
 E&=(X_2^2-m)(Y_1^2-m)-(X_1^2-m)(Y_2^2-m),&
 W&=X_1^2+Y_1^2+X_2^2+Y_2^2 .
 \end{aligned}
$$
取
$$
 \begin{aligned}
 F&=EJ-\frac{8(h-4)}{15}DW,\\
 I&=DF-\frac{64(h-16)(h-4)}{105(h-1)^2}D^4
        -\frac{27(h-9)}{28(h-4)}E^2
        +\frac{32(h-4)(3h-13)}{105}D^2 .
 \end{aligned} \tag{3}
$$
这里 $D$ 是非零整数，$3E$ 是整数，故
$$
 1260(h-1)^2(h-4) I\in\mathbb Z. \tag{4}
$$
下文证明 $I<0$ 且绝对值小于这个分母的倒数。对 $F$ 不要求非零。

## 3. 为什么同时取这四项

先在解析曲线上进行，把 $X_i/Y_i$ 换为 $L(1/Y_i^2)$，相应的量加上横线。记 $y_1=z\epsilon,\ y_2=\epsilon/z,\ B_i=B(y_i),\ L_i=L(y_i)$，有
$$
 \begin{aligned}
 \bar D&=(L_2-L_1)/\epsilon,\qquad \bar J=(L_2+L_1)/\epsilon,\\
 \bar E&=(B_2-B_1)/\epsilon^2-m[(B_2-1)z-(B_1-1)/z]/\epsilon,\\
 \bar W&=[(B_2+1)z+(B_1+1)/z]/\epsilon .
 \end{aligned} \tag{5}
$$
这里固定 $r,z$，用 $\epsilon$ 作展开变量。

各系数可按如下公式直接复核。由 $\tau_i$ 的幂和有
$$
 \begin{aligned}
 \phi(y)&=1-my-by^2-cy^3-dy^4+O(y^5),\\
 b&=2(h-1)(h-4)/45,\qquad c=2(h-1)(h-4)(29h-149)/2835,\\
 d&=2(h-1)(h-4)(254h^2-2995h+10301)/42525.
 \end{aligned}
$$
例如令 $\phi_j$ 为第 $j$ 个系数，$\phi_0=1$，则 $j\phi_j=-\sum_{a=1}^j\phi_{j-a}(\sum_i\tau_i^{2a})/k$。令
$$
 \begin{aligned}
 B(y)&=r+a_1 y+a_2 y^2+a_3 y^3+a_4 y^4+O(y^5),\\
 L(y)&=\xi(1+A_1 y+A_2y^2+A_3 y^3)+O(y^4).
 \end{aligned}
$$
逐项比较得
$$
 \begin{aligned}
 a_1&=m(1-r),& a_2&=b(1/r-r),\\
 a_3&=-b a_1/r^2+c(1/r^2-r),&
 a_4&=b(a_1^2/r^3-a_2/r^2)-2c a_1/r^3+d(1/r^3-r),\\
 A_1&=a_1/(2r),& A_2&=(a_2/r-A_1^2)/2,\qquad A_3=(a_3/r-2A_1A_2)/2 .
 \end{aligned}
$$
由 (5) 得到下表。每行的三项依次为常数、一次和二次系数。
$$
\begin{array}{c|ccc}
 & 0 & 1 & 2\\ \hline
 \bar D/(-\xi l)& A_1 & A_2 S&A_3(S^2-1)\\
 \bar E/(-l)&a_2 S&a_3(S^2-1)-ma_2&a_4 S(S^2-2)-ma_3 S\\
 \epsilon\bar J/\xi&2&A_1 S&A_2(S^2-2)\\
 \epsilon\bar W&(r+1)S&2a_1&a_2 S
\end{array} \tag{6}
$$
特别地 $D_0=\bar D(0)=Ml$，$E_0=\bar E(0)$ 满足 $E_0/D_0=(2b/m)(\xi+\xi^{-1})S$。这解释了 $\bar F$ 中负一次项的相消，因为 $4b/m=8(h-4)/15$。又有
$$
 vt=4D_0^2/m^2,\qquad (v+4)(t+4)=m^2 E_0^2/(4b^2D_0^2).
$$
因此可用 $D_0^2$ 和 $(E_0/D_0)^2$ 消去 $vt$ 与 $v+t$。具体地 (6) 给出
$$
 \frac{\bar F(0)}{D_0}
 =-\frac2{m^2}\Big[(2b^2+bm^2-2cm)vt
 +(8b^2+2bm^2-6cm)(v+t)+32b^2+10bm^2-18cm\Big].
$$
代入上式即得 $\bar I(0)=0$。再把 (6) 中的各行代入 (3)，保留一次项，得到
$$
 \boxed{\bar I'(0)=D_0^2\cdot\frac{S(r+1)}r
 \cdot\frac{(h-9)(h-4)}{330750}
 \big[(659h-70331)vt-(144h+79344)(v+t)-8496h+36144\big].} \tag{7}
$$
由于 (3) 中只有 $\bar J,\bar W$ 带一阶极点，表中不需要三次以上的项。

由 (1)，$|D-D_0|\le16M/Y_1<1/2$，故 $|D_0|\ge1/2$。这一步保证即使 $z$ 贴近 $1$，下界仍然一致。有 $0\le v<49/8<25/4,\ 0\le t\le9/4$。方括号的表达式对 $v,t$ 分别仿射，在 $[0,25/4]\times[0,9/4]$ 四个角均小于 $-400h$，因此整个矩形上成立。因 $(h-9)(h-4)>h^2/2$，这给出
$$
 \bar I'(0)<-h^3/4000 . \tag{8}
$$

## 4. 解析余项与读数造成的偏差

在 $|\epsilon|=1/(20h)$ 的圆周上，用 (5) 与 §1 的上界有
$$
 |\bar D|\le200h,\quad |\bar E|\le20000h^2,\quad
 |\bar J|\le200h,\quad |\bar W|\le1500h .
$$
所以 $|\bar F|\le 5\cdot10^6h^3$。式 (3) 中 $D^4,E^2,D^2$ 三项系数的绝对值依次至多 $1,1,h^2$，故 $|\bar I|\le 4\cdot10^9h^4$。由 (6) 及上述消去，$\bar D,\bar E,\bar F,\bar I$ 在零点均无极点，这四个模长界也适用于圆内。Cauchy 估计给出，对实际 $0<\epsilon\le h^{-24}$，
$$
 |\bar I-\epsilon\bar I'(0)|\le 4\cdot10^{12}h^6\epsilon^2,\qquad
 |\bar I|\le 2\cdot10^{11}h^5\epsilon . \tag{9}
$$

令 $\Delta$ 表示实际值减解析曲线上的值。由 (2)，$B_i,L_i$ 各自的偏差至多 $32h^7\epsilon^5$。代入 (5) 得
$$
 |\Delta D|,|\Delta J|\le64h^7\epsilon^4,\quad
 |\Delta W|\le96h^7\epsilon^4,\quad
 |\Delta E|\le100h^7\epsilon^3 .
$$
实际及曲线上均有 $|J|\le10/\epsilon,\ |W|\le75/\epsilon$，两种 $D,E$ 的绝对值分别至多 $201h,21000h^2$。逐因子替换，利用 $h\epsilon\le1$，
$$
 |\Delta F|\le2\cdot10^6 h^7\epsilon^2,\qquad
 |\Delta I|\le 5\cdot10^9 h^8\epsilon^2 .
$$
例如 $\Delta F$ 的四项分别用 $|\Delta E|\,|J|$、$|\bar E|\,|\Delta J|$、$h|\Delta D|\,|W|$ 和 $h|\bar D|\,|\Delta W|$。再对 $DF,D^4,E^2,D^2$ 依次作差即可。

由 (8)–(9)，$|I-\epsilon\bar I'(0)|\le 5\cdot10^{12}h^8\epsilon^2<h^3\epsilon/4000$，所以 $I<0$。同时 $|I|\le 3\cdot10^{11}h^5\epsilon$，因 $h\ge25,\ \epsilon\le h^{-24}$ 而有 $1260(h-1)^2(h-4)|I|<1$，与 (4) 矛盾。

## 5. 不同高度之间的绝对幂次间距

仍固定 $k,A,B$，不再假设 $Y_2\le2Y_1$。对任意三对不同候选，按高度排序，若 $Y_1\ge k^{24}$，则
$$
 \boxed{Y_3>Y_1^{3/2}/k^9\ \ge\ Y_1^{9/8}.} \tag{10}
$$
若 $\xi\le5/4$，(10) 左端可以换成 $Y_2$。更一般的判据见下文。

先研究一对候选 $Y_1<Y_2$，令 $z=Y_2/Y_1>1,\ y=Y_1^{-2}$，沿用 $\epsilon=y/z$。只看
$$
 Y_2\le Y_1^{3/2}/k^9,\qquad\text{即}\quad y z^4\le h^{-18}.
$$
式 (5)–(7) 仍是恒等式。由 (1) 有 $|D-D_0|\le8Mz/Y_1<1/2$，所以仍有 $|D_0|\ge1/2$。以下追踪 $z$ 在余项中的次数。

在 $|\epsilon|=1/(10hz)$ 上，仍有 $|y_i|\le1/(10h)$。由 (5) 和 (3) 得
$$
 \begin{aligned}
 |\bar D|,|\bar J|&\le80hz,\qquad |\bar E|\le2500h^2z^2,\qquad |\bar W|\le260hz^2,\\
 |\bar F|&\le230000h^3z^3,\qquad |\bar I|\le7\cdot10^7h^4z^4 .
 \end{aligned}
$$
例如 $\bar E$ 的两项上界之和为 $(2400+260/3)h^2z^2$。用 Cauchy 估计，实际 $\epsilon$ 处有
$$
 |\bar I-\epsilon\bar I'(0)|\le1.4\cdot10^{10} h^6 z^4 y^2,\qquad
 |\bar I|\le1.4\cdot10^9 h^5 z^4 y .
$$
由 (2)，两点的 $B_i,L_i$ 偏差均至多 $h^7 y^5$，所以
$$
 |\Delta D|,|\Delta J|\le2h^7 y^4 z,\qquad
 |\Delta E|\le3h^7 y^3 z^2,\qquad |\Delta W|\le2h^7 y^4z^2.
$$
此时 $|D|\le81hz,\ |E|\le2600h^2z^2,\ |J|\le8z/y,\ |W|\le26z^2/y$。如 §4 逐项作差，用 $hy\le1$ 得
$$
 |\Delta F|\le5300h^7y^2z^3,\qquad
 |\Delta I|\le6\cdot10^6h^8 y^2z^4 .
$$
例如后者的系数可取 $2\cdot230000+81\cdot5300+8\cdot81^3+6\cdot2600+4\cdot81$。

合并可知
$$
 |I|\le2\cdot10^9 h^5 z^4 y,\qquad
 |I-\epsilon\bar I'(0)|\le2\cdot10^{10} h^8 z^4 y^2 .
$$
第一式乘以 (4) 的分母至多 $2.52\cdot10^{12}h^{-10}<1$，故 $I=0$。第二式的右端严格小于 $h^3 y/8000$，因为 $1.6\cdot10^{14} h^{-13}<1$。由 (7)、$|D_0|\ge1/2$、$S/z\ge1$ 和 $(h-9)(h-4)>h^2/2$，必有
$$
 |\mathcal P(v)t-\mathcal Q(v)|<400h,\quad
 \mathcal P(v)=(659h-70331)v-144h-79344,\quad
 \mathcal Q(v)=(144h+79344)v+8496h-36144. \tag{11}
$$
这里 $\mathcal Q(v)>7000h$，故 $\mathcal P(v)>0$。特别地 $\xi\le5/4$ 时 $v\le(9/20)^2<144/659$，因而 $\mathcal P(v)<0$，这样的第二点已不可能。

一般情形，若 (10) 不成立，则 (11) 同时约束 $z_2=Y_2/Y_1$ 和 $z_3=Y_3/Y_1$，并且 $\mathcal P(v),\mathcal Q(v)$ 在两式中完全相同。因此
$$
 \left(\frac{z_3}{z_2}\right)^2
 <\left(\frac{z_3-1/z_3}{z_2-1/z_2}\right)^2
 <\frac{\mathcal Q(v)+400h}{\mathcal Q(v)-400h}<2 .
$$
这与 §§1–4 给出的 $Y_3>2Y_2$ 矛盾，得 (10)。
