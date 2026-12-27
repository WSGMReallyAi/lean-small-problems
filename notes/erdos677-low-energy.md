# Erdős 677 的中低高度平方和界

设 $k\ge2,\ n\ge0,\ m\ge n+k$，只要求 $M_m\mid M_n$，其中 $M_a=\operatorname{lcm}(a+1,\ldots,a+k)$。写
$$
 H=\log m,\qquad L_j=\operatorname{lcm}(1,\ldots,j),\qquad
 U_z=\frac{\gcd(m+i,n+j)}{\gcd(m+i,n+j,L_k)},\quad z=(i,j)\in[k]^2.
$$
**结论。** 对任意固定 $C_0>0$，若 $H\le C_0 k^2$，则
$$
 \boxed{\displaystyle
 \sum_z\left(\log U_z-\frac Hk\right)^2\ll_{C_0} k^2 H.}        \tag{1}
$$
以下为纸笔证明。核心是在辅助式上分别计算每格第零项和后续项的代价，再让极大格按真实偏差决定消失阶。第零项在全部待处理格上也可能过多，先分组处理其中一个短区间。辅助式的次数低于 $k$。无穷远斜率的满次数将由实际高度推出，无需双向整除。

令 $x_z=(\log U_z-H/k)_+$。负偏差的平方和至多 $H^2\le C_0 k^2H$。由[互素因子](erdos677-packets.md)，各 $U_z$ 两两互素、$\prod_z U_z=M_m/L_k$，且 $U_z\le n+j\le m$，所以
$$
 x_z\le H,\qquad \sum_z x_z\le\log M_m\le k\log(2m)\le2kH.
$$

## 1. 分层到第一道阈值

设
$$
 R=H/k,\quad \Lambda=1+\log(2+k^2/H),\quad
 T=C k^2/\sqrt H,\qquad T'=T\Lambda^{3/4}.
$$
$C$ 是稍后选取的充分大常数，只依赖 $C_0$。令 $N(\lambda)=\#\{z:x_z>\lambda\}$。从[分层计数 §1–2 的 (3)、(4)](erdos677-multiscale.md) 得，当
$$
 \lambda_0=A\sqrt{H\log(2+k/\sqrt H)}\le\lambda\le H
$$
时，一致有
$$
 N(\lambda)\ll k^{2/3}(H/\lambda)^{4/3}+1+k/H .                \tag{2}
$$
这里 $A$ 可先依 $C_0$ 取定。确实，取 $t=\lceil H/\lambda\rceil\le2H/\lambda$，则 $x_z>\lambda$ 蕴涵 $U_z^t>m$。写 $y=k/\sqrt H\ge1/\sqrt{C_0},\ l=\log(2+y)$。取 $A$ 充分大可使 $2H/\lambda_0=2\sqrt H/(A\sqrt l)\le k/4$。因 $u^2\log(ek/u)$ 在 $(0,k]$ 递增，
$$
 t^2\log(ek/t)\le\frac{4H}{A^2 l}\log(e A y\sqrt l/2)
 \ll H(1+\log A)/A^2 .
$$
于是满足所引两条件，得到 (2)。对足够大的 $C$，恒有 $T\ge\lambda_0$，因为 $\sqrt l/y^2$ 在上述范围有界。

对 $\min(x_z,T)^2$ 作分层积分，从零到 $\lambda_0$ 的贡献至多 $2\lambda_0\sum_z x_z\ll_{C_0} k^2H$，用到 $\sqrt l/y$ 有界。其余部分以 (2) 积分，若 $\lambda_0>H$ 则为空。得
$$
 \sum_{x_z\le T}x_z^2
 \ll_{C_0} k^2H+k^{2/3}H^{4/3}T^{2/3}+(1+k/H)H^2
 \ll_{C_0,C} k^2 H.                                           \tag{3}
$$
若 $T\ge H$ 已证毕。以下 $T<H$，故 $H>C^{2/3}k^{4/3}$，$R>C^{2/3}k^{1/3}$。特别地 $\Lambda=O(\log(2k))$ 且 $R^2/\Lambda\to\infty$，这些估计在此范围一致。代入 (2)，有
$$
 N(T)\ll C^{-4/3}R^2+1,\qquad
 N(T')\ll C^{-4/3}R^2/\Lambda+1 .                              \tag{4}
$$
若 $T'\ge H$，第二式因左端为零也成立。

## 2. 只向第一项收取低次数的代价

取常数 $\beta>0$ 足够小，取 $D=\lfloor\beta R\rfloor$，要求 $\beta C_0\le1/2$。在充分大的 $k$ 下 $\beta R/2\le D\le k/2$。我们证明存在 $\eta>0$，使下列估计对每组非负整数 $e_z$ 一致成立。记 $J_0=\#\{z:e_z>0\}$。若
$$
 J_0\le \eta R^2/\Lambda,\qquad
 \sum_z e_z(e_z-1)\le\eta R^3/k ,
$$
则
$$
 \boxed{\displaystyle\sum_z e_z\log U_z\le 2DH .}             \tag{5}
$$
$\beta,\eta$ 依次选定，只依赖 $C_0$ 和所引绝对常数。

使用[全表交数预算 §1](erdos677-extra-rows.md)的曲线 $F(X,Y)=A_\star P(X)-B_\star P(Y)$，其中 $P(X)=\prod_{i=1}^k(X+i)$，$1\le A_\star<B_\star\le L_k$ 互素，$F(m,n)=0$。取 $B_a(X)=\binom{k+X}a$，使用基
$$
 W_{ab}=\frac{L_D}{\binom{a+b}a} B_a(X)B_b(Y),\qquad a+b\le D .
$$
其首项是 $L_D X^aY^b/(a+b)!$。前面的倍率是正整数且至多 $4^D$。事实上由阶乘赋值公式，每个 $p^j\le a+b$ 对二项式赋值的贡献至多一。基函数数目 $n_*=(D+1)(D+2)/2$，首项各异。记 $G=\sum c_{ab}W_{ab}$，$c_{ab}\in\mathbb Z$，$\max |c_{ab}|\le \exp(J)$。

**大点不消失。** 令 $\xi=(A_\star/B_\star)^{1/k}\in[1/4,1)$，夹住两段几何平均得 $|n-\xi m|\le k$。现有 $H>C^{2/3}k^{4/3}$，对充分大的 $k$，$\xi$ 的次数必为 $k$。否则若其次数为 $h<k$，最小多项式的各根绝对值均为 $\xi$，常数项给出 $\xi^h\in\mathbb Q$。故 $B_\star/A_\star$ 为 $e=k/\gcd(k,h)>1$ 次有理幂，写成 $(v/u)^e$，其中 $v^e=B_\star\le4^k$。由[分数次幂余项 §2 式 (6)](erdos677-fractional-tail.md) 得 $H\ll k\log(2k)$，矛盾。这里只用到该式要求乘积比满足上述幂等式，且该式中的 $D_{\rm tail}\le e^{2k/e}, W\le k^{k/e}$，最后用 $m\le 4(n+k)$。

令 $J=R/4$。若 $G$ 非零，取其实际总次数 $d\le D$，设 $P_*(Z)=\sum_{a+b=d}c_{ab} Z^b$。这是非零整多项式，次数小于 $k$。因 $B_\star Z^k-A_\star$ 与之无公共根，整数结式绝对值至少为一。除 $\xi$ 外各根处 $|P_*|\le(D+1)\exp(J)$，故
$$
 |P_*(\xi)|\ge B_\star^{-D}((D+1)\exp(J))^{-(k-1)}
 \ge\exp\left(-kJ-O(kD+k\log(2k))\right).
$$
另一方面，
$$
 \left|\frac{d!G(m,n)}{L_D m^d}-P_*(\xi)\right|
 \le \exp\left(-H+J+O(\log(2k))\right).
$$
确实，第 $a+b=l$ 层的基函数除去 $L_D/l!$ 再除以 $m^l$，是 $a$ 个 $1+O(k/m)$ 和 $b$ 个 $\xi+O(k/m)$ 的积，与 $\xi^b$ 相差 $O(k^2/m)$，由 $D\le k$ 及当前高度即得。低次层还乘以 $d!/(l!m^{d-l})\le (k/m)^{d-l}$，总项数至多 $(k+1)^2$。取 $\beta$ 充分小，使结式里的 $O(kD)$ 至多为 $H/4$，然后取 $k$ 充分大，上述误差严格小于 $|P_*(\xi)|$。故 $G(m,n)\ne0$。

最高次归一化使首项系数恰为 $c_{ab}$，但取结式仍需支付 $B_\star^{\deg P_*}$，故这里取 $D\asymp H/k$，不能据此直接取 $D\asymp\sqrt H$。

**在格上消去指定项。** 对每格使用所引交数预算 §1 的整系数局部坐标。具体地，写
$$
 X=-i+L_k u,\qquad Y=-j+L_k v,
$$
对 $u,v$ 作依格而变的整可逆线性换元，使曲线方程形如 $w+O((w,t)^2)=0$。所得 $u(t),v(t)$ 为无常数项的整系数级数，第 $h\ge1$ 项系数至多 $\exp(O(kh))$。若 $p\mid U_z$，大点恰在该分支上，且参数满足 $\nu_p(t)=\nu_p(U_z)$。这部分不要求 $G$ 在大点消失。因此若 $G$ 在每格的前 $e_z$ 项都为零，则
$$
 \prod_z U_z^{e_z}\mid G(m,n).
$$

这些消去条件是以 $c_{ab}$ 为未知数的整系数齐次方程。按每格第 $h$ 项，从 $h=0$ 开始，对该行各条目的绝对值取上界 $M_h\ge1$。有
$$
 \log M_0\ll D\log(ek/D),\qquad
 \log M_h\ll D+kh\quad(h\ge1).
$$
第一式用格点值的绝对值至多 $4^D\binom ka\binom kb\le4^D(ek/D)^{2D}$。第二式直接用 Vandermonde 展开。平移后的 $B_a(-i+Z)$ 的系数一范数至多 $\sum_{j=0}^a\binom{k-i}j\le (D+1)(ek/D)^D$，因 $\binom Zb$ 的系数一范数至多一。代入 $L_k u(t),L_k v(t)$ 求第 $h$ 项时，至多再付 $\exp(O(kh))$，对 $h\ge1$ 可吸收 $D\log(ek/D)=O(k)$。

为避免误解，以上第二式只对 $h\ge1$ 使用。低次数时，粗略写成每一行都付 $O(k)$ 会丢失所需的第零项节省。

**抽屉估计。** 方程数 $r=\sum_z e_z\le J_0+\sum_z e_z(e_z-1)$。由 $R/k\le C_0$，取 $\eta$ 充分小得 $r\le n_*/2$。以 $0\le c_{ab}\le b_0=\lfloor\exp(J)\rfloor$ 为输入，每行输出至多 $3n_* M_h b_0$ 种。各行去掉 $\log b_0$ 后的总对数代价至多
$$
 O\left(J_0D\log(ek/D)+k\sum_z e_z(e_z-1)\right)
 \ll_{\beta}\eta R^3 .
$$
这里 $\log(3n_*)=O(D)$ 已吸收，且 $\log(ek/D)\ll_\beta\Lambda$。另一方面 $(n_*-r)\log b_0\gg_\beta R^3$，故再缩小 $\eta$ 后，输入数 $(b_0+1)^{n_*}$ 严格大于输出数。取差得到非零 $G$，全部指定项消失，且系数满足上述 $J$ 界。由大点不消失和逐项估计，
$$
 \sum_z e_z\log U_z\le\log |G(m,n)|
 \le D\log(2m)+J+D\log4+\log n_*\le2DH
$$
对充分大的 $k$ 一致成立，证明 (5)。

## 3. 分组和自适应消失阶

依次固定 $\beta,\eta$ 后，增大 §1 的 $C$，使 (4) 第二式中首项至多 $\eta R^2/(2\Lambda)$。再取 $k$ 充分大，常数项也至多此量。于是
$$
 N(T')\le \eta R^2/\Lambda,\qquad N(T)\ll R^2.
$$

**中间部分。** 对 $T<x_z\le T'$ 的格任意分组，每组至多 $\lfloor\eta R^2/\Lambda\rfloor$ 格，共需 $O_{\eta}(\Lambda)$ 组，因 $R^2/\Lambda\to\infty$。每次取 $e_z$ 为一组的示性函数，(5) 对各组给出同一上界。所以
$$
 \sum_{T<x_z\le T'}x_z^2
 \le T'\sum_{T<x_z\le T'}\log U_z
 \ll_\eta T'\Lambda D H
 \ll_{C_0} k^2H.
$$
最后用 $T'\Lambda D/k^2\le C\beta(\sqrt H/k)\Lambda^{7/4}$，而 $\Lambda^{7/4}/y$ 对 $y=k/\sqrt H\ge1/\sqrt{C_0}$ 一致有界。分组所付的对数因子在这里吸收。

**剩余大格。** 令 $S=\{z:x_z>T'\}$，$V=(\sum_{S}x_z^2)^{1/2}$。若 $V=0$ 即可结束。否则选 $0<c\le\sqrt\eta$，在 $S$ 上取
$$
 e_z=\left\lfloor c\,\frac{R^{3/2}}{\sqrt k}\frac{x_z}{V}\right\rfloor ,
$$
其余格取零。于是 $J_0\le N(T')$，且 $\sum e_z(e_z-1)\le\sum e_z^2\le c^2R^3/k$。向下取整损失至多 $\sum_S x_z$。这一项直接由 (5) 对 $S$ 的示性函数控制，无需用 $V$ 估计再吸收。再对上式的 $e_z$ 用 (5)，得
$$
 c\,\frac{R^{3/2}}{\sqrt k}V
 \le\sum_S e_z x_z+\sum_S x_z
 \le4DH .
$$
从而 $V\ll_{C_0} k\sqrt H$，与 (3) 及中间部分合并证明 (1)。所有充分大的 $k$ 条件只依赖 $C_0$。其余有界 $k$ 由 $H\le C_0k^2$ 和 $x_z\le H$ 统一增大隐常数处理，无需检查起点。

本页的纸笔证明依赖分层计数、分数次幂余项、交数预算的局部坐标和一元结式乘积公式。没有使用高处平方和界，也没有假定存在第二个碰撞。结论约束质量分配，尚未排除全部实际起点。
