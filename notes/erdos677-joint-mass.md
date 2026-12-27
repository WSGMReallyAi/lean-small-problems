# Erdős 677 的双向格集质量界

取 $k\ge2,\ n\ge0,\ m\ge n+k$，假设两段长 $k$ 的最小公倍数满足 $M_m\mid M_n$。沿用[分层估计](erdos677-multiscale.md)的 $H=\log m,\ L=L_k,\ g_z=\gcd(m+i,n+j),\ U_z=g_z/\gcd(g_z,L),\ w_z=\log U_z/H$，其中 $z=(i,j)\in[k]^2$。以下是纸笔推导，隐常数绝对。

**结论。** 对所有格集 $S$ 同时有
$$
 \boxed{\quad\left|\sum_{z\in S}w_z-\frac{|S|}{k}\right|
 \ll \frac{k\sqrt{|S|}}{\sqrt H} .\quad}             \tag{1}
$$
特别地，$U_z=1$ 的格至多 $O(k^4/H)$ 个。由 $U_z$ 两两互素，至多再去掉 $\pi(k)$ 格，每个余格都能选到互不相同的素数 $p>k$。因此 $H/k^2\to\infty$ 足以推出占用率趋于一，且 $\sum_z |w_z-1/k|/k\ll k/\sqrt H$。相较[互素因子 §5](erdos677-packets.md)的高度条件，去掉了 $\log k$ 因子。更重要的是下界误差也随格数减少。若某个非空 $S$ 满足 $\sum_S w_z\le(1-\eta)|S|/k$，$0<\eta\le1$，则 $H\ll k^4/(\eta^2|S|)$。这些都由 (1) 解二次不等式或分别取正负偏差集得到。

## 1. 同一辅助式在大点不消失的两种证明

令 $B_a(Z)=\binom{Z+k}a,\ T=B_k(X)$。由[单向整除时的小系数](erdos677-packets.md) §5，写 $b_0=M_n/M_m$，可取正整数 $T_m,T_n\mid L$ 使 $kT_m B_k(m)=M_m,\ kT_n B_k(n)=M_n$。因此
$$
 A T(m)=B B_k(n),\quad T(m)\mid M_m,\qquad
 A:B=b_0 T_m:T_n\quad\text{取既约比}.
$$
有 $1\le A<B\le L\le4^k$ 和 $B\mid L$。不需要 $A\mid L$。选择 $X$ 侧的 $T$ 正是为了保留这些整除关系。

取形如
$$
 G=\sum_{\ell,a,b} c_{\ell ab}\,T^\ell B_a(X) B_b(Y),\quad
 0\le a,b<k,\quad \ell\ge0,\quad c_{\ell ab}\in\mathbb Z
$$
的非空有限和，合并同指标并略去零项。记 $D=\max(k\ell+a+b)$，$J=\log(2+\max |c_{\ell ab}|)$。则
$$
 H\ge C_1 k(k+J+D)\quad\Longrightarrow\quad G(m,n)\ne0 .     \tag{2}
$$

**由全表交数证明。** 若 $D=0$ 显然。否则若 $G(m,n)=0$，因 $\deg_Y G<k$ 且各项最高次单项式互异，由[全表交数预算 §1](erdos677-extra-rows.md) 的 (2)、(3) 及 $M_m=L\prod_z U_z$ 得
$$
 kH-\log((k-1)!\,L)\le\sum_z\log U_z
 \le k^2J+O\left(k^2(D+k)+k\sum_z r_z\right)
 \le k^2J+O(k^2(D+k)).
$$
这里 $r_z$ 是 $G$ 和 $A T-B B_k(Y)$ 在格上的交数。取绝对常数 $C_1$ 充分大即得矛盾。以下主证明只需这一版本。

**独立对照，无穷远处的证明。** 此法还能把 (2) 中的 $D$ 换成 $\log(D+2)$。令 $\xi=(A/B)^{1/k}\in[1/4,1)$。夹住几何平均得 $|n-\xi m|\le k$。在上述高度下 $\xi$ 的次数为 $k$。否则最小多项式次数 $d<k$，其各根模长均为 $\xi$，由常数项知 $\xi^d$ 有理。于是 $B/A$ 是 $e=k/\gcd(k,d)>1$ 次有理幂，写为 $(v/u)^e$，其中 $v^e=B\le4^k$。用[分数次幂余项 §2 式 (6)](erdos677-fractional-tail.md) 得 $H\ll k\log(2k)$，矛盾。具体地，该式只要求乘积比为 $(v/u)^e$，其参数满足 $D_{\rm tail}\le e^{2k/e},\ W\le k^{k/e}$，再用 $m\le4(n+k)$ 即可。

写 $d=uk+r,\ 0\le r<k$，令 $K_d=r!$ 若 $u=0$，否则 $K_d=(k!)^{u-1}(k+r)!$。当 $k\ell+a+b=d$，$K_d/((k!)^\ell a!b!)$ 是至多 $3^{2k}$ 的正整数，因 $a+b$ 只能为 $r,r+k$。且 $K_d/K_{d-1}\le2k$。所以 $K_D$ 倍的最高次齐次部分在 $(1,Z)$ 取值为非零整多项式 $R(Z)$，次数小于 $k$。每个 $b$ 在顶层唯一确定 $\ell,a$。由 $B Z^k-A$ 与 $R$ 的非零整数结式，以及各共轭处 $|R|\le\exp(O(k+J))$，
$$
 |R(\xi)|\ge\exp(-O(k(k+J))).
$$
而 $K_D G(m,n)/m^D$ 与 $R(\xi)$ 的差至多 $\exp(O(k+J+\log(D+2)))/m$。确实每项去掉阶乘后，除以其次数对应的 $m^d$，得到 $b$ 个 $\xi+O(k/m)$ 和 $d-b$ 个 $1+O(k/m)$ 的积，误差至多 $O(5^k(D+1)k/m)$。低次项再乘 $(2k/m)^{D-d}$ 的上界，项数至多 $(D+1)k^2$。故 (2) 成立。

## 2. 同一局部坐标及其逆矩阵

设 $q=L^3,\ t=T/q$。在曲线 $A T=B B_k(Y)$ 上，以 $t$ 在每个 $(-i,-j)$ 展开，得到
$$
 X=X_i(t),\quad Y=Y_j(t),\qquad B_k(X_i)=qt,\quad B_k(Y_j)=qAt/B .
$$
设 $E(t)$ 为行指标 $z$、列指标 $(a,b)$，条目 $B_a(X_i(t))B_b(Y_j(t))$ 的方阵。则 $E,E^{-1}$ 都是整数幂级数矩阵，任一 $t^h$ 系数的绝对值至多 $\exp(O(k(h+1)))$。

为验证，$B_a(-i+Lx)$ 是整系数多项式，由 Vandermonde 展开和 $\binom{Lx}r=(L/r)x\prod_{v=1}^{r-1}(Lx/v-1)$ 即得。次数 $h$ 系数至多 $\exp(O(k(h+1)))$，可直接按 $h$ 个一次因子和其余常数展开并除以 $a!$，用 $k^a/a!\le e^k$。设 $C_i=LB_k'(-i)=\pm L/(k\binom{k-1}{i-1})$，为非零整数且整除 $L$。则
$$
 B_k(-i+LC_i x)/C_i^2=x+\sum_{h\ge2}d_hx^h
$$
系数仍满足上述界。右端目标为 $qt/C_i^2$ 或 $qAt/(B C_i^2)$，系数为绝对值 $\exp(O(k))$ 的整数。递推反演得到整数级数，第 $h\ge1$ 项至多 $\exp(O(kh))$。具体地，若 $|d_j|\le R^{j-1}$，$R=\exp(O(k))$，Lagrange 反演给出逆级数第 $h$ 项的上界
$$
 h^{-1}[x^{h-1}]\left(1-\sum_{j\ge2}(Rx)^{j-1}\right)^{-h}\le(8R)^h
$$
（在 $x=1/(4R)$ 估计）。代入 $B_a$ 后按正整数分拆为有序和展开，至多引入 $2^{O(h)}$ 因子。$E(0)$ 为两个重排行的 Pascal 矩阵之张量积，逆为带符号二项式矩阵的张量积，整数且条目至多 $4^k$。对 $I+E(0)^{-1}(E(t)-E(0))$ 作几何级数反演，仍由有序和计数、每次矩阵乘法至多 $k^2$ 项得所述界。

在素数 $p$ 处写 $l=v_p(L),\ e=v_p(g_z)$。当 $e>4l$ 时，真实点就在上述级数的收敛分支。确实 $v_p(T(m))\ge e-l$，且更精确地当 $e>l$ 时 $v_p(T(m))=v_p(m+i)-v_p(k\binom{k-1}{i-1})$，由其他因子的赋值等于相应差值的赋值得到。因此下文统一要求 **$e>4l$** 才使用级数。此时 $t(m)\in p\mathbb Z_p$，两个缩放变量 $(m+i)/(LC_i),(n+j)/(LC_j)$ 都在 $p\mathbb Z_p$；左边为 $x+O(x^2)$ 的整系数式在该盘内单射，故确为该分支的值。

## 3. 在指定格集设零点或极点

令 $\delta=|S|/k^2$，取整数 $s\ge1$，$u=\lceil s\delta\rceil$。声称
$$
 H\ge C_2 k^2(1+s+\delta s^2)
 \quad\Longrightarrow\quad
 \left|\sum_S w_z-|S|/k\right|\ll k/s .                         \tag{3}
$$
以下两次都用同一抽屉估计。若整矩阵有 $N$ 列、$r$ 行，$N-r\ge k^2$，$N\le(s+2)k^2$，$r\le s|S|$，条目至多 $\exp(O(ks))$，则有非零整数核向量，最大绝对值的对数为 $O(k(1+\delta s^2))$。把各未知数取在 $[0,B_0]$ 内，输出至多 $(3NB_0\exp(O(ks)))^r$ 种，取 $\log B_0$ 为上述量的充分大常数倍后作差即得。

**上界。** 取 §1 的 $G$，保留所有层 $0\le\ell\le u$，共 $(u+1)k^2$ 个未知数。在 $S$ 各格令 $G$ 的前 $s$ 项为零，系数由 $E(t)$ 与 $(qt)^\ell$ 相乘得到。抽屉估计适用，且 (2) 保证 $G(m,n)\ne0$。对 $p\mid U_z,\ z\in S$，若 $e>4l$，则 $G(m,n)$ 的赋值至少为 $s(e-4l)$。否则这一不等式自动成立。各 $U_z$ 互素，故
$$
 \prod_S U_z^s\le L^{4s}|G(m,n)|,\qquad
 \log|G(m,n)|\le (u+2)kH+O(k(1+s+\delta s^2)).
$$
第二式直接逐项用 $B_a(m)\le(m+k)^a$。于是得到 (3) 的上界。

**下界。** 仅需考虑 $s\delta\ge2$。令 $r_0=\lfloor s\delta\rfloor-1$。在 $S$ 各格任指定 $s$ 项负次 Laurent 系数，其余格负次系数为零，合成列向量 $b(t)=\sum_{v=1}^s b_v t^{-v}$。取
$$
 \sum_{v=1}^s c_v t^{-v}=[E(t)^{-1}b(t)]_{<0},\qquad
 R(X,Y)=\sum_{v=1}^s (q/T)^v\sum_{a,b}(c_v)_{ab}B_a(X)B_b(Y).
$$
则 $R$ 在全部格的负次系数恰为指定值。强制 $c_1,\ldots,c_{r_0}$ 全零，只需 $r_0 k^2$ 个方程，未知数为 $s|S|$，差至少 $k^2$。由抽屉估计可选非零 $b(t)$，且各 $c_v$ 的条目至多 $\exp(O(k(1+s+\delta s^2)))$。$T^sR$ 正是 (2) 的类型，系数多出的 $q^v$ 也满足同一界。因逆变换在负次部分可逆，它非零，故 $R(m,n)\ne0$。

在每个 $p$ 处，$T(m)\mid M_m=L\prod_z U_z$。若 $p$ 属于 $S$ 内某格，$R(m,n)$ 的分母指数至多 $s(l+v_p(U_z))$。若不属于任何格则至多 $sl$。若属于 $S$ 外某格且 $e\le4l$，则至多 $4sl$。余下情形由 §2 的收敛展开，因无负次项而为 $p$ 进整数。故
$$
 (L^{4s}\prod_S U_z^s)^{-1}\le |R(m,n)| .
$$
另一方面 $\log T(m)\ge kH-O(k\log(2k))$，$v\ge r_0+1$，所以
$$
 \log|R(m,n)|\le (1-r_0)kH+O(k(1+s+\delta s^2)+sk\log(2k)).
$$
合并并除以 $sH$ 得下界。若只向补集使用上界，参数中的 $\delta$ 会变为 $1-\delta$，无法得到小格集的同等精度。

最后先设 $H\ge C k^2$，令 $R_0=H/k^2$，对非空 $S$ 取 $s=\lfloor c\min(R_0,\sqrt{R_0/\delta})\rfloor$。取绝对常数 $c>0$ 充分小，再取 $C$ 充分大，就满足 (3) 且取整至多损失一倍。代回得到
$$
 \left|\sum_S w_z-|S|/k\right|\ll k\sqrt{|S|/H}+k^3/H.
$$
当 $|S|H\ge k^4$ 时第二项不超过第一项。若 $|S|H<k^4$，负偏差直接由 $|S|/k\le k\sqrt{|S|/H}$ 控制。正偏差可用[全表交数预算 §3 式 (4)](erdos677-extra-rows.md)，给出的正是所需第一项，且无高度限制。若 $H<Ck^2$，负偏差同理由 $|S|/k\le\sqrt C k\sqrt{|S|/H}$ 控制。这样 (1) 对所有高度成立。

本页仅给出必要条件，尚未由这些质量限制推出全部碰撞矛盾。主证明依赖所引交数笔记、平面 Bézout 定理和 Lagrange 反演。独立的无穷远证明另用一元结式的乘积公式和所引余项笔记。与 [Kapre 命题 5](erdos677-literature.md) 等辅助多项式方法的重合范围尚需进一步比对。
