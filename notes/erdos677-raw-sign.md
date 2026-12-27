# Erdős 677 的全部行、列和正反窗口的乘法独立性

设 $k\ge2,\ m\ge n+k,\ n\ge0$，令 $H=\log m$，$L_r=\operatorname{lcm}(1,\ldots,r)$，$M_u=\operatorname{lcm}(u+1,\ldots,u+k)$，$P(u)=\prod_{i=1}^k(u+i)$。只假设 $M_m\mid M_n$。由[小系数乘积比](erdos677-packets.md)有
$$
 \frac{P(m)}{P(n)}=\frac BA,\qquad
 1\le A<B\le L_k,\qquad
 \gcd(A,B)=1,\quad B\mid L_k.
$$
将下列 $6k-2$ 个正整数统记为 $N_l$，用 $l$ 标记相应的直线。
$$
 x_i=m+i,\quad y_j=n+j,\quad D_t=m-n+t,\quad S_t=m+n+k+1+t,
 \qquad 1\le i,j\le k,\quad |t|<k .
$$
对任意整数指数 $\gamma_l$，令 $R=\prod_l N_l^{\gamma_l}$，取
$$
 \mathcal H(R)=\sum_p|\nu_p(R)|\log p,\qquad
 v=\frac1k\sum_i\gamma_{x_i}.
$$
定义余下的指数 $w_l$ 和绝对值和 $T$ 如下。
$$
 a_i=w_{x_i}=\gamma_{x_i}-v,\quad
 b_j=w_{y_j}=\gamma_{y_j}+v,\quad
 w_{D_t}=\gamma_{D_t},\quad w_{S_t}=\gamma_{S_t},\qquad
 T=\sum_l|w_l|.
$$

**结论（纸笔）。** 存在绝对常数 $C,k_0$，使得对所有 $k\ge k_0$ 和 $H\ge Ck^4$，所有指数同时满足
$$
 \boxed{\displaystyle
 H T+|v|\log(AB)\ \ll\ k\,\mathcal H(R).}                           \tag{1}
$$
因此这 $6k-2$ 个数乘法独立。若 $R=1$，则 $T=0$，且 $AB>1$ 使 $v=0$，故所有原指数都为零。这里 $T$ 只计偏离全表比值的部分，例如 $\gamma_{x_i}=1,\gamma_{y_j}=-1$ 且窗口指数全为零时，$T=0,\ \mathcal H(R)=\log(AB)$。

[有符号高度 §8](erdos677-mirror-sign.md) 已在 $H\ge Ck^2$ 下处理 $v=0$ 的情形。允许 $v$ 任意大时，约去全表比值可能造成的误差同样很大。以下先在素数处控制 $w_l$ 的负部，再用正实数处的 $B/A>1$ 控制总和。为此需要每格都有足够的共同因子，这里用到更高的门槛 $Ck^4$。

## 1. 按素数分开读出格与窗口的指数

沿用[有符号高度 §7](erdos677-mirror-sign.md) 的分解。将上述仿射式视为变量 $(X,Y)$ 的函数。令 $\mathcal S$ 为曲线 $A P(X)=B P(Y)$ 上至少落在其中两条直线上的点，$r_{ol}$ 为直线 $l$ 在 $o$ 的交数，未入射取零。原格 $z=(i,j)$ 表示点 $(-i,-j)$，其四条线为 $x_i,y_j,D_{i-j},S_{i+j-k-1}$，前两条的交数均为一，后两条的交数为一或二。全部共享点的交数均至多二。每个窗口含 $k-|t|$ 个原格，至多一个切线格和一个额外共享点，故共享点的交数之和至多 $k-|t|+2$。

所引 §7.2 给出正整数 $E_o,V_l$ 满足
$$
 N_l=V_l\prod_{o\in\mathcal S} E_o^{r_{ol}},\qquad
 E_z=\frac{\gcd(x_i,y_j)}{\gcd(x_i,y_j,L_{8k})},\qquad
 \log E_o=H/k+O(k\sqrt H).
$$
这里对原格用[全表平方和](erdos677-energy.md)，格外共享点用所引 §6。各 $E_o$ 两两互素，且
$$
 \log\gcd(E_o,V_l)\ll k,\quad
 \sum_o\log\gcd(E_o,V_l)\ll k^2,\quad
 \log\gcd(V_l,V_{l'})\ll k\quad(l\ne l').
$$
第二式中至多 $k$ 个入射点各花 $O(k)$，其余点的公因数之积整除 $L_{16k}$。

视 $\{E_o,V_l\}$ 为带下标的因子族。对其中任一项 $G$，只保留其赋值严格大于其他每项的素数，令
$$
 \mathcal P_G=\{p\mid G:\ \nu_p(G)>\nu_p(G')\text{ 对所有其他项 }G'\},\qquad
 \widehat G=\prod_{p\in\mathcal P_G}p^{\nu_p(G)}.
$$
各 $\mathcal P_G$ 两两不交。若某个素数被删去，至少另有一项含它的同样高次幂，故
$$
 \log G-\log\widehat G\le\sum_{G'\ne G}\log\gcd(G,G')\ll k^2.
$$
这里 $G'\ne G$ 按下标区分。固定 $\eta=1/100$。取充分大的 $C,k_0$，则
$$
 \log\widehat E_z\gg H/k\quad\text{对所有原格},\qquad
 \log\widehat V_l\gg H\quad(l=D_t,S_t,\ |t|\ge\eta k).              \tag{2}
$$
第一式成立，因为取大 $C$ 即可使 $k\sqrt H+k^2$ 相对 $H/k$ 充分小。第二式用 $\log N_l=H+O(k)$（见所引 §4），及
$$
 \log\widehat V_l
 \ge H-(k-|t|+2)H/k-O(k^2\sqrt H+k^2).
$$
当 $H\ge Ck^4$ 时，$k^2\sqrt H\le H/\sqrt C$。

写 $M=\mathcal H(R)$，对各项令
$$
 M_G=\sum_{p\in\mathcal P_G}|\nu_p(R)|\log p,\qquad
 \lambda_G=\sum_{p\in\mathcal P_G}\nu_p(B/A)\log p .
$$
有 $\sum_G M_G\le M$。若 $\mathcal P_G$ 含 $AB$ 的某个素因子，就称该项为例外。因 $AB\le L_k^2\le 16^k$，不同例外项共 $o(k)$ 个。事实上，若有 $s$ 个不同素因子，则 $s!\le AB$，故 $s=o(k)$。这里不需要 $A\mid L_k$。

令 $f_o=\sum_l r_{ol}w_l$。逐素数有精确等式
$$
 \nu_p(R)=v\nu_p(B/A)+\sum_o f_o\nu_p(E_o)+\sum_l w_l\nu_p(V_l).
$$
这是有理数系数的线性等式，若要清分母，整体乘 $k$ 即可。分别在两类保留素数上求和，得
$$
 \begin{aligned}
 |f_z\log\widehat E_z+v\lambda_{E_z}|&\le M_{E_z}+O(kT),\\
 |w_l\log\widehat V_l+v\lambda_{V_l}|&\le M_{V_l}+O(k^2T).
 \end{aligned}                                                     \tag{3}
$$
确实，在 $\mathcal P_G$ 上其他项 $G'$ 的对数贡献之和至多 $\log\gcd(G,G')$。第一式利用各点因子互素，故仅需考虑 $V_l$ 的贡献。第二式另用 $\sum_o|f_o|\le kT$，因为每条线全部交数之和为 $k$。

## 2. 行列和含至少半数原格的窗口

若 $v<0$，将所有原指数变号，以下设 $v\ge0$。令
$$
 \theta=\frac{M+k^2 T}{H}.
$$
由 (2)、(3)，凡 $|t|\ge\eta k$ 且 $V_l$ 非例外的窗口均满足 $|w_l|\ll\theta$。凡 $E_z$ 非例外的原格均有
$$
 |f_z|\ll \frac{k}{H}\big(M_{E_z}+kT\big).                         \tag{4}
$$

固定任意两行 $i,i'$。有 $\gg k$ 个列标 $j$，使两个格的 $E_z$ 均非例外，且它们经过的窗口均有 $|t|\ge\eta k$、$V_l$ 非例外。确实，偏移过小至多删去 $4(2\eta k+1)$ 列，每个例外窗口每行至多经过一个格，加上例外格共再删 $o(k)$ 列。因各 $M_G$ 总和至多 $M$，可以选其中一列使两个格的 $M_{E_z}$ 之和 $\ll M/k$。由 (4) 和过格两窗口指数的界，
$$
 |a_i+b_j|+|a_{i'}+b_j|\ll\theta .
$$
因此任意两行的 $a_i$ 之差为 $O(\theta)$。由 $\sum_i a_i=0$ 即得 $|a_i|\ll\theta$。对任意固定列，用同一选格方法选一行，得 $|b_j|\ll\theta$。

现在任取含 $\ell=k-|t|\ge k/2$ 个原格的窗口 $l$。其中 $\gg k$ 个格的 $E_z$ 非例外，且交叉方向窗口偏移绝对值至少 $\eta k$、对应 $V_{l'}$ 非例外。这是因为每条交叉方向窗口至多穿过该线的一格，故删去至多 $2\eta k+1+o(k)$ 格。仍可选一格使 $M_{E_z}\ll M/k$。用 (4) 及已控制的行、列和交叉窗口，从 $f_z$ 中解出 $r_{zl}w_l$，因 $r_{zl}\ge1$，得到
$$
 |w_l|\ll\theta \qquad(\ell\ge k/2).                               \tag{5}
$$
此步允许 $V_l$ 本身为例外。

## 3. 短窗口只需一个带符号的端点

对每条 $\ell<k/2$ 的窗口 $l$，选其落在边列 $j=1$ 或 $j=k$ 的端点 $z_l=(i,j)$。具体地，$D_t$ 在 $t>0$ 时选 $j=1$，$t<0$ 时选 $j=k$。$S_t$ 则相反。交叉方向的窗口偏移绝对值为 $\ell-1$，从而受 (5) 控制。不同短窗口所选的端点互异，因为同方向的线不相交，而每个所选端点的另一方向窗口至少含 $k/2$ 个原格。

**端点处的精度和符号。** 对任意原格 $z=(i,j)$，写 $h_i=\max(i-1,k-i)$。只要
$$
 \nu_p(x_i)>\nu_p(L_{h_i}),\qquad \nu_p(y_j)>\nu_p(L_{h_j}),
$$
就有
$$
 \nu_p(B/A)=\nu_p(T_i/T_j)+\nu_p(x_i)-\nu_p(y_j)
 \le \nu_p(T_i/T_j),\qquad T_i=(i-1)!(k-i)!.                      \tag{6}
$$
因为对 $a\ne i$，$\nu_p(a-i)\le\nu_p(L_{h_i})<\nu_p(x_i)$，故 $\nu_p(x_a)=\nu_p(a-i)$。于是 $\nu_p(P(m))=\nu_p(x_i)+\nu_p(T_i)$，且 $\nu_p(M_m)=\nu_p(x_i)$。另一段同理，取比得到等式，利用 $M_m\mid M_n$ 得不等式。双向相等时最后一个不等式是等式，单向时无需假定两项最高赋值相同。

因 $h_i,h_j\le k-1$，两项在 $p$ 处都比 $L_{k-1}$ 多一层就足够。所有 $p\in\mathcal P_{E_z}$ 都满足 (6) 的严格门槛，因为 $p\mid E_z$ 意味着 $\min(\nu_p(x_i),\nu_p(y_j))>\nu_p(L_{8k})$。对所选的边列，$T_i/T_j=1/\binom{k-1}{i-1}$，故
$$
 \lambda_{E_{z_l}}\le0
$$
即使 $E_{z_l}$ 为例外也成立。因 $v\ge0$，(3) 第一式与 (2) 给出
$$
 f_{z_l}\ge -O\left(\frac{k}{H}(M_{E_{z_l}}+kT)\right).
$$
余下三条过格线的指数均为 $O(\theta)$，交数至多二，于是
$$
 (-w_l)_+\ll \theta+\frac{k}{H}M_{E_{z_l}} .
$$
各端点互异，故求和时只花一次 $M$。合并行、列和 (5)，得到
$$
 \sum_l(-w_l)_+\ll k\theta.                                        \tag{7}
$$

## 4. 用实数处的符号控制指数总和

由于 $v\ge0$ 和 $B/A>1$，有
$$
 H\sum_l w_l
 =\log R-v\log(B/A)+O(kT)\le M+O(kT).
$$
用 $T=\sum_l w_l+2\sum_l(-w_l)_+$ 与 (7) 得
$$
 HT\ll kM+k^3T.
$$
当 $H\ge Ck^4$ 时吸收最后一项，故 $HT\ll kM$。从逐素数的三角不等式和 $A,B$ 互素再得
$$
 v\log(AB)\le M+\sum_l|w_l|\log N_l\ll M+HT\ll kM,
$$
证明 (1)。

这条必要条件排除了在上述高度内满足任一非平凡整数幂关系的候选。原始乘积方程本身给出 $R=B/A>1$，并不会给出 $R=1$。目前仍缺少从真实碰撞推出矛盾的步骤。未枚举，尚未形式化。
