# Erdős 677　相位归一化后的最优系数规模与移动式费用

以下为纸笔推导。设 $k\ge2$，$x+k\le y$，$x\ge0$，$M_x=M_y=M$，$H=\log(y+1)$。沿用 $P=P_k,\ f_x=P(x)/M,\ f_y=P(y)/M,\ L=L_k$。取 $B/A=f_y/f_x>1$ 既约，$z=B P(x)=A P(y)$。外部输入用独立包 [MovingPolynomial](../formalizations/moving-binary-forms/MovingPolynomial.lean) 的整数及有理数点形式。本轮未重建它的依赖。§8 单独给出无需假设存在真碰撞的数值模型。

## 1　最低层的损耗正好给出新坐标

取
$$
 s=Bf_x=Af_y=\operatorname{lcm}(f_x,f_y),\qquad z/s=M.
$$
连续性给 $k!/L\mid f_x\mid(k-1)!$，另一侧相同。左端逐素数幂，因为 $q\le k$ 贡献的损耗至少为 $\lfloor k/q\rfloor-1$，右端因损耗至多为 $\lfloor(k-1)/q\rfloor$。

以 $\mathcal V=P(\{P'=0\})$ 表示临界值集合。在 $B\mathcal V\setminus A\mathcal V$ 与 $A\mathcal V\setminus B\mathcal V$ 之并任选非空、Galois 稳定的子集，设相应无重本原整式为 $F$，次数 $d$。令
$$
 G(T)=\operatorname{pp} F(sT).
$$
它的根逐个为 $w=P(\gamma)/f_x$ 或 $P(\gamma)/f_y$，其中 $P'(\gamma)=0$。这一步用真实损耗，可以逐素数看清这些代数数。

固定素数 $p$，$v=v_p$ 延拓到代数闭包，$l=v_p L$。置 $b=\max_i v(\gamma+i)$，取达到最大值的 $i$。因 $\sum_j1/(\gamma+j)=0$，最大值至少取两次，所以 $b\le l$。对 $j\ne i$ 有 $v(\gamma+j)=\min(b,v(j-i))$，即使两者相等也由最大性成立。于是
$$
 v(P(\gamma))\le l+v((i-1)!(k-i)!)\le l+v((k-1)!),
 \qquad v(w)\le 2l.
$$
由 Gauss 范数乘法性，对 $G$ 的全部根 $w$ 有
$$
 v(G(0))=\sum_w v(w)_+,\qquad
 v(\operatorname{cont}G(MT))=\sum_w\min(v(M),v(w)_+).
$$
故 $|G(0)|\mid L^{2d}$，且
$$
 v(N_G(M))=\sum_w\left(v(M-w)-\min(v(M),v(w))\right).
$$
只有 $v(w)=v(M)$ 时相应项能非零。特别地，$N_G(M)$ 与 $M/\gcd(M,L^2)$ 互素。此处 $N_G(M)=|G(M)|/\operatorname{cont}G(MT)=N_F(z)$，要求 $F(z)\ne0$。

每个根间恰有一个极值点，取根间中点 $-j-1/2$ 估计得
$$
 |P(\gamma)|\ge 2^{-k} j!(k-j)!\ge k!/4^k .
$$
故 $|w|\ge4^{-k}$，于是
$$
 \boxed{\log\|G\|_1\le 2d\log L+d\log(1+4^k)=O(dk).}              \tag{1}
$$
相比共同整数 $z$ 处的原坐标，$M$ 处实际消去了一项 $\log k$ 损失。

## 2　应用于双侧平方

对每侧令 $D_x,D_y$ 为对应被选中的临界点的本原导数因式，缺侧时取一。令
$$
 U_x=|D_x(x)|/\operatorname{cont}D_x(x+MT),\qquad
 U_y=|D_y(y)|/\operatorname{cont}D_y(y+MT).
$$
按[导数归一化](erdos677-transfer-boundary.md)得 $(U_xU_y)^2\mid N_G(M)$，这些平方因子不要求互素。令 $S=\log(U_xU_y)$，$E=\log\operatorname{cont}G(MT)$。因内容整除 $L^{2d}$，有
$$
 \log\operatorname{rad}|G(M)|
 \le \log |G(M)|-S-E+\log\operatorname{rad} L
 \le d\log M+\log\|G\|_1-S-E+\log\operatorname{rad} L .
$$
若 $G$ 为双侧全部未共享临界值组成的式子，沿 $k\to\infty,\ H/\log(2k)\to\infty$ 的假想碰撞，由[临界层定理](erdos677-critical-pairs.md)得 $S=(2-o(1))kH,\ \log M\sim kH$。外部移动式给任一固定 $0<\eta<1$，
$$
 S+E-(1+\eta)\log M\le \log\|G\|_1+\log\operatorname{rad} L+
 C(d,\eta)(1+\log\|G\|_\infty).
$$
于是得到改进的高度界
$$
 \boxed{H\ll_\eta(1+C(d,\eta))k.}                                  \tag{2}
$$
并未假设可随次数增长沿用同一个常数。

## 3　交比与判别式证明 (1) 的规模不能再降

对任意固定 $\delta>0$，任取上述 $d\ge\delta k$ 个不同根。允许任意有理射影变换 $\phi$，可看过输入再选。以 $J$ 表示变换后的本原整式，若恰有一个根变到无穷远，保留其余有限根。令 $e=\deg J\in\{d,d-1\}$，$j=\log\|J\|_\infty$。则存在只依赖 $\delta$ 的 $c_\delta>0$，当 $k$ 充分大时
$$
 \boxed{j\ge c_\delta k^2.}                                        \tag{3}
$$
故在所有有理射影坐标中，这个系数对数的最小规模恰为 $\Theta_\delta(k^2)$。

证明时，去掉可能送到无穷远的一根，再选同一侧、同一符号的根，至少剩下 $(d-1)/4$ 个。关于中心折叠后每层在该侧给出至多一个该符号的不同根。沿[临界层配对 §1](erdos677-critical-pairs.md)的下标 $a$ 从内向外排序，依次分为七个等长组，舍去不足七个的尾数。取第一、三、五、七组。各组均有 $\gg_\delta k$ 个根，相邻被选组之间的层号间隔也 $\gg_\delta k$。沿着每个间隔的后半段，$a\gg_\delta k$。公式 $|p(t+1)/p(t)|=(c+t)/(c-1-t)$ 在各层极值点给出相邻绝对值比至少 $1+c'_\delta$，其中 $c=(k+1)/2$。所以四个组各选一根 $w_i$ 后，
$$
 |w_1|\ll_\delta e^{-b_\delta k}|w_2|,\quad
 |w_2|\ll_\delta e^{-b_\delta k}|w_3|,\quad
 |w_3|\ll_\delta e^{-b_\delta k}|w_4|
$$
对某个 $b_\delta>0$ 一致成立。设 $\mu_i=\phi(w_i)$，用实射影直线的弦距
$$
 D_{ij}=\frac{|\mu_i-\mu_j|}{\sqrt{1+\mu_i^2}\sqrt{1+\mu_j^2}}\le1.
$$
交比不变给
$$
 D_{12}D_{34}\le\frac{D_{12}D_{34}}{D_{13}D_{24}}
 =\left|\frac{(w_1-w_2)(w_3-w_4)}{(w_1-w_3)(w_2-w_4)}\right|
 \ll_\delta e^{-b_\delta k}.
$$
由 $\gg_\delta k^4$ 个四元组、每对至多参与 $O(k^2)$ 个四元组，得到
$$
 \sum_{i<j} -\log D_{ij}\gg_\delta k^3
$$
（求和扩至 $J$ 的所有有限根）。写 $a$ 为 $J$ 的首项系数。其判别式是非零整数，所以
$$
 0\le \log|\operatorname{disc} J|=
 2(e-1)\left(\log|a|+\tfrac12\sum_i\log(1+\mu_i^2)\right)
 +2\sum_{i<j}\log D_{ij}.
$$
括号至多为 $\log\operatorname{Mahler}(J)+(e/2)\log2\le j+\log(e+1)+(e/2)\log2$。这里用一元 Jensen 公式或标准 Mahler 测度界。故 (3) 成立。证明不需要各个极值的精细渐近，也不依赖外部移动式。

## 4　能否用巨大换元抬高有理点，从而抵消费用

令 $h_\phi$ 是表示 $\phi$ 的本原整数矩阵最大项绝对值的对数。对 $d\ge\delta k$，有
$$
 h_\phi=O_\delta(k+j/k).
$$
用绝对对数 Weil 高度，$G$ 的根高度之和为其 Mahler 测度的对数，至多 $O(k^2)$。$J$ 的根高度之和至多 $j+\log(e+1)$。所以有三对不同的有限对应点 $(w_i,\mu_i)$ 高度和各为 $O_\delta(k+j/k)$。三组方程 $\phi(w_i)=\mu_i$ 为四个矩阵坐标上三个独立线性条件，因为不同三点到不同三点的射影变换唯一。用三阶子式给矩阵坐标，每处用三角不等式或超度量不等式后求和便得所言。故任何有限的 $q=\phi(M)$ 也只有
$$
 h(q)\le\log M+O_\delta(k+j/k).
$$

令 $q=m/n$ 既约，$n>0$。设 $P_\phi$ 是上述本原整数矩阵，$t=\gcd(P_\phi(M,1))>0$，则 $t\mid\det P_\phi$。让 $G^h,J^h$ 为通常二元齐次化，并令 $\widehat J(X,Y)=Y^{d-e}J^h(X,Y)$。由根集合与本原性有
$$
 \widehat J(P_\phi(X,Y))=c G^h(X,Y),\qquad c\in\mathbb Z\setminus\{0\}.
$$
于是 $t^d|\widehat J(m,n)|=|cG(M)|$，故
$$
 \log\operatorname{rad}|G(M)|
 \ge\log\operatorname{rad}|n^{e+1}J(q)|-\log|c|-\log n.
$$
也有反向的误差上界 $\log\operatorname{rad}|n^{e+1}J(q)|\ge\log\operatorname{rad}|G(M)|-\log t$。常数 $\log|c|\le j+O(d(1+h_\phi))=O_\delta(k^2+j)$。

因此从通用移动式直接取得、再转成对 $\log\operatorname{rad}|G(M)|$ 的下界，其右边至多为
$$
 (e-1-\eta)h(q)-C(e,\eta)(1+j)
 \le (d-1-\eta)\log M-\Omega_\delta(kj)
 \le (d-1-\eta)\log M-\Omega_\delta(k^3).                           \tag{4}
$$
这里用了[通用常数的下界](erdos677-normalized-power.md) $C(e,\eta)\ge e-1-\eta$，固定 $0<\eta<1$。只用通用估计作为黑箱才有此限制，针对本族重新证明特化估计时不能把这个常数下界直接搬过去。


沿 $H=o(k)$，(4) 在 $d\ge\delta k$ 时最终为负，单是根基不小于一已经足够。沿 $H=o(k^2)$，仍有
$$
 \log N_G(M)\ge d\log M-O(dk),\qquad
 S\le 2\log M+2\log k.                                             \tag{5}
$$
第一式因为 $|w|\le k^k L/k!\le (4e)^k$，故 $|G(M)|\ge (M/2)^d$，而 $E=O(dk)$。这里和以下渐近均要求 $H/\log(2k)\to\infty$。第二式由 $U_x\mid R_x,\ U_y\mid R_y$。因此即使按真实大小使用 $\log N_G(M)-S$ 作比较，(4) 仍小了 $\Omega_\delta(k^3)$。转移根基时的额外损失只会使这种比较更弱。

## 5　把临界值拆成小组能否抵消费用

这一节给出更强的统一边界。前述 $G$ 允许取任意非空、Galois 稳定的子组。记
$$
 \mathcal B=(e-1-\eta)h(q)-C(e,\eta)(1+j).
$$
当 $e\ge3$ 时，任意有理射影变换都有
$$
 \boxed{\log N_G(M)-\mathcal B
 \ge (1+\eta)\log M-O_\eta(k+d\log(2d)).}                          \tag{6}
$$
这里甚至没有从 $\mathcal B$ 扣去向原根基转移时的费用。若 $d=3,e=2$ 或 $d=e=2$ 且变换为仿射，(6) 同样成立。只有两根并且二者都是有限点时，任意射影自同构的高度不能由两根控制，下文另按实际换元公式处理。

若有一根送至无穷远，它是有理根，先从 $G$ 去掉这一根得到 $G_0$，其余情形 $G_0=G$。因 $N$ 对乘积相乘，$\log N_G(M)\ge\log N_{G_0}(M)$。记 $m/n=q$ 为既约表示，$n>0$，$t$ 沿用 §4。写
$$
 J^h(P_\phi(X,Y))=c_0 G_0^h(X,Y).
$$
由 (1) 对任意组都成立，取高度和最小的三对对应点，允许无穷远，其高度视为零。§4 的三阶子式证明给出
$$
 h_\phi\le 3j/d+O(k),\qquad |h(q)-\log M|\le h_\phi+O(1).
$$
第一个不等式中系数 $3/d$ 来自全体对应点高度和至多 $O(dk)+j+\log(e+1)$。仿射且 $d=2$ 时把固定的无穷远作为第三点，可用 $h_\phi\le j+O(k)$。因而当 $d\ge3$ 有界或仿射 $d=2$ 时，利用 $C(e,\eta)\ge e-1-\eta$ 和 (5) 直接得到 (6)。

**任意大 $d$ 的有限处估计。** 记 $E_0=\log\operatorname{cont}G_0(MT)$。固定素数 $p$，在代数闭包中写 $J^h$ 为 $e$ 个线性因子 $L_i$ 之积，每一对系数的最小赋值归一为零。此分解允许忽略一个单位。设 $m_i$ 为 $L_i P_\phi$ 的两个系数的最小赋值，$a_i$ 为 $L_i P_\phi\operatorname{diag}(M,1)$ 的两系数的最小赋值。则
$$
 \sum_i a_i=v(c_0)+v(\operatorname{cont}G_0(MT)),\quad
 a_i=m_i+\min(v(M),v(w_i)_+),\quad m_i\le v(\det P_\phi).
$$
第二式把该因子写成 $A_i(X-w_iY)$ 即得。最后一式右乘伴随矩阵可证。令 $b$ 是 $P_\phi\operatorname{diag}(M,1)$ 全部项的最小赋值，$b\le v(t)$。除去 $p^b$ 后有一列是本原向量，故
$$
 \min(a_i-b,a_j-b)\le v(\det(L_i,L_j)).
$$
这是因为将两行组成矩阵后作用于该本原列，再左乘伴随矩阵。取 $a_i$ 最大的一行，其他各行的 $a_j-b$ 之和便至多为全部行对的行列式赋值之和，即判别式赋值的一半。最大行本身有 $a_i\le v(\det P_\phi)+2l$。相加得到
$$
 E_0+\log|c_0|\le e\log t+\tfrac12\log|\operatorname{disc}J|
                    +\log|\det P_\phi|+2\log L.                    \tag{7}
$$

**实处估计和判别式的抵消。** 改用无穷范数距离
$$
 D(u,v)=|\det(u,v)|/(\|u\|_\infty\|v\|_\infty)
$$
表示射影点的距离，此时 $D\le2$。对每个 $w_i$ 有 $D((M,1),(w_i,1))\ge e^{-O(k)}$，由 $|w_i|\le(4e_{\rm nat})^k$、$M\gg (4e_{\rm nat})^k$ 得出，$e_{\rm nat}=\exp(1)$。经换元后 $D(q,\mu_i)\ge \exp(-O(k+h_\phi))$，因为矩阵行列式是非零整数。

置 $R=\log\operatorname{Mahler}(J)\le j+\log(e+1)$。取距离 $q$ 最近的 $\mu_i$。对 $s\ne i$ 有 $D(\mu_i,\mu_s)\le 2 D(q,\mu_s)$，这是在 $q$ 的最大模坐标处展开二阶行列式所得的三角不等式。其余 $e-1$ 根间的距离之积至多 $(e-1)^{(e-1)/2}$，因为每个点都按无穷范数归一后取 $e-2$ 次齐次 Vandermonde 矩阵，其行列式的绝对值是距离之积，而各项模均不超过一。于是
$$
 \sum_s\log D(q,\mu_s)\ge \tfrac12\log|\operatorname{disc}J|
 -(e-1)R-O(e\log(2e)+k+h_\phi).
$$
原始等式为
$$
 \log|G_0(M)|=e h(q)+e\log t+R+\sum_s\log D(q,\mu_s)-\log|c_0|.
$$
减去 $E_0$ 并用 (7)，判别式、$t$ 和 $c_0$ 全部消去，得到
$$
 \log N_{G_0}(M)\ge e h(q)-(e-2)j-O(e\log(2e)+k+h_\phi).
$$
减去 $\mathcal B$，保留 $(1-\eta)j$ 的正余量。代入 $h_\phi\le 3j/d+O(k)$ 和 $h(q)\ge\log M-h_\phi-O(1)$，当 $d$ 大于只依赖 $\eta$ 的阈值，这一余量能吸收全部 $O_\eta(j/d)$，即得 (6)。没有用估计 $\log|\operatorname{disc}J|$ 的粗上界支付第二次费用。

**两根的例外。** 当 $d=e=2$ 且允许任意射影变换时，使用直接的转移下界 $\mathcal B-\log|c|-\log n$ 代替 $\mathcal B$，则 (6) 仍成立。若 $|m|\le 5 e_{\rm nat}^j n$，则 $h(q)\le j+\log n+\log 5$，扣费后下界至多 $O(1)$。否则由首项为非零整数得 $|J^h(m,n)|\ge |m|^2/2$，由 $t^2|J^h(m,n)|=|c G(M)|$ 得 $h(q)\le\log M+O(k)+\tfrac12\log|c|$，再用 (5) 即可。此处若另能证明 $cn$ 的根基异常小而利用更便宜的转移，结论不自动适用。若 $e=1$，外部定理的下界本身非正。


## 6　严格的闭合性测试

设 $k\to\infty$，$H/\log(2k)\to\infty$ 且 $H=o(k^2)$，考虑本文明确的黑箱路线。对每一组不同临界值，以上述移动式估计根基下界，再用该组导数因子给出的平方和全部可去内容作上界。该上界为
$$
 \log\operatorname{rad}|G(M)|\le\log N_G(M)-S+\log\operatorname{rad} L.
$$
即使另证内容的根基不再收费，也仍有以下障碍。

* 若 $d\ge k/4$，(4) 与 (5) 给出的余量为 $\Omega(k^3)$。
* 若 $d< k/4$，每个临界值至多对应两个临界点，故 $\deg D_x+\deg D_y\le 2d$。两个导数因式的首项绝对值各至多 $k$，其根都在 $(-k,-1)$，因而 $S\le 2d\log(y+k)+2\log k\le(1/2+o(1))kH$。由 (6)，即使按完整 $\log N_G(M)$ 作比较，仍然留出至少 $(1/2+\eta-o(1))kH$。一次式直接用非正下界，二次式按上一节说明计费。

所以沿此高度带，不论如何选择子组和允许的有理换元，单组比较均不会得到所需严格矛盾。仅将这些比较按非负权相加也无法消掉余量。该否定结论限定于已写明的上下界，不能排除更强的根基去重、借助给定变换的特殊约分、跨组其他共同关系、针对这族根的专门外部定理或有符号消去。它也没有构造真碰撞。即使改进后的 (2) 能覆盖极高处，本身依然不能排空全部长度与高度。


## 7　所有分组同时相容的数值证书

还可以消除两个疑问。一是让 $\eta$ 随长度和分组改变，二是将不同组的根基负担放在同一套变量中。以下只检验明确列出的实数不等式系统。

把两侧全部未共享临界值按 Galois 轨道分成不交的块 $i\in I$。对每块按上文取 $G_i$，以 $U_i$ 表示对应的归一化导数因子，令
$$
 L_i=\log N_{G_i}(M),\quad S_i=\log U_i,\quad
 r_i=L_i-2S_i\ge0,\qquad r(J)=\sum_{i\in J}r_i .
$$
内容乘法性及本原导数因子的分解给 $L(J)=\log N_{G_J}(M)=\sum_{i\in J}L_i$，$S(J)=\sum_{i\in J}S_i$。这里 $G_J=\prod_{i\in J}G_i$。$r_i$ 是扣掉**整个**已知平方后的对数容量。没有断言真实根基等于这个数。

令 $\mathcal L(J)$ 为组 $J$ 经 §4–5 的直接转移所得的下界，允许同时取所有射影换元、所有 $0<\eta<1$ 的上确界，也计入平凡下界零。则有绝对 $c>0$，沿 $H/\log(2k)\to\infty,\ H\le c k^2$，对所有非空组最终同时有
$$
 \boxed{\mathcal L(J)+\tfrac13\log M\ \le\ r(J)\
 \le L(J)-S(J)\ \le L(J)-S(J)+\log\operatorname{rad} L.}            \tag{8}
$$
沿 $H=o(k^2)$，第一式中的 $1/3$ 甚至可换成任一固定的 $\xi<1$。

**证明。** 对 $e\ge2$，在 $\mathcal B$ 为正时必有 $h(q)>1+j$。利用 $C(e,\eta)\ge e-1-\eta$，一律把 $\mathcal B$ 放大到 $(e-1)(h(q)-j)$。故 (4) 和 (6) 的证明只需代入形式上的 $\eta=0$。不曾调用零误差移动式。(6) 中还剩下整份 $j$ 来吸收 $O(j/d)$。二次式非仿射时仍要扣去写明的转移费用。若原下界为负，直接用零及 (5) 即可。

置 $d=\deg G_J$。对 $d<k/8$，$2S(J)\le 4d\log(y+k)+4\log k$，而 (6) 的误差 $O(k+d\log(2d))=o(kH)$。于是 $r(J)-\mathcal L(J)\ge(1/2-o(1))\log M$。一次式直接用 (5)。对 $d\ge k/8$，(4) 与 (5) 给出，在下界为正时
$$
 r(J)-\mathcal L(J)\ \ge\ c_1 k^3-3\log M-O(k^2)
$$
其中 $c_1>0$ 是绝对常数。取 $c>0$ 足够小，利用 $\log M\sim kH$ 即得。对零下界用 $2S(J)\le4\log M+4\log k$ 和 (5)，结论更强。若 $H=o(k^2)$，可以将分组界线 $1/8$ 改成任意固定的充分小的 $\delta>0$，使 $1-4\delta>\xi$。

**解释。** 对变量 $r(J)$，要求非负、单调、满足集合并交的次模不等式、满足每组通用下界及已知平方给出的上界。上面的同一个赋值使并交不等式处处取等，还能满足所有组把整份平方扣光后的更低上限。这也排除了仅靠这些实数约束的其他逻辑组合。它没有在每个素数上实现这些数，没有给出相应的整数点，不能替代某个具体的素数在两个不同组内必须同时出现的证据。若只加强某个组的上界，先要能在已扣尽平方之外再省下至少 $(1-o(1))\log M$（在 $H=o(k^2)$ 带内），才能同本页的普遍下界相冲突。还要看具体组实际余量，达到这个数量级本身不保证闭合。

[CriticalSeparation.lean](../LeanSmallProblems/Erdos677/CriticalSeparation.lean) 证明 §3 用的交比恒等式与弦距估计，包括变换后有点在无穷远的情况。若相邻绝对值比至多 $t\le 1/2$，则 $D_{12}D_{34}\le9t$。系数估计、有限处与实处的判别式消去、(8) 为纸笔。外部接口为 [uniform_moving_polynomial](../formalizations/moving-binary-forms/MovingPolynomial.lean)，其输入值确实是 $n^{e+1}J(m/n)$，费用是 $1+\log B$，其中 $B$ 可取最大系数绝对值。本轮未重编该独立包。


## 8　去掉真碰撞前提，避免空范围上的结论

(8) 的数值可行性可以独立实现。任取可分别实现的两种损耗 $f_x<f_y$，无须选有同一最小公倍数的起点。直接在 $P(\gamma)/f_x$ 和 $P(\gamma)/f_y$ 两组中删除共有值，构造 $G_i$。任取 $L$ 的正倍数 $M$，写 $H_0=(\log M)/k$，令 $H_0/\log(2k)\to\infty$ 且 $H_0\le c k^2$，其中 $c$ 取得充分小。例如可先取 $M=L\lceil \exp(k^2)/L\rceil$。每个 $k\ge3$ 都能用分别在位置 2 和位置 1 命中所有低层最高幂的相位，取 $f_x=(k-2)!,\ f_y=(k-1)!$。

记第 $i$ 轨道对应的临界点数为 $n_i$，次数为 $d_i$，有 $n_i\le2d_i,\ \sum n_i\le2(k-1)$。在这里允许独立指定平方根的**实数对数**，
$$
 0\le S_i\le n_i(H_0+\log(2k))+\log k.
$$
这些上限覆盖真点。若真有 $P(x)=f_xM$，由 $f_x\le(k-1)!$ 得 $x+k\le 2k\exp(H_0)$，本原导数因式首项至多 $k$，内容至少一。对 $y$ 同理。不需要先假定相应整数平方真的整除读数。

§§1、3–5 对 $G_i$ 和 $M$ 的系数、判别式、内容及高度的估计只用上述分别的损耗界和 $M$ 足够大。因而 §7 中 $S(J)\le2\log M+O(k\log k)$，小组有 $2S(J)\le4dH_0+O(d\log k)$，证明不变。特别地，$L_i-2S_i\ge0$ 现在直接由 $L_i\ge d_i(\log M-O(k))$ 得到。所有组同时通过 (8)。甚至可把每个 $S_i$ 取到上端，或取成对数不超过上端的正整数的对数。这给出独立于 677 真假的非空数值模型。

该模型的变量没有保留已知具体素数的同时整除、真实的平方因子分解、根基精确取值或两个逆像。§7–8 排除的是文中这套数值上下界及集合关系的充分性。有关实际的整数平方和位置，另见[不交的连续区间构造](erdos677-joint-test.md)与[自然高度的变间距构造](erdos677-dispersed.md)，各有不同的放宽条件。
