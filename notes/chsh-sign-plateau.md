# 联合量子上界何时能在有限菜单精确达到

最差保留比例上，原始 TV 的联合圆盘给出 $x\le\sqrt2-1$。两组一样大时，一对量子比特已给出精确分界。本篇处理所有奇数，包括较大组只有三个字母的例外。关键是对取等时的同组误点击率作一个额外估计。

## 01　判据

固定 Alice，无附加测试，允许共享随机性。伙伴菜单 $(2,m)$，$m\ge4$，组大小 $p=\lceil m/2\rceil,\ q=\lfloor m/2\rfloor$，旁观者允许任意有限多行，每行至少容许二元答案。按[绝对距离稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/12febdf3a2ffcbcbdab52a982875498937ac8fc0/notes/chsh-sign-size.md)，要求 $D_m(\tau)/D(\tau)$ 为最小正距离保留比例 $R$。令
$$a=2(1+\tau),\quad b=2(1-\tau),\quad 0<\tau\le1,\qquad
 h_r=ra+b,\quad l_r=a+(r-2)(a-b),$$
$$H=h_p+h_q,\quad x=H D_m(\tau)/2,\qquad
 k=\sqrt2-1,\quad t=1/\sqrt2,\quad d=1-t.$$
定义两组的目标质量
$$\pi_P=\frac{d/2+k h_p/H}{t},\quad
 \pi_Q=\frac{d/2+k h_q/H}{t}.$$
两者和为一。令 $j_L=d\pi_L/2$。当 $m\ne5$，令 $v_P=v_Q=0$。当 $m=5$，令 $v_Q=0$，并取
$$a_n=\sqrt{k+(1-k)/n},\quad
 v_P=d\left(\pi_P-\frac{\pi_Q-a_3\pi_P}{2(a_2-a_3)}\right).$$
**定理。** 取到 $x=k$ 当且仅当两组都满足
$$\boxed{k\,r l_r/H+\max(j_L,v_L)\le t\pi_L,\qquad r=|L|.}$$

## 02　精确含义与已有上界

判据通过时有限维量子表能严格取等，并能实现全部更小的正尺度。相应最大原始距离为 $2k/(RH)$。判据不通过时，交换算子模型的上确界也严格小于该值。因为缩为 $m+1$ 个二元行后是固定有限菜单。交换模型的相关集紧，例如用全部投影和交换关系的通用含幺 C* 代数，取态空间的有限坐标连续像。逐字母约束闭，故若上确界等于 $k$ 就有交换模型的取等表。

**约束回顾。** 取伙伴第一输入正号投影 $Y$，第二输入字母投影 $P_i$，组投影 $P_L=\sum_{i\in L} P_i$。记 $Y_P=Y,\ Y_Q=I-Y$。中心回答组别的两个投影是 $C_+,C_-$，$S=C_+-C_-$。字母行的点击投影为 $M_i$。允许用一般交换模型的投影扩张。

令 $E_L$ 为本组符号误点击加字母漏报概率之和，$J_L$ 为本组字母被中心答到另一组的概率。令 $V_L,W_L$ 为本组各行在同组其他字母和异组字母上的点击概率之和。两组总增益为
$$x_L=\Pr(s_L,C=L)-J_{\bar L}-E_L,\qquad x=x_P+x_Q.$$
这里 $s_P,s_Q$ 分别是正号、负号。按组内随机重标号，绝对距离稿第 9 页判据是
$$x_L=h_r x/H,\qquad
 r l_r x/H+\max\{J_L,V_L/(r-1)\}\le\pi_L-E_L,$$
$$W_L/r\le E_{\bar L}+|\bar L| b x/H.$$
暂将 $\pi_L$ 理解为实际组质量。下面证明取等强制它是第 1 页的数。

## 03　逐字母饱和

记 $F=Y+P_P-I$，$K=F/\max(k,|F|)$。用[联合曲线稿第 4–5 页](https://github.com/WSGMReallyAi/lean-small-problems/blob/92bc8eba7bc26b865bea643c1f55dfbecab2cb29/notes/chsh-sign-limit.md)的 $v=0$ 界。$x=\langle SF\rangle-E$，$E=E_P+E_Q$。若 $x=k$，有
$$|F|\ge k\ \text{在态的谱支撑上},\qquad K\psi=S\psi.$$
确实，谱缺口在 $0\le u\le k$ 上为 $(u-k)^2/(1-k^2)$，在其余部分为零。中心项 $\langle |F|-SF\rangle$ 也必须为零。

对 $i\in L$ 写 $\sigma_P=1,\sigma_Q=-1$，
$$x_i=P_i\psi,\qquad y_i=\sigma_L P_i K Y_L\psi=\sigma_L S x_i.$$
后一个等号用到 $P_L K=K Y_L$。由[平方和展开](https://github.com/WSGMReallyAi/lean-small-problems/blob/9e408d8363a5e8e2620fa2215df0d1db184ac781/notes/chsh-sign-finite.md)第 4 页，每个非负项都消失，得到
$$M_i y_i=k M_i x_i,\qquad
 (I-M_i)x_i=k(I-M_i)y_i,\qquad M_i y_j=0\ (j\in L,\ j\ne i).$$
末式由 $M_i\sum_{j\ne i,\,j\in L} y_j=0$ 及正交性得到。

因 $\|x_i\|=\|y_i\|$，可知 $\|M_i x_i\|^2=\|x_i\|^2/(1+k^2)$，$\langle x_i,y_i\rangle=t\|x_i\|^2$。点击概率的松弛也取等，故 $\|M_iY_L\psi\|^2=\|M_i y_i\|^2$。于是
$$E_L=d\pi_L,\qquad J_L=d\pi_L/2.$$

## 04　分数不必均分，组质量必须准确

记 $C_L$ 为中心报本组的投影。因 $K$ 与 $C_L$ 交换，$K\psi=S\psi$，$P_LK=KY_L$，且 $K^2$ 与 $Y_L$ 交换、在态上为一，
$$\|C_LY_L\psi\|=\|K C_L Y_L\psi\|
  =\|C_L P_L S\psi\|=\|C_L P_L\psi\|.$$
所以
$$x_L=\pi_L-J_L-J_{\bar L}-E_L=t\pi_L-d/2.$$
由 $x_L=k h_r/H$ 得到第 1 页的质量。代入第 2 页的同组条件，先得到有 $j_L$ 的必要界。对于 $m=5$ 还要保留 $V_P$ 的一项下界。

**后续证明结构。** 第 5–7 页给出对任意组大小都成立的附加约束
$$\boxed{
 \pi_Q\ge a_n\pi_P+(a_{n-1}-a_n)
 \left((n-1)\pi_P-\frac{V_P}{d}\right),\quad n=|P|\ge2.}\qquad (1)$$
它对交换模型成立，无需偏迹。代 $n=3$ 恰给 $V_P/2\ge v_P$。第 8–10 页给反向构造。

这条不等式反映了饱和时两个组的耦合。如果只使用 $V_P\ge0$，在五字母情形就可能允许过高的目标。证明先把饱和条件转化为两套子空间之间的内积，再在这些子空间上同时构造一个收缩。结论只对圆盘顶点的取等结构声称。

## 05　正负中心分量间的等距映射

令 $\mathcal A$ 为伙伴测量生成的含幺自伴代数。对 $i\in P$，在 $\mathcal L_i=\overline{\mathcal A x_i}$ 上，第 3 页的两式因交换性处处成立。故
$$M_i u=\frac{I-k S}{1-k^2}u\quad(u\in\mathcal L_i),\qquad
 M_i S u'=0\quad(u'\in\mathcal L_j,\ j\ne i).$$
对 $u\in\mathcal L_i$，$\langle u,Su\rangle=t\|u\|^2$。因此两个映射
$$u\mapsto\sqrt{1+k^2}\,C_+u,\qquad
 u\mapsto\sqrt{1+k^2}\,C_-u/k$$
都是等距。两个像空间间有等距映射 $U_i$，将第二个像映到第一个像。令 $H_\pm$ 为中心的两个像空间，$Q_i$ 为 $H_-$ 中投到第二个像 $\mathcal V_i$ 的投影。所得空间均约化 $\mathcal A$，各映射交织伙伴作用。令 $v_i=\sqrt{1+k^2}C_-x_i/k$。

**不同字母的关系。** 对 $v\in\mathcal V_i$、$w\in\mathcal V_j$，$i\ne j$，有
$$\langle U_i v,U_j w\rangle=k\langle v,w\rangle.$$
这是将 $\langle M_i u,S u'\rangle=0$ 展开，并用 $k(1+k)=1-k$。又因 $(U_i v+v)/\sqrt2$ 在 $M_i$ 像内，投影到这些向量张成的空间得
$$\|M_i x_j\|^2\ge d\|Q_i v_j\|^2\quad(j\ne i).$$
这里系数是 $2k^2/(1+k^2)=d$。特别地 $\sum_{i\in P}\|v_i\|^2=\pi_P$。

## 06　任意数量投影的一个收缩构造

以下只用 $H_-$ 上的 $n$ 个正交投影 $Q_i$，它们不必彼此正交或交换。令 $R_i=I-Q_i,\ R_0=\sum R_i$，另记
$$D_0=\sum_i R_i(R_0-I)R_i=\sum_{i\ne j}R_i R_j R_i\succeq0.$$
定义 $Y_i=R_i-\alpha[R_0,R_i]$，其中 $[A,B]=AB-BA$，$0\le\alpha\le1/(2(n-1))$。则 $\sum Y_i=R_0$，且
$$\sum_iY_i^*Y_i\preceq (1-2\alpha)R_0+2\alpha R_0^2.\qquad (2)$$

确实，交换子的平方和不超过 $4(n-1)D_0$。将 $[R_0,R_i]x$ 写成 $\sum_{j\ne i}(R_jR_ix-R_iR_jx)$，对 $2(n-1)$ 项用柯西再对 $i$ 求和即可。展开 $\sum Y_i^*Y_i$ 时，一次项是 $-2\alpha(R_0+D_0-R_0^2)$。二次项被 $2\alpha D_0$ 控制，得到 (2)。

引入
$$a=a_n,\quad a'=a_{n-1},\quad
 b'=1-a/a',\quad c=\frac{\sqrt{1-k}}{(n-1)a'},\qquad
 2\alpha=1/n-(b')^2/c^2.$$
此页的 $a$ 只表示 $a_n$。由
$$c^2(1-1/n)=1-(a/a')^2=2b'-(b')^2$$
及 $a/a'\ge\sqrt{(n-1)/n}\ge1-1/n$ 得 $(b')^2/c^2=(1-1/n)b'/(2-b')\le1/n$，故 $0\le2\alpha\le1/n$。令 $Z_0=I-b'R_0,\ Z_i=-c(Y_i-R_0/n)$。于是 $\sum Z_i=0$，由 (2)
$$Z_0^*Z_0+\sum Z_i^*Z_i\preceq I.$$
代入后 $R_0,R_0^2$ 的系数均为零。这里的交换子只用于这个收缩估计。

## 07　用同一收缩比较两组质量

取空间 $H_-\oplus\bigoplus_i H_-$，记 $\iota_i$ 为后面第 $i$ 个嵌入。定义
$$B_i v=(\sqrt k\,v,0,\ldots,\sqrt{1-k}\,v,\ldots,0),\quad
 B_0 v=\frac{\sum_i B_i v}{n a_n}.$$
其中 $B_i$ 在后面第 $i$ 个位置非零。$B_0$ 是等距映射。由第 5 页的内积恒等式，存在部分等距映射 $U$，将每个 $B_i v$ 映为 $U_i v$，$v\in\mathcal V_i$。这是先在有限和上核对 Gram，再延拓到闭包，正交补上取零。它交织伙伴作用。

设 $Z=U(B_0 Z_0+\sum_i\iota_i Z_i)$。由 $\sum Z_i=0$ 和前页不等式，$Z:H_-\to H_+$ 是收缩。扩为其余处取零的算子，与 $\mathcal A$ 交换。因 $R_i v_i=0$，$\langle v_i,Y_i v_i\rangle=0$，故
$$\begin{aligned}
 \operatorname{Re}\langle U_i v_i,Z v_i\rangle
 &=a_n\|v_i\|^2+(a_{n-1}-a_n)\langle v_i,R_0 v_i\rangle.
\end{aligned}$$
这里用了 $-a_n b'+c\sqrt{1-k}/n=a_{n-1}-a_n$。

另一方面，$K\psi=S\psi$ 且 $K$ 与 $Z$ 交换，故 $\langle C_+\psi,Z C_-\psi\rangle=0$。按所有字母分拆，异字母交叉项为零。$P$ 组贡献为上式之和乘 $k/(1+k^2)$。$Q$ 组按第 3 页的两种中心分量范数，贡献绝对值至多 $\pi_Q k/(1+k^2)$。最后
$$\sum_{i\in P}\langle v_i,R_0v_i\rangle
 \ge(n-1)\pi_P-V_P/d.$$
合并即得 (1)。

## 08　一至三个偏置字母的构造

取 $n\in\{1,2,3\}$，只用 $P$ 组的 $n$ 个字母和 $Q$ 组的一个字母。令 $c=a_n^2$。取单位向量 $e_i$ 满足不同向量内积为 $k$，其和归一化为 $e$，于是 $\langle e_i,e\rangle=\sqrt c$。这样的 Gram 矩阵正定。另取正交单位向量 $f$。中心在 $e_i$ 的张成空间答 $P$，在 $f$ 方向答 $Q$。

记 $u=1/(1+a_n)$。在旁观侧取下列字母条件态和概率
$$\phi_i=\frac{e_i+k f}{\sqrt{1+k^2}},\quad u/n\quad(i\in P),\qquad
 \phi_Q=\frac{-k e+ f}{\sqrt{1+k^2}},\quad 1-u.$$
令伙伴第一输入的两个符号条件态为各组未归一化条件态之和经中心反射 $S$ 共轭后的算子。它们相加仍为同一边缘，因为原总态在中心两个空间之间的块正比于 $u a_n-(1-u)=0$。由纯化可实现这两份系综。具体取总态 $\rho$ 的标准纯化，各未归一化条件态 $D$ 的伙伴效应为 $(\rho^{-1/2}D\rho^{-1/2})^{\mathsf T}$，逆取在支撑上。

$P$ 组各行以 $(e_i+f)/\sqrt2$ 的投影点击。$Q$ 组那一行以 $(-e+f)/\sqrt2$ 的投影点击。未使用的字母补零概率且相应行永不点击。这个策略在双方至多 $n+1$ 维即可实现，暂未计入不同策略之间的共享标志。

## 09　构造的全部点击统计

组质量为 $\pi_P=u,\pi_Q=1-u$。每行在本字母上的正确点击概率为该字母质量的 $(1+t)/2$。第一输入对应符号的误点击正好为字母质量的 $d/2$。这里用到了 $\langle e_i,e_j\rangle=k$，所以其他同组字母经中心反射后与该点击向量正交。于是
$$E_L=d\pi_L,\quad J_L=d\pi_L/2,\quad x_L=t\pi_L-d/2,\quad
 x=k.$$
同组交叉与跨组交叉总量分别为
$$V_P=(n-1)d\,u,\quad V_Q=0,$$
$$W_P=n(1-u)\frac{(1-k a_n)^2}{2(1+k^2)},\quad
 W_Q=u\frac{(a_n-k)^2}{2(1+k^2)}.$$
因 $k\le a_n\le1,\ 1-k^2=2k$，跨组两个分式都至多 $d$。因此第 2 页最后一项条件在补零后自动成立，混合后仍成立。

**匹配质量。** 设 $b_n=(1-a_n)/(1+a_n)$。第 $n$ 个策略有 $\pi_P-\pi_Q=b_n$。要达到的偏置为
$$\pi_P-\pi_Q=(2-\sqrt2)(p-q)a/H.$$
若两组一样大，用 $n=1$。若 $m\ge7$ 为奇数，因 $H\ge m a$，
$$\pi_P-\pi_Q\le(2-\sqrt2)/7<b_2.$$
在 $n=1,2$ 间线性混合即可。此时 $V_P/(p-1)\le J_P$，因 $p\ge4$。五字母时有 $\pi_P-\pi_Q\le(2-\sqrt2)/5<b_3$。两个严格比较可用 $1.4142<\sqrt2<1.4143$ 后对正数平方核对。

## 10　五字母例外及范围

现在 $p=3,\ q=2$。若所需偏置至多 $b_2$，仍在 $n=1,2$ 间混合，得 $V_P/2\le J_P$。否则在 $n=2,3$ 间混合。两个端点都使 (1) 取等，故线性混合后仍有
$$V_P/2=d\left(\pi_P-\frac{\pi_Q-a_3\pi_P}{2(a_2-a_3)}\right).$$
这样第 1 页每一项判据都恰好够用。最后将整张表分别按两组字母重标号后平均。只用共享标志，不增加二元答案数。第 2 页判据给出最差比例严格取等和 $x=k$。因此得到了充分性。更小的正尺度可用绝对距离稿第 9 页的局域混合。

**与原始 TV 的对应。** $m=4$ 时所有正边缘预算都能取到圆盘上界。对于奇数 $m\ge7$，两组的质量虽有偏置，仍只需检查
$$k r l_r/H\le (3t-1)\pi_L/2.$$
一般只检查合计后的预算可能遗漏较大组的限制。第 1 页公式保留了两组分别必须满足的条件。$m=5$ 的附加项还保留了有限个字母在同组内共同承担的误点击代价。

**范围。** [联合圆盘](https://github.com/WSGMReallyAi/lean-small-problems/blob/7f54bc6a6d5be5f0a572e7142e628799fd28c9e8/notes/chsh-sign-walk.md)的上界已有 Lean 核验。本篇的逐字母饱和、交换模型中的附加约束及补零混合构造均为纸笔证明。未把这项精确达界判据扩称为所有菜单在不能达界时的最优值公式。未获独立同行复核。
