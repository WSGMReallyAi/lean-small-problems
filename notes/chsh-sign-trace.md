# 两输入量子表中的投影迹矩阵

在最优 TV 距离的两输入问题中，联合得分达到上界后，偏置和误点击之间仍有约束。在这条约束上再取等，可以从逐项点击概率中读出全部投影二阶矩。这里用 TV 表示总变差距离。

## 01　菜单与两个等号

伙伴的两个输入分别输出符号 $+,-$ 和字母。字母分成组 $P,Q$，大小为 $n\ge2$ 和 $q\ge1$。旁观者有一个二元中心行 $C$ 报组名，每个字母 $i$ 另有一个二元行，点击事件记 $M_i$。写 $s_P=+,s_Q=-$。定义
$$\pi_i=\Pr(i),\quad \pi=\sum_{i\in P}\pi_i>0,\quad
 w_{ij}=\Pr(j,M_i),\qquad V=\sum_{i\ne j\in P} w_{ij},$$
$$E=\sum_{L\in\{P,Q\}}\sum_{i\in L}
 \big(\Pr(s_L,M_i)+\pi_i-w_{ii}\big),$$
$$x=\sum_{L\in\{P,Q\}}\big(\Pr(s_L,C=L)-\Pr(i\notin L,C=L)\big)-E.$$
记 $k=\sqrt2-1,\ t=1/\sqrt2,\ d=1-t$。量子表满足 $x\le k$。定义
$$z=1+\frac{V}{d\pi},\qquad f(u)=\sqrt{k+(1-k)/u}\quad(u>0).$$
**定理一。** 在交换模型中，
$$\boxed{x=k\quad\Longrightarrow\quad (1-\pi)/\pi\ge f(z).}$$
两个等号都成立时必有 $1\le z\le n$。以下固定 $z$ 和 $\pi=1/(1+f(z))$，并令 $V=d\pi(z-1)$。

## 02　完整的矩阵取值定理

**定理二。** 在两个等号上，由
$$X_{ii}=z\pi_i/\pi,\qquad X_{ij}=z w_{ij}/(d\pi)\quad(i\ne j,\ i,j\in P)$$
得到的全部矩阵，恰好是以下相应模型的投影迹矩阵
$$X_{ij}=\tau(R_i R_j),\qquad R_i=R_i^*=R_i^2,\qquad
 \sum_{i=1}^n R_i=z I.\qquad (1)$$

- **有限维和空间模型。** 两者都精确对应有限维含幺代数上的迹态。空间模型允许任意 Hilbert 张量积上的正常态。
- **交换模型。** 精确对应含幺 C* 代数上的迹态，可转入忠实正常迹的有限 von Neumann 代数。
- **有限维闭包。** 精确对应可以用归一化矩阵迹逼近的二阶矩。逼近时只要求 $R_i$ 为投影，和等于 $zI$ 在归一化二范数的极限中成立。这也等价于 (1) 在矩阵的迹超积中成立。

最后一项没有假定逼近表满足任何等号。反向构造只用一个 $Q$ 字母，可把它随机拆成任意多个。特别地，定理可用在伙伴答案数 $(2,n+1)$、旁观者 $n+2$ 个二元行。它刻画指定坐标的像，不主张所有剩余坐标仅由 $X$ 唯一决定。

**记号。** 复内积采用第二变量线性。有限表内可将所有测量扩为投影。对交换模型，可给每个测量加独立辅助空间，使用由本方效应及其平方根构成的投影扩张。例如列等距 $U=(\sqrt{D_i})_i$ 可用块酉 $\left(\begin{smallmatrix}0&U^*\\ U&I-UU^*\end{smallmatrix}\right)$ 扩张，剩余输出空间并给任一结果。两方扩张仍交换。

## 03　由第一个等号提取子空间

回顾[有限达界稿第 3–5 页](https://github.com/WSGMReallyAi/lean-small-problems/blob/eca6bd27bfae2b84766c9c64936bc4ec9c584361/notes/chsh-sign-plateau.md)的证明。这里只用 $x=k$。记向量态为 $\psi$，伙伴投影为 $Y$（正号）、$P_i$（字母），$P_0=\sum_{i\in P}P_i$，中心为 $C_+,C_-$，$S=C_+-C_-$。写
$$F=Y+P_0-I,\qquad K=F/\max(k,|F|),\qquad x_i=P_i\psi.$$
则 $K\psi=S\psi$。对 $i\in L$ 写 $\sigma_P=1,\sigma_Q=-1$，$y_i=\sigma_L S x_i$。饱和给出
$$M_i y_i=k M_i x_i,\qquad (I-M_i)x_i=k(I-M_i)y_i,$$
$$M_i y_j=0\quad(j\in L,\ j\ne i),\qquad
 \langle x_i,y_i\rangle=t\pi_i.$$
这些等式的依据只涉及不等式 $x\le k$ 的各项缺口，没有用到比例取等或删行假设。

取伙伴生成的含幺自伴代数 $\mathcal A$，或任何更大的、与旁观者测量交换的自伴代数。令 $H_\pm=C_\pm H$。对 $i\in P$ 令
$$v_i=\sqrt{1+k^2}\,C_- x_i/k,\quad
 \mathcal V_i=\overline{\mathcal A v_i}\subset H_-,\quad
 H_0=\overline{\sum_{i\in P}\mathcal V_i}.$$
在 $\overline{\mathcal A x_i}$ 上同样的算子关系仍成立。故有交织 $\mathcal A$ 的等距映射 $U_i:\mathcal V_i\to H_+$ 使
$$x_i=(U_i v_i+k v_i)/\sqrt{1+k^2},\qquad\|v_i\|^2=\pi_i.$$
对 $h\in Q$ 可写 $x_h=(k b_h+w_h)/\sqrt{1+k^2}$，其中 $b_h\in H_+, w_h\in H_-$，两者范数平方均为 $\pi_h$。

## 04　点击的下界和中心的抵消

令 $R_i$ 为 $H_0$ 上投到 $\mathcal V_i$ 的投影。每个 $\mathcal V_i$ 约化 $\mathcal A$，故 $R_i$ 交织伙伴作用。第 3 页给出
$$\langle U_i v,U_j w\rangle=k\langle v,w\rangle
 \quad(v\in\mathcal V_i,\ w\in\mathcal V_j,\ i\ne j).$$
确实，$M_i u=(I-kS)u/(1-k^2)$ 在 $\overline{\mathcal A x_i}$ 上成立，而 $M_i S u'=0$ 在 $\overline{\mathcal A x_j}$ 上成立。展开 $\langle M_i u,S u'\rangle=0$ 即得。

$\mathcal D_i=\{(U_i v+v)/\sqrt2:v\in\mathcal V_i\}$ 包含于点击像。对 $i\ne j$，$x_j$ 投到 $\mathcal D_i$ 的向量是
$$\frac{k}{\sqrt{1+k^2}}(U_i+I)R_i v_j.$$
因此
$$w_{ij}\ge d\|R_i v_j\|^2,\qquad
 \sum_{j\in P}\langle v_j,Tv_j\rangle\le z\pi,\quad T=\sum_{i\in P}R_i.$$

另一侧，任取交织 $\mathcal A$ 的有界映射 $B:H_-\to H_+$。由 $K\psi=S\psi$，$C_+\psi,C_-\psi$ 分属 $K$ 的正负一特征空间。因此 $\langle C_+\psi,B C_-\psi\rangle=0$。把两侧按字母分拆，用 $B$ 与字母投影交换，得到
$$\sum_{i\in P}\langle U_i v_i,B v_i\rangle
   =-\sum_{h\in Q}\langle b_h,B w_h\rangle.\qquad (2)$$
对只在 $H_0$ 定义的交织映射，先投到 $H_0$ 再作用。$H_0$ 约化 $\mathcal A$，故 (2) 仍可用。

## 05　极分解与严格凸性

置 $W=\sum U_i R_i$。第 4 页的内积恒等式给出
$$W^*W=kT^2+(1-k)T,\qquad W^*U_i v_i=(kT+1-k)v_i.$$
$T$ 在 $H_0$ 上无核，故 $W$ 的极分解等距部分 $Z:H_0\to H_+$ 也是交织映射。令 $\mu$ 为 $T$ 在所有 $v_i$ 上谱测度之和除以 $\pi$。它是 $(0,n]$ 上的概率测度。则
$$1-\pi\ge \sum_i\langle U_i v_i,Z v_i\rangle
 =\pi\int f(u)\,d\mu(u)\ \ge\ \pi f\left(\int u\,d\mu\right)\ \ge\ \pi f(z).$$
第一步用 (2)。为说明第二步，先用 $W(W^*W+\epsilon I)^{-1/2}$ 代 $Z$。此时被积函数为
$$(ku+1-k)/\sqrt{ku^2+(1-k)u+\epsilon}.$$
令 $\epsilon\downarrow0$，算子强收敛，积分单调收敛。没有将 $T^{-1}$ 当成有界算子。后两步用 $f$ 严格凸且严格递减，以及第 4 页的均值界。这证明定理一。

**两个等号。** 严格凸性给出 $\mu=\delta_z$，故 $Tv_i=zv_i$。因 $T$ 与 $\mathcal A$ 交换且各 $\mathcal V_i$ 都用伙伴作用生成，
$$T=zI_{H_0},\qquad Z=W/(zf(z)),\qquad
 Z^*U_i v=f(z)v\quad(v\in\mathcal V_i).$$
在 (2) 取 $B=Z$ 的等号还给 $w_h\in H_0,\ b_h=-Z w_h$。点击下界逐项取等。特别地 $M_i x_j$ 就是前页给出的正交投影向量，$i\ne j$。

## 06　迹来自全部交织映射

在 $H_0$ 上伙伴作用的交换子代数中，记
$$\omega_i(A)=\langle v_i,A v_i\rangle,\qquad \omega=\sum_i\omega_i,\qquad
 a=f(z).$$
在 (2) 取 $B=ZA$，得 $\sum_h\langle w_h,A w_h\rangle=a\omega(A)$。改取 $B=U_j R_j A$，利用 $Z^*U_j v=a v$ 得
$$(1-k)\omega_j(A)+k\omega(R_j A)=a^2\omega(R_j A).$$
故对这个交换子代数的**所有** $A$ 都有
$$\boxed{\omega_j(A)=\omega(R_j A)/z=\omega(A R_j)/z.}\qquad (3)$$
第二个等号对 $A^*$ 取共轭即可。于是 $\tau=\omega/\pi$ 在 $R_i$ 生成的代数上为迹态，逐项点击公式给出 (1) 的二阶矩。若需要，可在该迹态的 GNS 表示中取双交换子，得到忠实正常迹。

**投影本身可以从测量中读出。** 在 $H_0$ 上，
$$2C_-M_i C_-\big|_{H_0}=R_i.\qquad (4)$$
对 $v_j,\ j\ne i$，用 $M_i S x_j=0$ 与点击取等式得 $M_i v_j=(U_i+I)R_i v_j/2$。对 $j=i$，由 $M_i S x_i=k M_i x_i$ 得同式。最后与 $\mathcal A$ 交换即可延至 $H_0$。各 $2C_-M_i C_-$ 自伴，所以也约化该子空间。(3) 与 (4) 是处理近似问题的关键。

## 07　空间模型的必要性

设是正常空间模型。在伙伴侧纯化并分别扩张测量，取 $\mathcal A$ 为完整的伙伴算子代数。此时 $H_0$ 形如伙伴空间与旁观者某个子空间 $H_b$ 的张量积。因为投到 $H_0$ 的投影与所有伙伴矩阵单位交换。$R_j$ 均作用在 $H_b$ 上，而 (3) 对 $H_b$ 上所有有界算子成立。

设 $\rho$ 是 $\omega/\pi$ 限制到旁观者的密度算子。于是 $R_j\rho=\rho R_j$。$\rho$ 为正迹类，故每个非零特征值的特征空间都有限维，所有 $R_j$ 在其上保持，且仍有 $\sum R_j=zI$。因此所得 $X$ 是至多可数个有限矩阵归一化迹数据的概率平均。

**有限混合足够。** 有限维实向量空间中的可数概率平均属于这些点的凸包，只要均值存在且绝对可积。这里所有坐标有界。只需保留正权的点。若均值在闭凸包的相对边界，取相对支撑超平面，每个正权点必须也在其上，违反仿射包定义。故均值属于相对内部。此内部包含于原凸包，例如取一个围住均值的小单纯形，再用原凸包里的点近似其顶点。零维时直接成立。

于是空间数据也可用有限直和及迹态精确实现。特别是当 $z$ 无理时，空间模型不能使两个等号同时成立，因为任一非零特征空间上的普通迹都给出 $z$ 是有理数。无限 Schmidt 秩本身不能绕过这个结论。

## 08　有限维闭包中的投影

取一列趋于目标表的有限张量积策略，各自扩为投影和纯态。取非主超滤及 Hilbert 空间超积，记态为 $\psi$。一致有界的本地算子列给出超积上的算子。逐坐标相等和交换关系都保持。该策略精确实现目标表。

在第 3 页，取 $\mathcal A$ 为全部一致有界的伙伴侧算子列所给出的代数。它含有伙伴测量，且与全部旁观侧算子列交换。定义
$$\xi=\frac{1}{\sqrt\pi}\sum_{i\in P} v_i
 =\frac{\sqrt{1+k^2}}{k\sqrt\pi}\,C_-P_0\psi.$$
对任何与伙伴投影交换的 $A$，不同 $v_i$ 间的交叉项为零，故 $\xi$ 为单位向量。取逐项归一化的代表向量 $\xi_l$，令 $\rho_l$ 为旁观侧约化密度。

由 (4)，$L_{i,l}=2C_{-,l}M_{i,l}C_{-,l}$ 在超积中约化 $H_0$ 并限制为 $R_i$。把 $L_{i,l}$ 取阈值 $1/2$ 得投影 $D_{i,l}$，仍有同样性质。的确，对谱值 $0\le u\le2$，
$$|\mathbf1_{\{u\ge1/2\}}-u|\le 2|u^2-u|.$$
右侧算子在 $H_0$ 上为零。这里没有对不连续谱函数直接取超积。

对任意旁观侧收缩列 $A_l$，在 (3) 中用其超积压缩到 $H_0$，它仍与伙伴作用交换。$D_i$ 约化 $H_0$，所以
$$\lim_{\mathcal U}\operatorname{Tr}\rho_l[D_{i,l},A_l]=0,\qquad
 \lim_{\mathcal U}\operatorname{Tr}\rho_l D_{i,l}D_{j,l}=X_{ij}.$$
逐项选取实现迹范数对偶的 $A_l$，得到 $\lim_{\mathcal U}\|[\rho_l,D_{i,l}]\|_1=0$。

## 09　把加权矩阵态改成矩阵迹

这里给出转换的细节。略去下标 $l$，令 $U_i=2D_i-I$。由 Powers–Størmer 不等式，
$$\|[\sqrt\rho,U_i]\|_2^2
 \le\|\rho-U_i\rho U_i\|_1\longrightarrow0.$$
本页用未归一化 Hilbert–Schmidt 范数。令 $E_s=\mathbf1_{\{\rho>s\}}$，$s\ge0$。在 $\rho$ 的特征基中，用特征值 $\lambda_b$ 展开并用柯西，
$$\begin{aligned}
 \int\|[E_s,U_i]\|_2^2\,ds
 &=\sum_{b,c}|\lambda_b-\lambda_c|\,|(U_i)_{bc}|^2\\
 &\le2\|[\sqrt\rho,U_i]\|_2.
\end{aligned}$$
因 $\int E_s\,ds=\rho$，测度 $\operatorname{Tr}(E_s)\,ds$ 是概率。对非零切片，在 $E_s$ 的像上取 $A_i=E_s D_i E_s$ 并以 $1/2$ 取整成投影 $B_i$。有
$$\|B_i-A_i\|_2^2\le\operatorname{Tr}(A_i-A_i^2)
 =\|(I-E_s)D_i E_s\|_2^2=\|[E_s,D_i]\|_2^2/2.$$
由柯西，第一步把 $\operatorname{Tr}(E_s D_iD_j E_s)$ 换成 $\operatorname{Tr}(A_i A_j)$，误差不超过两个漏出范数之积。再换成 $\operatorname{Tr}(B_i B_j)$，误差不超过 $\sqrt{\operatorname{Tr}(E_s)}$ 乘两项取整误差之和。积分后均趋于零。

因此 $X$ 是归一化矩阵迹二阶矩的极限。每层的有限混合可用有理权重和加重数的直和任意逼近。超滤极限只用于证明任意精度存在矩阵，取逐次精度就有通常序列。最后 $\|\sum D_i-zI\|_{2,\mathrm{tr}}^2$ 只含二阶矩和对角元，故相应矩阵的和也自动在归一化二范数趋向 $zI$。

## 10　由迹矩阵构造条件态

给定 (1) 的投影及迹态 $\tau$，记 $a=f(z)$。在该代数的有限矩阵放大中取两个空间，负空间是一份，正空间由 $n+1$ 份组成。令 $B_i$ 为从负空间到正空间的标量列，第零项 $\sqrt k$，第 $i$ 项 $\sqrt{1-k}$，其余为零。置
$$B=\frac{1}{za}\sum_i B_i R_i,\qquad B^*B=I,\qquad
 R_i B_i^*B=a R_i.$$
这来自 $B_i^*B_j=kI\ (i\ne j)$ 和 $\sum R_i=zI$。旁观者中心在正空间报 $P$，负空间报 $Q$，反射记 $S$。

用未归一化矩阵迹乘 $\tau$，正密度表示未归一化条件态。下面列向量上下对应正负两个空间。只用一个 $Q$ 字母，记为 $0$。令
$$L_i=\frac1{\sqrt{1+k^2}}\binom{B_i}{kI},\qquad
 L_0=\frac1{\sqrt{1+k^2}}\binom{-k B}{I},$$
$$\rho_i=(\pi/z)L_i R_i L_i^*,\qquad
 \rho_0=(1-\pi)L_0 L_0^*.$$
两组的迹分别为 $\pi,1-\pi$。正负交叉块相加为零，因为 $\pi a=1-\pi$。所以 $\rho=\rho_0+\sum_i\rho_i$ 与 $S$ 交换。正负号的两个条件态分别取 $S(\sum_i\rho_i)S$ 和 $S\rho_0 S$，两种分解相加都是 $\rho$。点击投影分别取
$$M_i=\tfrac12\binom{B_i}{I}R_i(B_i^*,I),\qquad
 M_0=\tfrac12\binom{-B}{I}(-B^*,I).$$

## 11　两个分解在同一模型里的联合实现

在有限维情形，可在通常矩阵空间按各中心块的迹权重吸收到密度中，用 $\rho$ 的标准纯化。对每个条件密度 $\sigma$，伙伴测量效应为 $(\rho^{-1/2}\sigma\rho^{-1/2})^{\mathsf T}$，只在支撑上取逆。每个输入的效应和均为支撑投影。

交换模型中，更一般地，给定一个态 $\varphi$ 的有限个正泛函分解，对每个 $0\le\lambda\le\varphi$ 在其 GNS 空间上定义
$$\langle A\Omega,E_\lambda B\Omega\rangle=\lambda(A^*B).$$
由柯西和支配，此式定义一个正收缩。代入左乘可知它在旁观者表示的交换子中。每个分解的和为恒等，因此用同一个向量态实现所有概率。

**精确读数。** 置 $r_i=\tau(R_i)$。直接乘第 10 页的列和投影，对 $i\in P$ 得
$$\pi_i=\pi r_i/z,\quad
 w_{ii}=(1+t)\pi_i/2,\quad \Pr(+,M_i)=d\pi_i/2,$$
$$w_{ij}=d(\pi/z)\tau(R_i R_j)\quad(i\ne j),$$
$$w_{i0}=(1-\pi)r_i\frac{(1-ka)^2}{2(1+k^2)},\qquad
 w_{0i}=\pi_i\frac{(a-k)^2}{2(1+k^2)}.$$
字母 $0$ 自身的正确点击、符号误击也有同样系数。其他 $P$ 字母在经 $S$ 反射后对第 $i$ 行的贡献为零，因 $B_i^*B_j=kI$。各字母的中心错判概率为 $d\pi_i/2$，符号与中心联合概率按组同字母输入。因此 $E=d$、$x=t-d=k$，且 $V=d\pi(z-1)$。额外的 $Q$ 字母可补零。

## 12　矩阵近似给出整个表的近似

设给定归一化矩阵迹 $\mathrm{tr}_l$ 和投影 $R_{i,l}$，其二阶矩趋于 $X$，和在归一化二范数趋向 $zI$。省略下标。直接代入第 10 页，惟列 $B$ 改成同尺寸的等距列 $\widehat B$。这样可保证
$$\|\widehat B-B\|_{2,\mathrm{tr}}^2\le
 \|B^*B-I\|_{2,\mathrm{tr}}^2\to0.$$
确实，对奇异值用 $|s-1|\le|s^2-1|$，并将极分解的等距部分补足。$B^*B$ 是投影和的固定多项式，谱一致有界，故右边趋零。再将所有密度除以趋于一的总迹。

于是第 11 页的读数只差趋零的量。理由是所有因子算子范数一致有界，$\sum R_i=zI$ 和 $R_i B_i^* B=a R_i$ 的误差在二范数趋零，逐因子替换后对迹用柯西。总态 $\rho$ 与 $S\rho S$ 的迹范数差也趋于零，因为交叉块趋零，矩阵放大的归一化总迹是固定常数。

**修复两个分解。** 先分别用 $\sqrt\rho,\sqrt{S\rho S}$ 的向量化实现两组分解，归一化迹的因子吸收入通常密度。在各自纯化支撑外把伙伴的效应补成完整测量。最后两组伙伴测量都改用第一份纯化。Powers–Størmer 不等式保证两个单位向量的距离趋零，故每个联合概率只改变趋零量。所得是合法的有限张量积表，极限满足全部要求。至此定理二各方向都已证明。

## 13　两个输入下的直接推论

令 $\Sigma_n$ 为非零 Hilbert 空间上可写为 $n$ 个正交投影之和的标量倍数之系数集。投影不要求彼此正交。由 Kruglyak、Rabanovich、Samoilenko 的分类，$\Sigma_n$ 是闭集，有理点恰为有限维可实现的参数。$n\ge5$ 时它包含闭区间
$$I_n=\left[\frac{n-\sqrt{n^2-4n}}2,\frac{n+\sqrt{n^2-4n}}2\right],$$
其外都是有理点。$n\le4$ 时均有理。故在本篇的两个等号上，**只指定标量 $z$** 时，
$$\begin{array}{c|c}
 \text{有限维或正常空间态}& z\in\Sigma_n\cap[1,n]\cap\mathbb Q\\
 \text{有限维闭包或交换模型}&z\in\Sigma_n\cap[1,n].
\end{array}$$
确实，区间内的无理数可取有理点逼近，二阶矩再取收敛子列即可。这没有断言同一个无理数上的每份矩阵都可逼近。

**非闭性。** 取 $n=5,q=1,z=\sqrt5$。伙伴只有两个输入，答案数 $(2,6)$，旁观者有七个二元行。取逼近有理点时可同时对五个字母及其行作全排列平均。这样极限表完全显式，$r_i=z/5,\ X_{ij}=z(z-1)/20$ 对 $i\ne j$ 成立。第 11 页确定全部概率，余项由边缘补足。该表在有限维闭包中，却没有正常空间实现。

**逼近与交换的严格区分。** 取 Gao、Yu、Zhi 的八个无法用矩阵迹逼近的投影，给每个都添上补投影。现在 $n=16,z=8$。取 $q=1$，第 11 页构造在伙伴 $(2,17)$、旁观者十八个二元行上给出交换表。若能由有限维表逼近，第 8–9 页立刻给出原八个投影的二阶矩逼近，矛盾。这里使用存在性结果，没有给出八投影的具体数表。

## 14　与已有结果的关系及检查范围

1. [Kruglyak、Rabanovich、Samoilenko，On Sums of Projections](https://doi.org/10.1023/A:1020193804109) 给出投影和的分类。[Musat、Rørdam，§2，定理 2.2](https://arxiv.org/abs/1806.10242) 明述所用区间和有限维有理判据，并讨论投影的迹矩阵。另见 [Dykema、Paulsen、Prakash](https://arxiv.org/abs/1709.05032) 的同步关联非闭性。第 9、12 页所用的是标准 Powers–Størmer 平方根估计。
2. [Gao、Yu、Zhi，定理 1.1、4.1 与推论 4.15](https://arxiv.org/abs/2612.09484v1) 给出八投影的不可逼近性。第 13 页只把其结论用于新的输入与答案配置。
3. [Yang、Qian，定理 8.2、推论 8.3](https://arxiv.org/abs/2612.25533v1) 已在二元答案 Bell 刻面的最大面上仿射读出同步关联，八问题的版本用 $28\times128$ 个输入，且其 §8.3–8.4 研究投影和无理参数及有限秩误差。本篇用一个二元输入、一个多答案输入，对 $x=k$ 的表再限一次偏置与误击的等号。没有证明所得条件在整个量子集上可用单个线性 Bell 泛函刻画，也不声称已知分离规模最小。

**检查边界。** 有限达界稿的联合得分上界已有 [Lean 形式化](https://github.com/WSGMReallyAi/lean-small-problems/blob/7f54bc6a6d5be5f0a572e7142e628799fd28c9e8/LeanSmallProblems/CHSH/SharedSignDisk.lean)。本篇极分解、迹恢复、超积、条件态构造与应用是纸笔证明，待独立复核。以上查重按指定版本核对，未据此断言首创。最差保留比例还需要检查 TV 预算，下一篇单独处理。
