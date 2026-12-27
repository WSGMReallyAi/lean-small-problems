# 多个强耦合场与有限旋转的普通轴正则性

后续的[普通轴放大与固定度规刚性](rotation-seed.md)排除轴向能量的线集中，并对本稿的两行例子判明哪些电荷能沿用已知闭式度规。

[后续的联合比较](rotation-pool.md)不再要求本文的两个余式分别非负。它保留逐行对数的交叉项，使所有正交行同时达到长度平方 4。本文 §9 的最优性仅指条件 (V)。

## 1. 回到原问题

[原题](rotation-coupling.md)要求在四维、渐近平坦、定常、轴对称的模型中，给出任意有限数目独立电荷、任意实耦合矩阵、有限旋转下的通用闭式解。采用
$$
 16\pi\mathcal L=\mathcal R-\tfrac12|d\sigma|^2
       -\sum_{i=1}^n e^{-\alpha_i\cdot\sigma} F_i^2 .
$$
这里 $\alpha_i\in\mathbb R^k$ 是指定矩阵 $A$ 的各行，$n,k$ 有限。无轴子、标量势或磁单极。无穷远取 $\sigma=0$。旋转时保留全部感应磁势。

**本次缩小的范围。** 在 §2 的矩阵条件下，对任意 $h>0$、$Q\in\mathbb R^n$、$J\in\mathbb R$，[直接法](rotation-direct.md)的每个极小映射在两条普通外轴上处处满足[源积分判据](rotation-edge.md)。例如 $AA^{\mathsf T}=d I_n$、$n\ge2$ 时可取
$$
                 0\le d\le\min\{4,3n/(n-1)\}.
$$
所以任意有限多行可同时有长度平方超过 3。对非正交的两行还可同时达到 5。矩阵给定后，无须令 $J$、$Q/h$ 或 $J/h^2$ 小，也不需要配平电荷。

**证明层级。** 这是普通轴正则性的纸笔结果。矩阵条件到两个逐方向不等式已用 Lean 接通。接受前稿的变分、边界与重建结果后，可得到这一范围的正则非极端外区和视界邻域。$h$ 是视界轴段长，质量由解确定。一般矩阵、通用闭式、预先指定质量和极端极限都还缺证明。

**暂停静态缺失谱分支。** [上一稿](rotation-mixing.md)使用可设计的光滑耦合和径向运动。原模型静态纯电势沿任一直线是 $\sum_i b_i e^{t\lambda_i}$，其中 $b_i\ge0$。二阶导数是 $\sum_i b_i\lambda_i^2e^{t\lambda_i}$。有真平台便沿整条线恒定，无法照搬有平台又有台阶的构造。旋转后另有角向导数、磁势和扭转。尚无把该缺失谱传到原作用量的定理，亦未得到原模型的失解反例。

更直接地，非零荷的指数和取对数后，沿直线的二阶导数是 $\lambda_i$ 在归一化指数权下的方差。按[静态质量稿 §6](rotation-range.md)，球对称非极端质量已遍历 $(w(0),\infty)$。

## 2. 只检查给定的耦合矩阵

**判据 (V)。** 给每行任选一个符号 $\epsilon_i=\pm1$。在下文的局部计算中，令 $\beta_i=\epsilon_i\alpha_i$，$G_{ij}=\beta_i\cdot\beta_j$，并定义
$$
 \delta^2=\min_{\lambda_i\ge0,\ \sum\lambda_i=1}
     \left|\sum_i\lambda_i\beta_i\right|^2 .
$$
若某种取向及某个实数 $a$ 满足
$$
\boxed{\begin{aligned}
 0<a\le4,\qquad &a\le1+\delta^2,\qquad G_{ii}\le 3+a,\\
 a/2-1\ \le\ G_{ij}\ &\le\sqrt{(3+a-G_{ii})(3+a-G_{jj})}-1\quad(i\ne j),
\end{aligned}}\tag{V}
$$
则 §1 的普通轴结论成立。$G$ 可以奇异。$\delta$ 是原点到凸包的距离。符号是局部换元，保持原问题的物理荷不动。

**不用搜索连续参数。** 对给定的取向，直接取
$$
 a_*=\min\{4,\ 1+\delta^2,\ \min_{i\ne j}(2+2G_{ij})\}.
$$
单行时省略最后一项。$a_*\le0$ 时该取向失败。否则只要在 $a_*$ 检查对角上界和每对的根式上界。理由是先列的三项给出了全部上限，剩余两条在增大 $a$ 时只会变松。若有显式见证 $a$，连最近点也可免求，只需证明
$$
 \left|\sum_i v_i\beta_i\right|^2\ge(a-1)\left(\sum_i v_i\right)^2
 \quad(v_i\ge0).
$$
这与凸包条件由齐次性互推。$n=1$ 得 $G_{11}\le7$，与[单行结果](rotation-joint.md)一致。

**量词。** (V) 是整组场共用一个扭转势时的充分条件。它精确判定 §4–5 的两项余式能否各自非负。它并不等价于全体比较函数可用、极小解正则、物理解存在或有通用闭式。原有的其他充分条件仍然保留。§§10–11 还允许只对一部分行检验 (V)，其余行采用旧分组条件。

## 3. 从原方程得到共享的中心势

在不碰视界段的外轴小圆柱，先从 $\chi_i,Y$ 减去该段的轴常数，$\psi_i$ 已有零迹。对 $\epsilon_i=-1$ 的行取 $\chi_i'=\psi_i,\ \psi_i'=-\chi_i$，其余不动，取
$$
 Y'=Y-4\sum_{\epsilon_i=-1}\psi_i\chi_i .
$$
则 $Y'-2\sum\psi_i'\chi_i'=Y-2\sum\psi_i\chi_i$ 且 $dY'-4\sum\psi_i'd\chi_i'=dY-4\sum\psi_i d\chi_i$。与 $\alpha_i\mapsto\beta_i$ 合用，局部能量和各势的零迹保持。仅在圆柱内换坐标，以下省略撇号。原模型仍无磁单极。

记 Weyl 横向半径为 $\rho$，轴向坐标为 $\eta$。令 $u=\log X=2\log\rho+v$，$w=(u,\sigma)/2$。按[对数稿 §2](rotation-twist.md)取
$$
\begin{aligned}
 a_i&=(1,-\beta_i),& b_i&=(1,\beta_i),& A_i&=a_i\cdot dw,& B_i&=b_i\cdot dw,\\
 x_i&=e^{-a_i\cdot w}\chi_i,& p_i&=e^{-a_i\cdot w}d\chi_i,&
 y_i&=e^{-b_i\cdot w}\psi_i,& q_i&=e^{-b_i\cdot w}d\psi_i,\\
 z&=\tfrac12e^{-u}(Y-2\psi\cdot\chi),&&&
 Z&=\tfrac12 e^{-u}(dY-4\psi\cdot d\chi).
\end{aligned}
$$
在每个正交方向写 $H=du,\ X'_i=x_i A_i,\ U=z-x\cdot y,\ V=-z-x\cdot y,\ T=UH$。$Z$ 是一形式的分量。置
$$
 K=|p|^2+|q|^2+2Z^2,\qquad D(x,p)=\sum_{i,j} G_{ij}x_i^2p_j^2.
$$
$\Delta$ 表示将辅助平直三空间的 $\Delta_3$ 按方向分摊。由 $A_i+B_i=H$ 和原方程，
$$
\begin{aligned}
 dx&=p-X',& dU&=Z-2x\cdot q-T,\\
 x\cdot\Delta x&=|X'|^2+|x|^2 K+D(x,p)-D(x,q)+2Zx\cdot q,\\
 U\Delta U&=T^2+2U^2 K+U(4X'\cdot q+4Zx\cdot p-2p\cdot q).
\end{aligned}
$$
最后一式可由 $dU$ 取散度得到。代入 $\operatorname{div} Z=HZ,\ \operatorname{div}q_i=B_i q_i-2Zp_i,\ -\Delta u=2K$，所有 $H x_iq_i$ 项抵消。整体交换 $(x,p,A)$ 与 $(y,q,B)$ 并令 $(z,Z)\mapsto(-z,-Z)$ 得到 $V$ 的公式。此交换下标为星号，作用与前面的单行换元不同。

## 4. 让所有电磁势共同使用扭转项

取 $r=1+a/4$，令
$$
 W=1+a(|x|^2+rU^2),\quad W^*=1+a(|y|^2+rV^2),
 \qquad \Phi=\log W+\log W^*.
$$
这里只使用一次物理扭转能量。沿用[单行配方](rotation-joint.md)，把实数乘积改为向量内积，置
$$
 \ell=x\cdot p+rUZ,\quad M=p-2X'-2rUq,\quad N=-Z+2x\cdot q+2T .
$$
把 §3 代入 $dW$ 和 $\Delta W$ 得
$$
\begin{aligned}
 dW/a&=\ell+x\cdot M-rUN,\\
 \Delta W/a&=W(|p|^2-|q|^2)+a\ell^2+|M|^2+rN^2+\mathcal R,\\
 \mathcal R&=P(x,p)+Q(x,q)+r(4-a)|Up+Zx|^2\\
 &\quad+|q-2(r-1)Zx|^2+r[1+(8-ar)U^2]Z^2,\\
 P(x,p)&=(2-a)|x|^2|p|^2+2D(x,p)-a(x\cdot p)^2,\\
 Q(x,q)&=(2+a)|x|^2|q|^2-2D(x,q)+(4+a)(x\cdot q)^2 .
\end{aligned}\tag{1}
$$
一般 $r$ 的 $Q$ 最后一项系数是 $4r$，$\mathcal R$ 另有 $r(4+a-4r)(U^2|q|^2+|x|^2 Z^2)$。所选 $r$ 正好消去它并保持 $ar\le8$。由 Cauchy 不等式，
$$
 a(\ell+x\cdot M-rUN)^2\le W(a\ell^2+|M|^2+rN^2).
$$
故 $\Delta\log W\ge a(|p|^2-|q|^2)+a\mathcal R/W$。电磁两侧相加，首项抵消。若 $P,Q$ 对全部向量非负，便有
$$
\boxed{\Delta\Phi\ \ge\
 a\frac{|q-2(r-1)Zx|^2+rZ^2}{W}
 +a\frac{|p+2(r-1)Zy|^2+rZ^2}{W^*}\ \ge0.}\tag{2}
$$
若 $|x|^2,|y|^2\le B$ 且 $W,W^*\le L$，由 $|q|^2\le2|q-2(r-1)Zx|^2+8(r-1)^2 BZ^2$ 及对偶式，
$$
 a K\le (2+8(r-1)^2 B)L\,\Delta\Phi .\tag{3}
$$
(2) 无须先验界。(3) 用于已经获得局部界之后，允许 (V) 的等号。

## 5. 矩阵判据为什么足够，在哪一层恰好必要

固定 $0<a\le4$。下面证明 (V) 其余条件等价于 (1) 中 $P,Q$ 分别对任意向量非负。

**纵向项 $P$。** 记 $v_i=|x_i p_i|$，$S=\sum v_i$。因 $i\ne j$ 时 $2-a+2G_{ij}\ge0$，用
$$
 x_i^2p_j^2+x_j^2p_i^2\ge 2v_i v_j
$$
并保留对角项，得
$$
 P(x,p)\ge (2-a)S^2+2v^{\mathsf T}Gv-aS^2\ge0 .
$$
末步用 §2 的齐次不等式。反之，$x=e_i,p=e_j$ 检出非对角下界。取 $x_i=p_i=\sqrt{v_i}$ 得齐次条件。

**横向项 $Q$。** 记 $c_i=\sqrt{3+a-G_{ii}}$。对 $i\ne j$ 写
$$
 L_{ij}=2+a-2G_{ij},\qquad R_{ij}=2c_i c_j-(4+a).
$$
由 (V) 有 $L_{ij}+R_{ij}\ge0$。另一边
$$
 L_{ij}-R_{ij}=|\beta_i-\beta_j|^2+(c_i-c_j)^2\ge0 .
$$
令 $s=x_iq_j,\ t=x_jq_i$。因为
$$
 L_{ij}(s^2+t^2)-2R_{ij}st
 =\tfrac12(L_{ij}+R_{ij})(s-t)^2+\tfrac12(L_{ij}-R_{ij})(s+t)^2 ,
$$
且 $L_{ii}=R_{ii}$，求和得到
$$
                  Q(x,q)\ge 2\left(\sum_i c_i x_i q_i\right)^2 .
$$
反之，$x=q=e_i$ 给出 $G_{ii}\le3+a$。只取 $i,j$ 两分量，令 $x=(\sqrt s,\sqrt t),\ q=(\sqrt s,-\sqrt t)$，$s,t\ge0$。此时
$$
 Q/2=c_i^2s^2+c_j^2t^2-2(1+G_{ij})st.
$$
它在非负象限非负必有 $1+G_{ij}\le c_i c_j$。当两者都正时取 $(s,t)=(c_j,c_i)$，有零系数时固定另一变量并把该变量放大。故无需对磁侧的全部符号组合逐个测试。

这里只要求两项各自通过测试。原方程中的导数有相容关系，完整余式还能有额外正项。上面的反向没有把失败的测试向量当成真实场解。

## 6. 两次跨轴，去掉局部有界的假设

记 $\mathcal K=\sum_{\rm dir}K$，则 $-\Delta_3 v=2\mathcal K$ 在整个小圆柱内分布成立，且 $|\Delta_3\sigma|\le C\mathcal K$。这是[边界稿 §2](rotation-edge.md)的平直变量变分，只用有限能量。以下使用[外区稿 §6](rotation-section.md)的径向切片估计，列出其输入避免预设正则。

令 $\tau=\log(\rho_0/\rho)$。在略小的圆柱选外壁 $\rho_0>0$，外壁上各场光滑。设 $E(\eta)$ 是 $v,\sigma$ 的径向导数平方和及归一化电磁、扭转微分在 $\partial_\tau$ 上的平方和，对 $\tau\ge0$ 的积分。由能量有限，$E$ 局部可积。平直变量的增量至多 $C\sqrt{|t-\tau|E(\eta)}$。从径向零迹积分，每个归一化电磁势的模至多
$$
 \sqrt{E}\left(\int_0^\infty e^{-2l+C\sqrt{lE}}\,dl\right)^{1/2}
 \le C(1+\sqrt E)e^{CE}.
$$
同样从 $dY=2e^u Z+4\sum\psi_i d\chi_i$ 积分。由于 $a_i+b_i=(2,0)$，归一化 $Y$ 的界也至多为 $C(1+E)^2e^{CE}$。因此
$$
 0\le\Phi\le C(1+E(\eta)),\qquad |v|\le C(1+\sqrt{\tau E(\eta)}).
$$
对轴外次调和的函数 $\Phi$，在非负测试函数上乘 $\zeta(\tau/L)$，于 $\tau\le L$ 取一、$\tau\ge2L$ 取零。截断 Laplace 项为 $\zeta''/(L^2\rho^2)$，体积为 $\rho\,d\rho\,d\eta\,d\varphi$。即便加上 $v$ 的常数倍，二阶误差也是
$$
 O\left(L^{-2}\int_L^{2L}(1+\sqrt\tau)\,d\tau\right)=o(1).
$$
一阶交叉项多出指数衰减。由此 (2) 的次调和性跨轴成立。次平均给 $\Phi$ 局部上界，故两分母和 $|x|,|y|$ 在较小圆柱有界。

再由 (3) 取同一个 $c>0$，得 $\Delta_3\Phi\ge c\mathcal K$。上述截断对该不等式也成立，因为 $\mathcal K$ 可积。于是 $\Phi+cv/2$ 次调和，故 $v$ 局部有上界。任一轴心附近，$v$ 与局部源 $2\mathcal K$ 的 Newton 势相差调和函数。该势的半径 $l$ 球面平均用核 $1/(4\pi\max(l,|\xi-P|))$。沿好半径令 $l\downarrow0$，单调收敛给出
$$
             \int_{B_R(P)}\frac{\mathcal K(\xi)}{|\xi-P|}\,d^3\xi<\infty .
$$
这已满足[边界稿 §§8–11](rotation-edge.md)的普通轴条件，覆盖每个轴心。

## 7. 直接从局部能量得到轴上的衰减

这里给出普通轴的另一条接法，使这一段不必依赖边界稿中的小能量紧性。由 $-v$ 及 $\pm\sigma_j-Cv$ 的次调和性和 §6 的上界，$v,\sigma$ 在小圆柱双侧有界。在已换元的局部坐标中，
$$
 \rho^{-2}(|d\chi|^2+|d\psi|^2)+\rho^{-4}|dY|^2\le C\mathcal K.
$$
其中 $|\psi|/\rho$ 有界，故可从 $dY-4\psi\cdot d\chi$ 拆出 $dY$。又由 $z,x,y$ 有界，
$$
 0\le\Phi\le C\left(\rho^{-2}(|\chi|^2+|\psi|^2)+\rho^{-4}Y^2\right).
$$
对轴心球的每个径向切片，取 $f=\chi_i,\psi_i$ 时令 $m=1$，取 $f=Y$ 时令 $m=2$。零迹及 Cauchy 不等式给出
$$
 \frac{|f(\rho)|^2}{\rho^{2m}}\le
 \frac1{2m}\int_0^\rho |\partial_t f|^2t^{1-2m}\,dt .
$$
以 $\rho\,d\rho$ 积分，再对轴向积分，得 $\int_{B_R}\Phi\le C R^2\int_{B_R}\mathcal K$。

以下 $m(R)$ 表示 $\Phi$ 的球面平均。它非负非减。由上式对球壳积分，以及 $\Delta_3\Phi\ge c\mathcal K$ 的球平均公式，
$$
 m(R/2)\le \frac C R\int_{B_R}\mathcal K,\qquad
 m(2R)-m(R)\ge\frac{c}{8\pi R}\int_{B_R}\mathcal K .
$$
第二式先对光滑卷积使用散度定理，再在好半径取极限即可。可取非减代表或沿全部四进尺度均为好半径的起点迭代。于是 $m(R/2)\le\theta m(2R)$，$\theta=C/(C+c/(8\pi))<1$。次平均得 $\sup_{B_{R/2}\setminus\mathrm{axis}}\Phi=O(R^\nu)$，其中 $\nu>0$，故 $x,y,z$ 在紧轴段附近一致趋零。常数在更小的紧轴段可共用。

令 $\omega$ 为 $v$ 或任一标量分量，$\pm\omega+C'\Phi$ 次调和。磨光后用同球边值调和替换，最大原理给 $\omega$ 与替换的差至多 $C'\sup\Phi$（在稍大球取上界）。因调和替换有统一上界和下界，内梯度估计再令磨光尺度趋零得
$$
 \operatorname{osc}_{B_{\lambda R}\setminus\mathrm{axis}}\omega
       \le C\lambda+C'R^\nu,\qquad 0<\lambda<1/2 .
$$
取 $R\downarrow0$ 再令 $\lambda\downarrow0$，得到连续延拓。换回 §3 的原变量时，$Y=Y'+4\sum_{\epsilon_i=-1}\psi_i\chi_i$，每个乘积除以 $\rho^2$ 也趋零，故原归一化势仍有连续零迹。接[边界稿 §10](rotation-edge.md)的一维 Hardy 估计和[重建稿 §§2–4](rotation-spacetime.md)的解析提升即可。此段只处理普通轴点。

## 8. 究竟增加了哪些耦合

**正交等长。** $n\ge2,\ G=dI_n$，则 $\delta^2=d/n$，对任意取向相同。由 (V)，
$$
 0<a\le2,\qquad a\le1+d/n,\qquad d\le 2+a .
$$
取 $a=\min(2,1+d/n)$ 得到 §1 的闭区间，包括端点。取严格内点 $3<d<\min(4,3n/(n-1))$，可选 $d-2<a<\min(2,1+d/n)$。因为在紧单纯形上的最小值连续，充分小的任意矩阵扰动也可容许，包含不等长且非正交的行。

**两条等长的行。** 令 $G_{11}=G_{22}=d,\ b=|\alpha_1\cdot\alpha_2|$，$0\le b\le d$。取正内积的方向，$\delta^2=(d+b)/2$。判据等价于
$$
                         d+b\le6,\qquad d-b\le4 .
$$
事实上需要 $d+b-2\le a\le\min(4,2+2b,1+(d+b)/2)$ 且 $a>0$。取负内积若通过，则由 $d-b\le2+a,\ a\le2-2b$ 得 $d+b\le4$，没有额外范围。例如
$$
              G=\begin{pmatrix}5&1\\1&5\end{pmatrix},\qquad a=4.
$$
该矩阵正定。两条独立行均可取长度 $\sqrt5$。允许任意两个实电荷和任意有限 $J$。

**和旧结果核对。** [单强耦合行条件 (M)](rotation-joint.md)及[旧分组条件 (P)](rotation-face.md)无法把两条长度平方严格超过 3 的行都放进来。后者每个弱行即使只看自身也需要 $2G_{ii}<3+G_{ii}$。对 $G=(d-b)I+b\mathbf 1\mathbf 1^{\mathsf T}$ 且 $d>b$，一组非零电荷若能按[旧恢复公式](rotation-section.md)合并，则同组内 $(\alpha_i-\alpha_j)\cdot\beta_{\rm eff}=0$ 要求
$$
                    (d-b)(Q_i^2-Q_j^2)=0 .
$$
因此取绝对值互异的非零电荷时，旧恢复也不能合并。正定例中 $\sum Q_i^2\alpha_i\ne0$，常标量配平闭式不适用。旧开放性可为固定数据给出小邻域，未给出这里对全部荷与旋转同时有效的区间。上述对比仅针对项目中这些具体充分条件。

## 9. 对任意多条强耦合行，当前判据究竟能走多远

可同时优化耦合长度和方向，确定本方法的限制。对 $n\ge2$，记 $D$ 为 $G$ 的平均对角元，$B$ 为选定符号后全部非对角元的平均。**在 (V) 内**，若标量维数足够，则 $D$ 的最大值和最短行长度平方的最大值相同，均为
$$
 D_*(n)=
 \begin{cases}
 3+4/n,&2\le n\le8,\\
 3(n-1)/(n-2),&n\ge8.
 \end{cases}\tag{4}
$$
对每个有限 $n$ 都严格大于 3，却不容许一个与 $n$ 无关的正增量。

**上界。** 将 (V) 逐对平均，再用 $c_i c_j\le(c_i^2+c_j^2)/2$，得
$$
 B\ge a/2-1,\qquad D+B\le 2+a .
$$
均匀凸组合给 $0\le D+(n-1)B$ 和 $a\le1+[D+(n-1)B]/n$。因此
$$
 D-B\le4,\qquad (n-1)D+B\le3n .
$$
相加得 $D\le3+4/n$。当 $n>2$，再用 $B\ge-D/(n-1)$ 得另一界。两者在 $n=8$ 交接。

**同时达到。** 取 $G=(D-B)I+B\mathbf1\mathbf1^{\mathsf T}$，$D=D_*(n)$。两段分别取
$$
 (B,a)=(4/n-1,8/n),\qquad
 (B,a)=(-3/(n-2),1).
$$
特征值为 $D-B>0$ 及 $D+(n-1)B\ge0$。对单纯形的 $\lambda$ 有 $\lambda^{\mathsf T}G\lambda=B+(D-B)\sum\lambda_i^2$，最小值在均匀组合取得。代回即满足 (V)。所有行都达到 (4)。

**取等限制。** 两段的等号都迫使 $(n-1)D+B=3n$，亦即 $D+B=2+a$ 和均匀组合界同时取等。每对的根式界及算术几何平均都必须取等，故所有 $c_i$ 相同，所有非对角元相同。选定通过的取向后，等号的 $G,a$ 唯一。$n<8$ 时需 $k\ge n$，$n\ge8$ 时需 $k\ge n-1$。这里没有推断低秩矩阵无正则解。

## 10. 固定多个强耦合场后，增加场数不必一直降低上限

(4) 限制的是把全部场都放入同一对数时的平均值。若只要求一部分行很强，可以让它们单独共用中心势，其余行接[旧分组估计 §§6–8](rotation-face.md)。

**条件。** 选一个非空子集 $C$ 满足 (V)，且 $G_{ii}<3+a$、所有非对角的根式上界严格。其余行分成任意有限多组，每组满足旧条件 (P)，即存在 $a_j>0$ 使组内所有 $i,j$ 有
$$
            a_j\le1+G_{ij},\qquad a_j+2>2G_{ij}.
$$
不同组之间及各组与 $C$ 之间要求 $|G_{ij}|\le1$。所有电荷仍独立，$J$ 任意有限。

**为什么强耦合行不再受新增场数影响。** 先只算 $C$。由上界的严格性，可在 §5 的横向证明中对 $G+\xi\mathbf1\mathbf1^{\mathsf T}$ 取充分小的 $\xi>0$。于是原有 $Q\ge2\xi |x|^2|q|^2$。这只用于估计，并未改变物理耦合。把 §4 的 $r$ 略减，保持 $r\ge1$，横向项仍有 $\xi |x|^2|q|^2$ 的余量。同时
$$
 r(4+a-4r)>0,\qquad 8-ar>0 .
$$
故一般 $r$ 的 $\mathcal R$ 控制 $|q-2(r-1)Zx|^2$、$(|x|^2+U^2)|q|^2$ 和 $(1+|x|^2+U^2)Z^2$。由三角不等式还控制 $|q|^2$。这给出不依赖势大小的 $\mathcal R\ge c W(|q|^2+Z^2)$。对偶相加得到 $\Delta\Phi\ge c' K_C$，其中 $K_C=|p_C|^2+|q_C|^2+2Z^2$。

**纳入其余场。** 记其余组的旧电磁对数和为 $F$，逐方向 $f=\Delta F$。组外项系数非负，故旧估计仍成立。先对 $F$ 跨轴。在较小圆柱里，记 $I=C^c$，
$$
\begin{aligned}
 E&=\sum_I(p_i^2+q_i^2),\quad D_0=\sum_I(y_i p_i-x_i q_i),\\
 R_0&=\sum_I[X'_i q_i-y_iB_i p_i+Z(x_i p_i+y_i q_i)],\\
 &D_0^2\le C_0 f,\qquad E+|R_0|\le\varepsilon Z^2+C_\varepsilon f .
\end{aligned}
$$
这正是旧分组稿 §8 的估计，推导只用被估计的组和非负的组外项，无须外面只有一行。

## 11. 联合估计如何在同一个解上闭合

在 §10 的混合情形，取 $U=z-x_C\cdot y_C$ 和 $V=-z-x_C\cdot y_C$，其中 $z,Z$ 仍含全部行。只在纯 $C$ 的代数公式里把 $Z$ 换成 $\widehat Z=Z+D_0$，则 $dU$ 和 $dW$ 恰好等于实际值。令 $B_0=Z^2-\widehat Z^2$。由 §3 的散度方程，实际二阶表达式减去平移后的纯 $C$ 表达式为
$$
\begin{aligned}
 [x_C\cdot\Delta x_C]_{\rm diff}
 &=\sum_{i\in C}x_i^2\sum_{j\in I}[(1+G_{ij})p_j^2+(1-G_{ij})q_j^2]\\
 &\quad+2|x_C|^2B_0-2D_0 x_C\cdot q_C,\\
 [U\Delta U]_{\rm diff}
 &=U^2(2E+4B_0)+U(2R_0-4D_0x_C\cdot p_C).
\end{aligned}
$$
第二式用 $\operatorname{div}D_0-H D_0=2R_0$。对偶交换时 $D_0,R_0$ 同时变号。由于 $W$ 控制 $1+|x_C|^2+U^2$，两个对数的总误差至多
$$
 C_1\left(E+|R_0|+D_0^2+|D_0|\sqrt{K_C}\right)
 \le\varepsilon K_C+C'_\varepsilon f .
$$
这里重新选择了 §10 中的小常数。再用 $2\widehat Z^2\ge Z^2-2D_0^2$，将小项吸收进 $c'K_C/2$。因 $E\le Z^2+C_2 f$，取足够大的固定 $b>0$ 便得
$$
               \Delta(\Phi+b F)\ge c''(K_C+E),\qquad c''>0 .
$$
在较小圆柱按 §6 截断，得到同样的源积分结论。无须对强耦合行的势或未控制的 $H$ 预设上界。

**实际新增的联合范围。** 例如取两行长度平方 $d=9/2$、内积 $1$，选 $a=15/4$。这时 $\delta^2=11/4$，根式为 $9/4>2$。可加任意多条两两正交且正交于这两行、长度平方小于 3 的行，分别自成一组。两条强耦合行的长度不必随新增行数下降。所有通量均可非零且取不同绝对值。这里的矩阵检验常数可依赖场数。若只保留这两条强耦合行，则 §8 允许 $d=5$，含等号的强耦合行拼接尚未由本段得到。

## 12. 回到四维，逐层说明仍缺什么

**第一步，取到极小值。** [直接法 §§2–7](rotation-direct.md)在指定 $A,h,Q,J$ 后，以外轴上势的跳跃固定电荷和角动量。该稿给出有限能量极小映射、轴外解析性及视界轴段内部的正则性。此步允许任意实矩阵，取到极小值本身并未排除外轴奇点。

**第二步，排除边界坏点。** 无穷远用[边界稿 §12](rotation-edge.md)，两极用[端点稿 §§2–4](rotation-rod.md)。对余下两段普通外轴，§§3–6 证明每一点的源积分有限，§7 另给出衰减。这里是本轮扩大矩阵范围的位置。比较函数只在局部使用，根本不要求重定全局轴值。

**第三步，恢复解。** [重建稿 §§5–8](rotation-spacetime.md)用原势积分得到度规和规范场，反代原方程，按渐近平坦端定积分常数。现在每段普通轴都正则，该稿 §7.1 的 $f_s=x_s$ 连同各段无穷远的 $f-x\to0$ 给出 $f=x$。这里 $x$ 为重建稿的度规修正。这一步去掉锥缺陷，再在两极与分叉视界换坐标。按[外区稿 §§9–11](rotation-section.md)，开外区全局双曲，接上薄的未来内侧邻域后可相对所选无穷远讨论事件视界。该推论依赖上述纸笔输入，未独立复证全部前稿。没有推广到最大延拓、任意维或动力学稳定性。

**尚缺的桥梁。**

1. 对一般矩阵，仍需排除普通轴的源积分发散，或另行构造一支处处正则的解。条件 (V) 外仍有其他已知充分条件。两者都不覆盖的数据仍待解决。
2. 对一般指定质量，还需确定 $h\mapsto M_{\rm ADM}$ 的像。非极端数据的结论没有给出 $h\downarrow0$ 时保持正面积和光滑性的估计。
3. 即使每个矩阵都有正则外区，从极小映射到有限公式仍缺可解结构。能量取极小、无限级数收敛或沿未知势作求积都不能替代该步。现有配平闭式的取值范围本轮没有改变。

**下一项直接检验。** 争取仅用有限能量、局部极小性与轴迹，对任意固定 $A$ 证明普通轴心 $P$ 满足
$$
 \liminf_{R\downarrow0}\frac1R\int_{B_R(P)}\mathcal K\,d^3\xi=0
$$
即可。这里用[几何稿 §1 的结论二](rotation-orbit.md)作桥梁，该稿在坏点给出了所有充分小半径的严格正下界，体积规范相差固定因子。没有这条前稿时，可改为直接对[边界稿](rotation-edge.md)的完整 $E_P(R)/R$ 证明同样的下极限为零，再用其小能量判据。单独的源密度趋零并不自动保证 Newton 积分可和。

## 13. 复核、文献与复现

**形式化边界。** 以下 Lean 模块使用实际有限指标集。输入 $G$ 的对称性和 $2G_{ij}\le G_{ii}+G_{jj}$，对真实 Gram 矩阵后者由行差的范数平方给出。用 §2 的齐次式输入凸包条件，用 $c_i^2=3+a-G_{ii}$ 和乘积界输入根式条件。取非负平方根满足这些输入。

- [VectorGram](../LeanSmallProblems/BlackHoles/RotationVectorGram.lean) 核对 §5 的两个充分方向，含任意有限双和、带符号交叉项和横向平方下界。
- [JointVector](../LeanSmallProblems/BlackHoles/RotationJointVector.lean) 从 §3 的导数表达式核对配方、两个对数的抵消及有界后的强制性。
- [VectorRange](../LeanSmallProblems/BlackHoles/RotationVectorRange.lean) 的 $\mathtt{matrixRange}$ 核对等长正交时的参数范围，含端点与反向常向量测试。
- [VectorBridge](../LeanSmallProblems/BlackHoles/RotationVectorBridge.lean) 用 $\mathtt{fromTest}$ 从有限向量构造内积数据，$\mathtt{comparison}$ 给出 (2) 的非负结论和 (3)，$\mathtt{diagonalTest}$ 将 §1 的正交范围接入该结论。代码中 $z$ 实参代表 $Z$ 的分量，两侧 $\mathtt{Jet.u}$ 分别为 $U,V$。

用 Lean MCP 的 $\mathtt{lean\_diagnostic\_messages}$ 及 $\mathtt{lean\_verify}$ 检查，并用 Lake 独立构建黑洞模块、核查公理。两批 MCP 返回全部结果后，Python 关闭异步管道时记录了事件循环已关闭的异常。保留原始日志。可在复现包根目录执行

~~~text
lake build LeanSmallProblems.BlackHoles
lake env lean checks/vector-axioms.lean
~~~

**纸笔范围。** 包括原作用量的变分与 §3 的几何对应、凸包解释、§5 的反向、跨轴分析、一般取等优化、混合分组与四维应用。没有将 Einstein 方程的解存在性作为 Lean 的结论。

**文献对照。** 检索了项目旧稿、Lean 参考库 physlib 及 alphaXiv。核对 [Yazadjiev](https://arxiv.org/abs/1009.2442) 的单场轴向约化及 $\alpha^2\le3$ 唯一性，后者以已有规则黑洞为前提。[Herdeiro、Radu、dos Santos Costa Filho](https://arxiv.org/abs/2506.15798) 给出一般单场耦合的数值旋转解。[Huang 与 Chen](https://arxiv.org/abs/2610.06037) 的两场构造使用特定种子和常系数映射，电荷变化受限。这些工作可核对约定及特殊情形，未据此推断多场任意耦合下存在或不存在闭式。未作原创性或优先权认定。
