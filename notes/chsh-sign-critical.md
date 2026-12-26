# 第二临界点的有限规模曲线

[有限字母稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/9e408d8363a5e8e2620fa2215df0d1db184ac781/notes/chsh-sign-finite.md)确定了第二临界点两边与交界处的幂次。本篇确定首项常数，以及在 $p^{-1/3}$ 宽的预算区间内连接两边的极限函数。方法是把中心错判允许的预算分一部分给同组误点击，并在同一支撑式里优化。

## 01　定理

沿用前稿。伙伴菜单 $(2,m)$，$p=\lceil m/2\rceil,\ q=\lfloor m/2\rfloor$，固定 Alice、无额外测试、允许共享随机性，限定在保留 $m$ 行的最差比例取等处。用准确预算 $\beta$、归一化量子上确界 $x_{\mathrm Q}$、曲线缺口 $\Delta=X(\beta)-x_{\mathrm Q}$，定义在第 2 页。第二临界点为 $B_d=1/k_d$。

**临界区。** 若 $p^{1/3}(\beta-B_d)\to s\in\mathbb R$，取
$$h_0=(-A s/B)_+,\qquad h>h_0,\qquad
 (A s+B h)j^2h^2=C.$$
该根唯一。常数 $A,B,j,C,D$ 均为正，见第 6 页。则
$$\boxed{\displaystyle
 \lim p^{2/3}\Delta=
 \frac jD\left[A s(h-h_0)+\frac B2(h^2-h_0^2)+(A s+B h)h\right].}$$
在正好临界时 $h=(C/(B j^2))^{1/3}$，极限为 $3B j h^2/(2D)$。第 7 页同时给出两边更宽范围的首项。有限维、空间张量积和交换算子模型分别成立。

## 02　所用的概率约束

对 $0<\tau\le1$，记
$$a=2(1+\tau),\quad b=2(1-\tau),\quad
 h_r=ra+b,\quad l_r=a+(r-2)(a-b),\quad H=h_p+h_q.$$
这里只处理 $\beta=(p l_p+q l_q)/H$ 接近某个有限 $\beta_0\ge B_d$，故最终大于一。把取等表缩到两组字母行和中心行，$x=H D_m(\tau)/2$。$x_{\mathrm Q}$ 是 $x$ 的量子上确界。$X$ 由[联合曲线稿第 2 页](https://github.com/WSGMReallyAi/lean-small-problems/blob/92bc8eba7bc26b865bea643c1f55dfbecab2cb29/notes/chsh-sign-limit.md)定义，$k_d$ 为 $1-4k+k^2+2k^3-k^4=0$ 在 $(0,\sqrt2-1)$ 中的根。

令 $Y,P_0$ 为伙伴的正号及第一组投影。$F=Y+P_0-I,\ G=P_0-Y$，$S$ 为中心反射。使用
$$T=\langle SF\rangle,\quad z=\langle SG\rangle,\quad
 J=(1-T-z)/2,\qquad x=T-E.$$
$E$ 是字母漏报与本组符号误点击之和。$V$ 是同组其他字母点击率之和。三个量 $E,J,V$ 分别计数。绝对距离稿第 9 页给出
$$b_0=1-E-J-\beta x\ge0,\qquad b_0+J\ge\frac{V}{p-1}.$$

**关键调节。** 取 $0<v<1/2,\ 0\le\omega<2v$。置 $D(v)=1+2v(\beta-1)$。直接代入得
$$D(v)x+(2v-\omega)b_0+\omega(b_0+J)
 =v+(1-v)T+v z+\omega J-E.\qquad (1)$$
$\omega$ 是对 $V/(p-1)$ 的价格。它允许中心在几乎不损失总分的条件下，替误点击抵消一部分预算。

## 03　抬高误点击价格后的接触方程

设 $0<k<1$，用低角的平方 $y$ 作参数。为避免混淆，下文中 $u$ 总是角度参数的平方。写
$$c=v-\omega/2,\quad a'=1-v-\omega/2,\quad
 H_0(u)=\sqrt{c^2+((a')^2-c^2)u},$$
$$e_k(t)=\frac{t^2-k^2-(t-k)_+^2}{1-k^2},\quad
 M=1-v-\frac{2k}{1+k},$$
$$f(u)=M-\omega/2-H_0(u)+e_k(\sqrt u).$$
同前稿，$\mu$ 是 $|F|$ 的谱分布，有 $\delta_E=E-\int e_k\,d\mu\ge0$。中心项用 $S$ 与 $a'F+cG$ 交换，
$$(1-v)T+v z+\omega J\le\omega/2+\int H_0(t^2)\,d\mu.$$
若 $0\le y<k^2$ 且
$$f(y)=0,\qquad f'(y)=0,\qquad (2)$$
则 $f\ge0$。这里 $f$ 在 $[0,k^2]$ 上严格凸，在 $k\le t\le1$ 时 $f(t^2)$ 对 $t$ 严格凹，且 $f(1)=0$。零点恰为 $y,1$。于是由 (1)
$$D(v)x+(2v-\omega)b_0+\omega(b_0+J)
 +\delta_E+\int f(t^2)\,d\mu\le v+M.$$
在测量构造中，若中心用 $(a'F+cG)/H_0(F^2)$，则此式取等。这里未假设每个字母行也达到等号。

## 04　第三个方程固定原始预算

两种角度平方为 $1,y$，质量为 $w,1-w$。令
$$w=\frac{k(1-y)}{(1-k)^2+k(1-y)},\qquad
 E_*=wk+(1-w)y,$$
$$T_*=w+(1-w)\frac{a'y}{H_0(y)},\qquad
 z_*=(1-w)\frac{c(1-y)}{H_0(y)},$$
$$J_*=(1-T_*-z_*)/2,\qquad x_*=T_*-E_*.$$
这是前稿的两角度构造改用第 3 页中心后的极限统计量。$E_*=w e_k(1)+(1-w)e_k(\sqrt y)$，并且在固定 $w,y$ 时右边对截断参数 $k$ 的导数为零。

**第三个接触方程**为
$$\mathcal B(v,k,\omega,y)=\frac{1-E_*-J_*}{x_*}=\beta.\qquad (3)$$
此时 $v+M=D(v)x_*+\omega J_*$。给定 $\beta$，用 (2)–(3) 解出 $v,k,\omega$ 为 $y$ 的函数。沿解曲线有
$$\boxed{D(v)\frac{d x_*}{dy}=-\omega\,\frac{dJ_*}{dy}.}\qquad (4)$$

确实，在 (2) 的两个接触点对 $\omega/2+H_0(u)-e_k(\sqrt u)$ 微分，再以当前的 $w,1-w$ 加权。角度导数由 (2) 消去，截断导数由配重消去。$v$ 的偏导加权后是 $z_*-T_*$，$\omega$ 的偏导是 $J_*$。因此
$$d(v+M)=(1+z_*-T_*)\,dv+J_*\,d\omega.$$
由 (3)，$1+z_*-T_*=2(\beta-1)x_*$。与 $D(v)x_*+\omega J_*$ 的微分相比较即得 (4)。

## 05　局部解存在且价格严格上升

先在 $y=0$ 求解。令
$$k_0=1/\beta,\qquad d(k)=\frac{2k-k^2}{1-k^2},\qquad
 v_0=\frac{1-d(k_0)}2,\quad
 \omega_0=1-\frac{d(k_0)}{(1-k_0)^2}.$$
在 $\beta=B_d$ 处 $\omega_0=0$，其上严格为正，且总小于 $2v_0$。为求导，容许在临界点略下的邻域中暂时取负的 $\omega$。实际用 (1)–(3) 给上界时只取 $\omega\ge0$。

对未知量依次取 $k,v,\omega$，三个方程 $\mathcal B-\beta,f(0),f'(0)$ 的雅可比矩阵为下三角，对角为
$$-1/k_0^2,\qquad -2,\qquad
 -\frac{(1-2v_0)^2}{(2v_0-\omega_0)^2}.$$
故在每个固定 $\beta_0\ge B_d$ 的邻域内存在光滑解。$f(0)$ 取低段公式，在零点可向负 $y$ 光滑延拓。

**偏导的符号。** 在 $y=0$，$\mathcal B=1/k$，且 $\mathcal B_y<0$。将 $\mathcal B-1$ 写为
$$\frac{1+(c-(a'+c)y)/H_0(y)}
 {2[k(1-y)/(1-k)+y(a'/H_0(y)-1)]}.$$
分子导数为负，分母方括号的导数为 $-k/(1-k)+(1-2v)/c>0$，最后用 $f'(0)=0$。从而 $k'(0)=k_0^2\mathcal B_y<0$。由 $f(y)=0$ 得 $v'(0)=-d'(k_0)k'(0)/2$。再对 $f'(y)=0$ 求导，$\omega'(0)$ 等于 $\omega_0$ 视作 $k_0$ 的函数的导数乘 $k'(0)$，再减去 $f''(0)/f'_\omega(0)$，故严格为正。

## 06　最优小角度的标量方程

固定 $\beta_0\ge B_d$，令 $\beta\to\beta_0$。下列不带自变量的常数均在 $\beta=\beta_0,y=0$ 计算，
$$A=\frac{d\omega_0}{d\beta},\qquad B=\omega'(0),\qquad D=D(v_0),$$
$$w_0=\frac{k_0}{1-k_0+k_0^2},\qquad
 C=\left(\frac{k_0(1-w_0)}{1-k_0^2}\right)^2,\qquad
 j=J_*'(0)=\frac{(1-w_0)(a'-c)^2}{4c^2}.$$
第 5 页证明它们都有定义且严格为正。实际预算 $\beta$ 的局部解写为 $v(y),k(y),\omega(y),J_*(y)$，省略与 $\beta$ 的依赖。

若 $\beta\ge B_d$，令 $y_-=0$。若 $\beta<B_d$，取近零处 $\omega(y_-)=0$ 的唯一正根。由前稿的参数公式，均有 $x_*(y_-)=X(\beta)$。令 $y_p>y_-$ 满足
$$\boxed{\omega(y_p) J_*(y_p)^2=C/p.}\qquad (5)$$
由 $J_*(0)=0$、两函数的严格正导数，充分大 $p$ 时局部解唯一且趋于零。

**统一首项。** 对所有以上序列，
$$\boxed{\Delta\sim\int_{y_-}^{y_p}\frac{\omega(t)}{D(v(t))}J_*'(t)\,dt
   +\frac{\omega(y_p)J_*(y_p)}{D(v(y_p))}.}\qquad (6)$$
第一项是 $X(\beta)-x_*(y_p)$，由 (4) 得到。因价格递增，第一项非负且至多为第二项的常数倍。下文简称 $y=y_p$，$J_*=J_*(y)$ 等。注意 $\omega J_*=C/(p J_*)\gg1/p$。

## 07　由统一首项读出各段

若 $\beta_0>B_d$，由 (5) 得 $J_*\sim\sqrt{C/(\omega_0 p)}$。第一项与第二项等价，所以
$$\boxed{\sqrt p\,\Delta\longrightarrow\frac{2\sqrt{C\omega_0}}D.}$$
若 $\beta_0=B_d$ 且 $p^{1/3}(\beta-B_d)\to s$，在 $y=O(p^{-1/3})$ 上有
$$\omega(y)=A(\beta-B_d)+B y+o(p^{-1/3}),\qquad
 J_*(y)=j y+o(p^{-1/3}).$$
(5) 两边乘以 $p$，由严格单调性或在根的两侧夹逼，得 $p^{1/3}y_p\to h$ 和 $p^{1/3}y_-\to h_0$，其中 $h,h_0$ 如第 1 页。代回积分即得临界区公式。

**两侧接近临界点。** 设 $\beta\to B_d$ 但 $p^{1/3}|\beta-B_d|\to\infty$。右侧时 $y_-=0,\ y_p=o(\beta-B_d)$，价格与 $A(\beta-B_d)$ 等价，得到
$$\Delta\sim\frac{2\sqrt{C A(\beta-B_d)}}{D\sqrt p}.$$
左侧时 $y_-\sim A(B_d-\beta)/B$，(5) 给出 $y_p-y_-=O(1/(p y_-^2))=o(y_-)$。第一项比第二项小一个趋零的因子，得到
$$\Delta\sim \frac{C B}{D j A p(B_d-\beta)}.$$
所有这些式子均使用准确 $\beta$，无需把菜单取为偶数。下面证明 (6)。

## 08　近饱和迫使谱质量收敛

只需考虑 $X(\beta)-x=O(\omega J_*)$ 的取等表序列。否则不可能推翻 (6) 的下界。由第 3–4 页
$$D(v)(x_*-x)\ge\delta_E+\int f(t^2)\,d\mu
   +\omega(V/(p-1)-J_*).$$
故 $\delta_E+\int f=O(\omega J_*)=o(1)$。当 $\beta\to\beta_0$，$f$ 一致收敛到仅在 $0,1$ 为零的非负函数。因此 $\mu$ 的每个弱极限支撑在 $0,1$ 上。

**质量唯一。** 若 1 的极限质量为 $w$，则 $E$ 沿此子列趋于 $(1-w)e_{k_0}(0)+w e_{k_0}(1)$。对任意其他固定截断 $k'$，$E\ge\int e_{k'}$。故
$$k'\longmapsto (1-w)e_{k'}(0)+w e_{k'}(1)$$
在内点 $k_0$ 有极大值。令导数为零得 $w=w_0$。于是可以选趋于零的区间 $[0,\varepsilon_p]$，使其谱质量趋于 $1-w_0$。例如先对每个固定小正端点用弱收敛，再按对角法取端点。

令 $\Pi$ 为该区间的谱投影。它与 $P_L,Y_L$ 及一切旁观投影交换，但不预设它与逐字母投影交换。$K=F/\max(k,|F|)$，故 $\|K\Pi\|\to0$。这是下一页保留首项常数的关键。

## 09　字母代价和误点击的准确乘积下界

采用有限字母稿第 4 页记号，$x_i=P_i\psi,\ b_L=\sigma_L K Y_L\psi,\ y_i=P_i b_L,\ u_i=x_i-k y_i,\ d_L=\Pi P_L\psi$。平方和给出
$$\sum_i\big(\|M_i(k x_i-y_i)\|^2+\|(I-M_i)u_i\|^2\big)\le\delta_E,$$
$$\sum_i\|M_i(b_L-y_i)\|^2\le\delta_E,\qquad
 \sum_i\|\Pi M_i b_L\|^2=o(\delta_E).$$
最后一式得自 $\|K\Pi\|\to0$ 和平方和中 $I-K^2$ 的项。

考虑 $k\sum_i\operatorname{Re}\langle u_i,d_L\rangle=k_0(1-w_0)+o(1)$。等号用到按组先求和及 $\|\Pi b_L\|\to0$。未点击部分和 $M_i(kx_i-y_i)$ 的部分各是 $O(\sqrt{\delta_E})$，因为可在右向量插入 $P_i$。剩下 $(1-k^2)M_i y_i$ 的部分用 $y_i=b_L-(b_L-y_i)$ 及 $\sum_i\|M_i d_L\|^2\le1+V$，得到
$$k_0(1-w_0)\le o(1)+(1-k^2)(1+o(1))\sqrt{\delta_E(1+V)}.$$
因此 $V\to\infty$，$\delta_E V\ge C-o(1)$。第 8 页首式推出
$$\begin{aligned}
 D(v)(x_*-x)&\ge(2-o(1))\sqrt{C\omega/(p-1)}-\omega J_*\\
             &=(1-o(1))\omega J_* .
\end{aligned}$$
最后用 (5)。这证明 (6) 的下界，未预设量子上确界取到。

## 10　取整仍可让两项匹配

先用 $r=q$ 做等组构造。给定 $y=y_p,k=k(y),v=v(y),\omega=\omega(y)$，使用联合曲线稿第 8–9 页的傅里叶字母测量，中心换成第 3 页的测量。小块秩为整数 $l$，$\gamma=l/r$。定义
$$D_0=(1-k)^2 w+(1-w)(1-y),\quad
 C_E=\frac{(1-k)^2 w^2}{D_0},\qquad
 C_V=\frac{(1-w)^2(1-y)^2}{D_0}.$$
则 $C_E C_V\to C$，因为 $y\to0$ 且 $w_0=k_0/(1-k_0+k_0^2)$。逐格计算给出
$$E_r=E_*+ C_E\,\gamma/(1-\gamma),$$
$$V=\frac{C_E}{1-\gamma}+\frac{C_V}{\gamma}
    -\frac{[(1-k)w+(1-w)(1-y)]^2}{D_0}.$$
第二式在同组字母的条件投影上求点击总和，再减去正确点击。跨组总量为 $(1-w)^2(1-y)y/(\gamma D_0)$。

选
$$\varepsilon=\sqrt{J_*+1/(pJ_*)},\qquad
 l=\left\lceil(1+\varepsilon)C_V/J_*\right\rceil.$$
由 (5) 知 $\varepsilon\to0,\ l\to\infty,\ l=o(r)$。因此
$$E_r-E_*\sim C_E C_V/(pJ_*)\sim\omega J_*.$$
而 $V/(r-1)\le J_*/(1+\varepsilon)+O(1/p)$。因 $pJ_*\varepsilon\to\infty$，有足够余量容纳下一页的配重改动。

## 11　调整量子态，保持判据精确成立

在第 10 页的量子构造中，把配重公式和点击向量中的 $k$ 换成附近的 $\tilde k$。中心参数 $v,\omega$ 和两个角度保持不变。用 $\widetilde E_r,\widetilde J,\widetilde T,\widetilde x=\widetilde T-\widetilde E_r$ 表示新统计量，要求
$$1-\widetilde E_r-\widetilde J-\beta\widetilde x=0.$$
在 $\tilde k=k$ 时左边为 $(\beta-1)(E_r-E_*)$。左边的导数趋于 $-x_*(0)/k_0^2<0$，因为在 $y=\gamma=0$ 时此式左边为 $x_*(1/\tilde k-\beta)$。由介值定理能取 $\tilde k-k=O(\omega J_*)$。于是 $\widetilde J-J_*=O(\omega J_*^2)$，第 10 页中 $C_V$ 的相对改变量为 $O(\omega J_*)$。均能由取整前留出的余量覆盖。

计算缺口仍用原始 $k$ 截断。两角的谱缺口为零，中心最优，低角仍在截断以下。由第 4 页的导数消去，改权后的 $\delta_E$ 除实际有限秩代价外仅多 $O((\tilde k-k)^2)$。所以
$$D(v)(x_*-\widetilde x)=\delta_E+\omega(\widetilde J-J_*)
  =(1+o(1))\omega J_*.$$
同组误点击已满足中心预算。跨组点击除以 $r$ 后为 $O(yJ_*)=o(1)$，相应上限一致远离零。

若 $p\ne q$，按联合曲线稿第 10–11 页补齐组差及逐组预算。变动为 $O(1/p)=o(\omega J_*)$，不影响首项。组内重标号后得到严格取等的有限维量子表。至此 (6) 两侧均证。

**范围。** 本篇只处理 $\beta\to\beta_0\in[B_d,\infty)$ 的有限极限，第一临界点不在此范围。$\beta\to\infty$ 的准确修正见[单组构造](https://github.com/WSGMReallyAi/lean-small-problems/blob/26533006aedf5cdbcf7914f3195c13f46141185d/notes/chsh-sign-correction.md)。新增部分为纸笔，尚未独立核验。
