# 给定质量、电荷和角动量的统一局部构造

**后续进展。** [哪些参数可以同时任意取值](rotation-spins.md) 在已知的 Kaluza–Klein 显式族内，直接用视界方程处理固定质量下的强旋转，并区分单独与联合可行性。

## 1. 从任选尺度到指定质量

[统一构造稿](rotation-unified.md) §16 可以按比例放大解，但放大后的质量由解本身决定。本稿把质量作为输入。关键是对时间平移和所有方位旋转使用同一条通量公式，在一个固定球面读取质量和角动量，再将它们放入同一个非线性问题。

**条件结论。** 对每个固定 $D\ge4$，记
$$
 n=D-1,\qquad a=D-3,\qquad p=(a+1)/a,\qquad
 \Omega=|S^{n-1}|.
$$
采用前稿无势、无宇宙学常数、无 Chern–Simons 项的指数耦合模型，标量动能系数为 $-1/2$，Maxwell 项为 $-e^{-\alpha_i\cdot\sigma}F_i^2$。取有限个场、任意有限维欧氏标量空间及任意实耦合行 $\alpha_i$。使用归一化 $M=16\pi G_{\rm N}M_{\rm ADM}/[(n-1)\Omega]$，$J_l=8\pi G_{\rm N}J_{l,\rm ADM}/\Omega$，$Q_i$ 是电势在远端的 $r^{-a}$ 系数所对应的电通量。

令 $G_{ij}=\alpha_i\cdot\alpha_j$，给定 $M>0$ 和带符号的 $Q,J$。设
$$
 \Lambda(Q)=\max\left\{\sum_iQ_i^2,\ \max_i\sum_j |G_{ij}|Q_j^2\right\}.
$$
在 §8 所列几何分析前提下，存在 $\epsilon_D>0$，使
$$
 \boxed{\quad \Lambda(Q)/M^2\le\epsilon_D,\qquad
             \|J\|_\infty/M^p\le\epsilon_D\quad}
$$
保证在相应质量的静态真空解附近有带这些数据的定常外区分支。常数可在选择场数、耦合矩阵和目标质量之前确定。它依赖维数、范数与归一化，本文没有给数值。

因此对任一组固定的有限 $Q,J,\alpha$，每个满足下式的正质量都在条件覆盖范围内，
$$
 M\ge\max\!\left\{\sqrt{\Lambda(Q)/\epsilon_D},\
                (\|J\|_\infty/\epsilon_D)^{1/p}\right\}.
$$
这里容许任意大的有量纲数据，仍限制无量纲强度。Lean 验证抽象非线性定理及缩放，几何连接是待独立复核的纸笔论证。

## 2. 在一个球面同时读出时间和旋转通量

取末端非旋转坐标，$T=\partial_t$，$\eta_l=\partial_{\phi_l}$，$K$ 为它们的任一常系数线性组合。要求标量和全局势在这些对称下不变。记 $z_i=\alpha_i\cdot\sigma$，$D_i^{cb}=e^{-z_i}F_i^{cb}$。在末端把势移到零渐近电势的规范，
$$
 A_i=\mathcal A_i-\Phi_i\,dt,\qquad
 \Phi_i=\lim_{r\to\infty}\mathcal A_i(T).
$$
这里只在读数球及其外面使用 $A_i$，视界附近仍保留原来的光滑势。忽略这个常数会使质量通量多出与电荷有关的项。

在已满足原方程的解上，Killing 恒等式和 Einstein 方程给出
$$
 \nabla_c(dK^\flat)^{ct}=-2 R^t{}_bK^b,\qquad
 R^t{}_bK^b=2\sum_i\left(D_i^{ct}\partial_c A_i(K)
               -\frac{K^t}{2(D-2)}D_i^{cb}F_{i\,cb}\right).
$$
标量项因 $K\sigma=0$ 消去。第一项用了 $K^b F_{i\,bc}=-\partial_c A_i(K)$。由 Maxwell 方程和反对称性，
$$
 \nabla_c(D_i^{cb}A_{i\,b})=\tfrac12 D_i^{cb}F_{i\,cb}.
$$
因 $K^t$ 为常数，下面的坐标密度满足 $\partial_c\mathcal I^c_K=0$，
$$
 \mathcal I^c_K=\sqrt{-g}\left[(dK^\flat)^{ct}
 +4\sum_i\left(D_i^{ct} A_i(K)
 -\frac{K^t}{D-2}D_i^{cb}A_{i\,b}\right)\right].
$$
这里前两类带上标 $ct$ 的项按反对称二张量取散度，最后一项按向量取散度。对定常切片上的环带积分可知 $\int_{S_r}\mathcal I^r_K\,d^{n-1}\theta$ 不随半径改变。

取 $K=T$ 时将积分除以 $a\Omega$ 得质量读数，取 $K=\eta_l$ 时除以 $-2\Omega$ 得角动量读数。电荷读数为 $\int_{S_r}\sqrt{-g}\,D_i^{rt}\,d^{n-1}\theta/(a\Omega)$。对不同场的势与电通量逐一配对。试探度规上这些是**固定球面的函数**，不对试探值使用守恒律。

## 3. 固定周期下的解析几何映射

使用[真空线性稿](rotation-vacuum.md) 的单位背景 $f=1-r^{-a}$，周期 $4\pi/a$。取 $a/2<\delta<a$，正则阶数 $m\ge6$，Hölder 指数 $0<\nu<1$，沿用该稿的对称子空间。记度规及衰减场空间为 $X=C^{m+2,\nu}_{-\delta}$，方程空间为 $Y=C^{m,\nu}_{-\delta-2}$，各自取相应张量类型。

**两个标架。** 在视界共转标架用光滑圆作用，在末端用非旋转标架。过渡用
$$
 S_\omega v=v+\chi(r)\,d\tau(v)\sum_l\omega_l\eta_l,
$$
其中 $\chi$ 在内端取零，读数球以前已变成一。实际度规为 $S_\omega^*(g_0+h)$，参考度规为 $S_\omega^*g_0$，势为 $S_\omega^*(b+\Phi\chi\,d\tau)$。方程输出转回同一标架。紧过渡区内 $S_\omega$ 及其逆是解析参数族。末端对不变场，常转角标架局部就是变角坐标，所有自然方程及同时变换参考度规的 DeTurck 项都消去这个拉回。因而在末端不会产生 $\omega r$ 的范数损失。固定球读数使用末端非旋转的 $T$。

在复化欧氏方程上取 $\tau=it,\ \omega=-i\Omega_H,\ \Phi=-i\Phi_L$ 对应的实子空间。这个实结构是时间反射与复共轭的组合。齐次真空逆保持该子空间。只对小参数使用解析性，延拓并不需要截断函数对 $r$ 解析。

**几何逆。** 设 $\mathcal T$ 为暂定的 Ricci 源，$L$ 为暂定的几何角动量。考虑
$$
 (h,\omega)\longmapsto
 \left(\operatorname{Ric}^{H}(g),\ \mathcal J_{\rm geom}(g)\right).
$$
在紧区，逆矩阵、度量行列式的选定平方根、微分及乘法都给出局部解析运算。末端的线性二阶项落在 $Y$，二次项如 $h\partial^2 h$、$(\partial h)^2$ 衰减为 $r^{-2\delta-2}$。读数球只涉及有限阶迹。由真空度规逆与 §4 的角动量导数，解析逆函数定理给出 $g=\mathcal G(\mathcal T,L)$。此时无需要求 $\mathcal T$ 守恒。

## 4. 为什么边界参数不相互抵消

**角速度导数。** 以下用实时间符号。令 $\lambda_l$ 为第 $l$ 个旋转平面方向余弦的平方，故 $\int\lambda_l\,d\Omega=2\Omega/n$。将 [Myers–Perry 真空族的前稿表达式](rotation-unified.md) §7 取零电荷，在单位质量参数、零自旋处对第 $l$ 个自旋求导。在非旋转末端唯一的混合分量为
$$
 h_{t\phi_l}=-r^{-a}\lambda_l .
$$
角速度导数为一，视界位置和周期的一阶变化为零。共转标架中的该分量变为 $(r^2-r^{-a})\lambda_l$，在收缩端有因子 $r-1$，故换回欧氏符号后光滑。各轴上的 $\lambda_l d\phi_l$ 也是光滑形式。

若试探导数带规范误差，用真空一形式逆解线性规范方程，加入相应 Lie 导数。误差在紧区光滑，在末端混合项是球面 Killing 形式乘径向系数，散度和迹皆零，规范误差在那里为零。纯坐标变化不改变背景守恒积分，因其拉回等价于移动同调球面，且生成元与旋转对易。

计算通量时，逆度规的变化也要保留。对 $K=\eta_l$，
$$
 \dot{(d\eta_l^\flat)^{rt}}
 =-\partial_r h_{t\phi_l}
   +f\,\dot g^{t\phi_l}\partial_r(r^2\lambda_l)
 =-(a+2)r^{-a-1}\lambda_l .
$$
积分后除以 $-2\Omega$ 得一，其余旋转平面的交叉导数为零。这就是固定源时转角到几何角动量的导数矩阵。质量的背景读数由 $(dT^\flat)^{rt}=f'$ 给出一。

**单位电通量。** 在真空取 $\mathcal A=-f\,dt$，它在视界正则，远端常数为 $-1$，$F^{rt}=a r^{-a-1}$，电通量为一。因此在齐次势逆之外加入常电势参数和一个通量方程，所得线性块可逆。对小的 $g-g_0,z$，用解析逆解
$$
 \delta_g(e^{-z}d\mathcal A)+d\delta_g\mathcal A=0
$$
及单位电通量条件。同时反射对称使势只沿时间和方位角，度规在这些方向与其余方向之间分块，故 $\delta_g\mathcal A=0$。此逆允许各场共用，零电荷项也不用除以电荷。

## 5. 先解决质量与角动量的相互依赖

引入归一化目标
$$
 q_i=Q_i/M,\qquad j=J/M^p .
$$
在周期固定的辅助问题中，质量记为 $\mu$，总角动量记为 $k$。若要求长度放大后数据准确，辅助问题的电荷和角动量必须是
$$
 \widehat Q_i=\mu q_i,\qquad k=\mu^p j .
$$
困难在于 $\mu$ 本身也由旋转和物质决定。直接将辅助质量置一会漏掉这个变化。

取共用输入 $u=(\mathcal T,B,C)$。其中 $B$ 是全部场对角动量的通量修正，$C$ 是对质量的通量修正。对试探的 $k$ 令
$$
 g=\mathcal G(\mathcal T,k-B),\qquad
 m(u,k)=\mathcal M_{\rm geom}(g)+C .
$$
这些量由同一球面读取，故解析且 $m(0,0)=1$。缩小邻域使 $m>0$。对任意固定 $D$，实数幂 $m^p=\exp(p\log m)$ 在这里解析。

**解决反馈。** 置 $x=(u,j)$，$c(x,k)=m(u,k)^p-1$，考虑映射
$$
 (x,k)\longmapsto (x,k-c(x,k)j).
$$
在原点 $c$ 和 $j$ 同时为零，故乘积项的一阶导数为零，整个映射的一阶导数为恒等。这一步无需先估计质量随自旋变化的导数。将局部解析逆作用到 $(x,j)$，其末分量就是唯一的小解
$$
 k=j+c(x,k)j=m(u,k)^p j .
$$
由此得到单值解析的 $k(u,j),\,g(u,j),\,\mu(u,j)=m(u,k(u,j))$。在选定邻域内可要求 $1/2<\mu<2$。

这里的 $B,C$ 还没有按物质场求和。下一步将它们连同 $\mathcal T$ 一并作为不动点未知量，保证质量修正与角动量修正不会重复计入。整个过程只解了一次不随电荷数变化的几何问题。

## 6. 一个解析响应覆盖任意有限个场

取 $E$ 为引力源、角动量修正、质量修正和标量源的直积 Banach 空间，用最大范数。取 $X=(X_0,X_1,\ldots,X_N)$，从 $X_0$ 只读 §5 的 $u$，从 $X_i$ 只读标量源 $U_i$。所有行保留相同类型，未读取的分量由不动点方程确定。

固定 $g=g(u,j)$，解 $z=\Box_g^{-1}U_i$，按 §4 得单位势和场强 $\widehat F$。置 $S=-e^{-z}\widehat F^2,\ P=\Box_g^{-1} S$。定义单场响应 $F(j,X_0,X_i)\in E$，其四个分量依次为

- 张量 $2e^{-z}(\widehat F_{ac}\widehat F_b{}^c-g_{ab}\widehat F^2/[2(D-2)])+\frac12\operatorname{sym}(dP\otimes dz)$，对称化取平均。
- §2 的单位场方位通量修正。
- §2 的单位场时间通量修正。
- 标量源 $S$。

度规和函数逆、单位势以及固定球积分在共同邻域解析。乘积在远端至少按 $r^{-2\delta-2}$ 衰减。定义矩阵
$$
 K_{0i}=q_i^2,\qquad K_{hi}=G_{hi}q_i^2\quad(h\ge1).
$$
实际迭代为
$$
 X_b=\sum_i K_{bi} H(j,X_0,X_i),\qquad H=\mu(u,j)^2 F .
$$
因 $\mu$ 不依赖标签，这恰好是用实际辅助电荷 $\mu q_i$ 混合原响应。质量修正虽依赖所有场，仍只占共用输入的一个实数分量。

**统一半径。** 原点解析蕴含严格可微，故有一个小闭球使 $\|H\|\le B_*$ 且 Lipschitz 常数至多 $L_*$，两常数可取正。将半径 $R$ 缩至几何映射的定义域内，取
$$
 \epsilon_D=\min\{R,\ R/B_*,\ 1/(2L_*)\}.
$$
读取 $(j,X_0,X_i)$ 对 $X$ 的 Lipschitz 常数至多一。若最大绝对行和与 $\|j\|$ 均至多 $\epsilon_D$，迭代保持闭球且压缩率至多 $1/2$。由此得唯一球内不动点。对固定有限标签，解析隐函数定理还给开邻域内的解析依赖。唯一性只针对选定的辅助方程和小邻域。

## 7. 闭合场方程并恢复实际数据

记 $w_i=(\mu q_i)^2$。不动点的标量行给 $U_h=\sum_i G_{hi}w_i S_i$。使用同一个函数逆，定义
$$
 \sigma=\sum_i w_i\alpha_i P_i,\qquad F_i=\mu q_i\widehat F_i .
$$
则 $z_h=\alpha_h\cdot\sigma$ 且
$$
 \sum_i w_i\,dP_i\otimes dz_i=d\sigma\cdot d\sigma .
$$
故第零行恢复全部引力源，同时恢复 §2 的 $B,C$，因为通量修正对势和场强是双线性的。标量和 Maxwell 方程均成立。由应力守恒，DeTurck 规范量满足齐次向量方程。它在末端为 $O(r^{-1-\delta})$，在低一阶的空间中用真空一形式逆及小扰动排除。此后方可用 §2 的守恒律。

**无穷远。** 在非旋转标架中 $A_i=O(r^{-\delta})$，$F_i=O(r^{-1-\delta})$，$\eta_l$ 的长度为 $O(r)$，时间平移长度有界。单位面积估计乘 $O(r^{a+1})$ 的球面积后，质量修正为 $O(r^{a-1-2\delta})$，角动量修正为 $O(r^{a-2\delta})$，均趋零。于是辅助解在无穷远的归一化 Komar 质量、总角动量和电荷分别为 $\mu,k,\mu q$。

**长度放大。** 取
$$
 s=(M/\mu)^{1/a}>0,\qquad
 g_s=s^2 g,\quad F_{i,s}=s F_i,\quad\sigma_s=\sigma .
$$
按[统一构造稿](rotation-unified.md) §16 在末端恢复物理长度和时间单位。质量、电荷与角动量精确变为
$$
 s^a\mu=M,\qquad s^a\mu q_i=Q_i,\qquad
 s^{a+1}\mu^p j_l=M^p j_l=J_l .
$$
全部耦合保持原值。质量可以预先指定，是因为先用质量比值组织输入，并在不动点内部修正自旋与电荷。若只把先前的解再放大一次，三类数据一般不能同时匹配。

## 8. 物理识别、验证范围与剩余问题

**远端质量。** 可按以下路线核对 Komar 与 ADM 读数。用背景各向同性空间坐标 $\rho$，$r=\rho(1+1/(4\rho^a))^{2/a}$。背景的 $g_{tt}+1$ 与 $g_{ij}-\delta_{ij}$ 首项分别为 $\rho^{-a}$ 和 $\delta_{ij}\rho^{-a}/a$。在已去规范的末端，相对背景的张量差 $h$ 满足
$$
 \Delta_{\rm flat}h=O(\rho^{-2-2\delta}) .
$$
这是因为规范固定方程的二阶系数差乘 $\partial^2 h$、一阶乘积和物质项均有该衰减，背景交叉项更快。取径向截断延至全空间。因 $2\delta>a$，右端可积，牛顿势给各分量常数乘 $\rho^{-a}$ 加 $o(\rho^{-a})$。把积分分为固定内球、到 $\rho/2$ 的尾部及其外部，最后一部分为 $O(\rho^{-2\delta})$。内点估计给余项的一阶导数为 $o(\rho^{-a-1})$。相差的整调和衰减项为零。

记总度规的时间和空间首项系数为 $c,d_{ij}$。相对背景的 Bianchi 规范在首阶给 $d_{ij}=\delta_{ij}(\operatorname{tr}d-c)/2$，故 $d_{ij}=c\delta_{ij}/a$。代入归一化 ADM 积分得 $c$，与时间 Komar 读数一致。旋转 Killing 场切于空间切片和读数球，Komar 角动量按法向分解等于同归一化的外曲率积分，迹项因切向性消失。

**保留的几何前提。** 使用[真空线性稿](rotation-vacuum.md) 的加权同构、椭圆正则性、对称规范和[统一构造稿](rotation-unified.md) §18 的实时间延拓。尤其仍需独立复核几何逆、复化实结构、收缩端到局部分叉视界的过渡以及上述渐近论证。本稿讨论定义在整个外区的近真空定常分支，不判定完整因果延拓，不覆盖任意固定质量下的强场数据。

**Lean 边界。** [统一半径](../LeanSmallProblems/BlackHoles/RotationUniformResponse.lean) 从解析性推出任意有限行系统的统一存在唯一性。[质量反馈](../LeanSmallProblems/BlackHoles/RotationMassControl.lean) 对解析且基点消失的乘子证明局部解析反馈，并验证尺度幂次。[指定数据](../LeanSmallProblems/BlackHoles/RotationPrescribedData.lean) 的 `prescribed` 接收解析的质量函数和单场响应，给出含未知质量因子的唯一小不动点及同时恢复三类数据的尺度。九个定理仅使用标准公理。张量方程、通量守恒、ADM 识别和几何响应的解析性均未形式化。尚未独立复核或核查首创性。

## 9. 从光滑收缩端到外区的因果结构

本节补充 §8 的几何检查。以下仍以在上述对称空间内得到小而光滑的解、收缩端附近选择解析参考度规且解析椭圆正则性适用为前提。

**分叉面。** 在共转图内设法平面坐标 $(x,y)=(s\cos\vartheta,s\sin\vartheta)$，$\vartheta=a\tau/2$。用
$$
 u=x^2+y^2,\quad b=x\,dx+y\,dy,\quad c=x\,dy-y\,dx .
$$
圆不变的解析系数是 $u$ 及球面坐标的解析函数。混合一形式由 $b,c$ 生成，法向二张量由 $dx^2+dy^2,b^2,b\odot c,c^2$ 生成。这也可在 $x\pm iy$ 的幂级数中按旋转权逐项配对得到。将 $y=i v$，再令 $U=x-v,\ V=x+v$，则
$$
 u=UV,\qquad b=\tfrac12 d(UV),\qquad
 c=\tfrac i2(U\,dV-V\,dU),\qquad dx^2+dy^2=dU\odot dV .
$$
实结构使含一个 $c$ 的虚系数转为实系数，延拓后的张量在 $U=0$ 和 $V=0$ 均光滑。由小扰动保持非退化。场方程在相交开集成立，解析性给出局部延拓。共转生成元为 $\frac a2(V\partial_V-U\partial_U)$。在 $U=0$ 它的度规对偶正比于 $dU$，在 $V=0$ 同理，得到局部分叉 Killing 视界。辅助表面引力大小为 $a/2$，放大后为 $a/(2s_{\rm scale})$，其中 $s_{\rm scale}$ 是 §7 的长度倍数。旋转轴用原光滑直角图，保持原环面周期。

**外区切片。** 在 $r>1$，局部写成 $-N^2dt^2+h_{ij}(dx^i+\beta^i dt)(dx^j+\beta^jdt)$。由同时反射，位移 $\beta$ 沿方位方向，在半径方向为零。共转图内 $N\asymp s$，空间度规一致正定。该结论来自上面展开中 $g_{tt}=-c_0s^2+O(s^4)$、$c_0>0$ 和 $g_{tA}=O(s^2)$。中间紧环带及非旋转远端由小扰动保持 $h>0,N>0$。故 $t$ 是时间函数。

以 $t$ 参数化因果曲线，$|\dot x+\beta|_h\le N$。内端有 $|ds/dt|\le C s$，远端有 $|dr/dt|\le C$。有限时间内曲线不能逃至任一端，在紧环带中速度有界，若时间有有限端点则曲线可延拓。因此每个不可延拓的外区因果曲线恰过每张等时切片一次。这给出所构造开外区的 Cauchy 切片。判断某个完整时空中相对于未来零无穷远的事件视界，还需指定并分析全局延拓。
