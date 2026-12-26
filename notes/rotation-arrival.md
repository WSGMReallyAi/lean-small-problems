# 黑洞缺失质量的距离界与局部损失反例

## 1. 两个不同的量词

在静态球对称、渐近平坦、单实标量、固定通量、正面积光滑视界的模型中，取任意 $D\ge4$。记 $w_*$ 为最低作用量，$B_+$ 为 $(w_*,\infty)$ 内非极端解缺失的质量，$B_{\rm reg}$ 为再计入光滑极端解后仍缺失的质量。

**给定势。** 设 $\phi>0$ 光滑，允许有任意多个峰谷。若某个正整数 $n$ 和常数 $A>0,\ a\ge0$ 满足
$$
 |\phi^{(n+2)}(T)|\le A e^{a|T|},
$$
则在[约束重建](rotation-floor.md)的分析输入下，
$$
 \boxed{\qquad p n>2+a\quad\Longrightarrow\quad
 \sum_{m\in B_+}(m-w_*)^p<\infty .\qquad}                \tag{1}
$$
若沿无界的阶数列可取 $a_n/n\to0$，则所有 $p>0$ 都成立。各阶分别有界或各阶都按同一指数增长已足够。§5 还给出只需检查 $\log\phi$ 的版本。各结论对 $B_{\rm reg}$ 自动成立。

**允许选择势。** [上轮](rotation-trace.md)用小相对高度损失 $d_i$ 上局部损失比 $\rho_i$ 一致趋零来控制相邻间距。现在证明真实缺失并不强迫这一条件。可在一个严格递减、无等势平台的光滑正势中，逐个指定无穷多个插入段的 $\rho_i\in(0,1)$，同时令各段的 $d_i$ 任意小，仍保留原来的稀疏指定质量和任意慢收敛。这些势一般没有第一项的导数控制。

**区别。** (1) 控制每项到下端的距离，强于相邻间距可和。§§6–12 的反例针对局部损失比的必要性。无任何增长限制时，相邻间距是否总有全部正次幂可和性，仍未解决。

## 2. 有序零轨道与归一化

模型用 $R_g-|\partial U|^2/2-W(U)F_{\mu\nu}F^{\mu\nu}$，无标量自势和宇宙学常数。设 $\gamma=2(D-3)/(D-2)$，$T=\sqrt\gamma U$，一个纯电通量 $Q=1$ 和 $W(U)=\gamma/\phi(\sqrt\gamma U)$ 足够。沿用 [Heidenreich 式 (5.31)–(5.32c)](https://arxiv.org/abs/2006.09378) 和[台阶势稿 §2](rotation-stair.md)的径向约化。

$y$ 从无穷远指向视界。令 $B=e^{X/2}$，径向导数记撇号，势的标量导数用下标。$X(0)=T(0)=0,\ X'(0)=M,\ X'(\infty)=h$。有
$$
 T''=2\phi_T/B^2,\quad B''=(h^2-T'^2)B/4,\quad
 (2B')^2+(BT')^2=(hB)^2+4\phi,\quad X'\ge h .
$$

**何时可用有序数据。** (1) 只调用[台阶势稿 §§8–11](rotation-stair.md)下列结果。它们应用于真实缺失时依赖约束最低质量的极限重建，尚未整体形式化。

- 除有限个例外，按标量起步方向分两列，反射负方向后用正距离。每一无穷列可写作 $m_i\downarrow w_*$，由单向 $h=0$ 轨道趋于 $0<e_i<e_{i+1}$ 给出。$\phi_T(e_i)=0$，$C_i=2\sqrt{\phi(e_i)}$ 严格递减。
- 轨道的 $2B'$ 在端点取极限 $C_i$，$BT'$ 在开段为正，在端点趋零。$C=2\sqrt{\phi(0)}$ 控制所有初质量。
- 对 $i<j$，在 $[e_i,e_j]$ 内有一点满足 $32\phi_{TT}\le-C_j^2$。这是后轨道穿过前临界点的必要弯曲条件，来自前稿 §9 的微分比较。

下面给出仅依赖这些数据的证明。§§6–12 的构造则直接核对射击与区间填充，无须上述一般重建。

## 3. 质量差除以质量和

比较同一射线上的两条轨道，较早结束于 $e_i$ 的记为 $(w,q)=(2B',BT')$，较晚的记为 $(u,p)$。本节不除以高度。以 $T$ 为自变量，有
$$
 w_T=-q/2,\qquad u_T=-p/2,\qquad w^2+q^2=u^2+p^2=4\phi .
$$
令 $D=w-u,\ S=w+u$。初始 $D>0$，而 $p^2-q^2=DS$，所以 $D$ 严格增加，$S>0$。两条方程合并为
$$
 \left(\log\frac{D}{S}\right)_T
 =\frac{S}{2(p+q)}+\frac{p+q}{2S}
 =1+\frac{(S-p-q)^2}{2S(p+q)}\ge1 .
$$
在 $[0,e_i]$ 上用中值定理，只需端点连续。由 $D(e_i)\le S(e_i)$ 和 $S(0)\le2C$，再用 $D(e_i)\le w(e_i)=C_i$，得到任意 $j>i$ 的联合界
$$
 0<m_i-m_j\le\min\{C_i,2C e^{-e_i}\}.
$$
让 $j\to\infty$ 得
$$
 \boxed{\quad t_i=m_i-w_*\le\min\{C_i,2C e^{-e_i}\}.\quad}       \tag{2}
$$

**两个尺度。** 离下端至少 $\epsilon$ 的点，只能来自 $e_i\le\log(2C/\epsilon)$ 且 $C_i\ge\epsilon$ 的位置。这个距离界也适用于任何符合上述条件的单向轨道列，取列自身的极限代替 $w_*$ 即可。它把[台阶势稿 §11](rotation-stair.md)用于定性有限性的 $2C/\epsilon$ 距离界降至对数尺度。对任意高密度端点列，仅有距离界仍不能控制编号增长。

## 4. 有限阶导数给出的求和定理

固定 $n\ge1$，记 $x=e_{i+n},\ y=e_i,\ L=x-y$。区间内有 $n+1$ 个 $\phi_T$ 的零点。反复用罗尔定理，$\phi^{(2)},\ldots,\phi^{(n+1)}$ 各至少有一个零点。每一级从本级的零点出发，用中值定理控制振幅，连续 $n$ 次得到
$$
 \sup_{[y,x]}|\phi_{TT}|\le L^n\sup_{[y,x]}|\phi^{(n+2)}|.
$$
合并 §2 的负曲率见证与 (2)，若 $|\phi^{(n+2)}|\le A e^{a|T|}$，则
$$
 t_{i+n}^2\le C_{i+n}^2\le 32 A e^{a x} L^n .
$$
设 $pn>2+a$，写 $s=pn-2,\ b=(s-a)/n>0$。将最后一式乘以 $t_{i+n}^s\le (2C)^s e^{-s x}$，再开 $n$ 次方，
$$
 t_{i+n}^p\le K L e^{-b x}
 \le\frac Kb(e^{-b y}-e^{-b x}),\qquad K=(32A(2C)^s)^{1/n}.
$$
最后一步用 $1+bL\le e^{bL}$。对所有 $i$ 相加，步长为 $n$ 的差分只留下开头至多 $n$ 项，故有显式尾界
$$
 \boxed{\quad\sum_{i\ge n}t_i^p\le (K/b)\sum_{i<n} e^{-b e_i}\le nK/b.\quad}
$$
合并两条射线及有限例外便是 (1)。实际只要求上述每块内的导数受右端点的指数控制。等号 $pn=2+a$ 处本证明不给结论。

**对编号的意义。** 排序后 $t_i$ 递减，故 $i t_i^p\to0$，只要考虑从 $\lfloor i/2\rfloor$ 到 $i$ 的尾和即可。若 (1) 对一切 $p>0$ 成立，则任意 $r>0$ 都有 $t_i=o(i^{-r})$。这种势无法缺失一整列 $w_*+c(i+1)^{-r}$，甚至无法包含它作为子列。

## 5. 对数势、增长边界与反向约束

如果有效势本身增长很快，可对 $V=\log\phi$ 做相同检验。设 $|V^{(n+2)}(T)|\le A e^{a|T|}$。当 §4 的 $L\le1$ 时，有
$$
 \sup_{[y,x]}|V_{TT}|\ge 1/16 .
$$
否则由 $V_T(x)=0$ 得 $|V(T)-V(x)|\le1/32$，从而 $\phi(T)<2\phi(x)$。在 §2 的见证点，
$$
 \phi_{TT}=\phi(V_{TT}+V_T^2)>-\phi(x)/8 ,
$$
与 $C_{i+n}^2=4\phi(x)$ 矛盾。反复用罗尔和中值定理，再把 $L>1$ 的情况并入，得
$$
 1\le \max(1,16A)\, e^{a x} L^n .
$$
结合 $t_{i+n}\le 2C e^{-x}$，同 §4 求和。这次只要 $pn>a$。特别地，**只要某一阶 $n+2\ge3$ 的对数势导数全局有界**，就有统一正数 $\ell=\min(1,(16A)^{-1/n})$ 使 $e_{i+n}-e_i\ge\ell$。于是每侧 $t_i\le2C e^{-\ell\lfloor i/n\rfloor}$，合并两列后仍为指数上界。常数导数为零时可任选正的 $A$。

**指数尺度可以达到。** 在 §9 中无限重复相同的 $r=7/25,\ L=1$，固定足够大的 $\beta$ 使 $\kappa_\beta\ge1-r^2$。因 $\cos1\ge1/2>r$，§10 的弦长上界给传递函数 $P(1)<1$。各段用 $K=1$，故 §12 的缺失证明照用。$\log\phi$ 的每阶正阶导数都有界。令 $v_i=P^i(1)$，则 $m_i=C_0v_i$。由严格递增、凹性与 $r$-Lipschitz 性，$i\ge1$ 时
$$
 0<\frac{v_1-v_2}{1-v_1}\le\frac{v_i-v_{i+1}}{v_{i-1}-v_i}\le r .
$$
左边用递减自变量上相邻割线斜率非降。因此 $m_i-w_*$ 同时有指数上、下界，不能一概改为超指数衰减。

**反向限制。** 若某个 $p>0$ 的距离和发散，则每个 $n$ 都不允许有增长率 $a<pn$ 的上述对数势导数界。若构造让 $t_i$ 趋零比 $1/\log(i+2)$ 还慢，所有 $p$ 的和都发散。此时对每个 $j\ge3$ 及每个 $a\ge0$，
$$
 \sup_T e^{-a|T|}|\phi^{(j)}(T)|=\sup_T e^{-a|T|}|(\log\phi)^{(j)}(T)|=\infty .
$$
对下文的单调构造，这一步直接对截断轨道用 §§2–4 的弯曲与距离界。无穷上确界允许高导数仅在稀疏位置很大。

## 6. 固定前段，考察非极端解如何穿过端点

现在允许设计势。沿用[无平台稿 §§7–10](rotation-trace.md)的严格递减势，$e_0=0$，每个接合点所有正阶导数为零，接合点之外 $\phi_T<0$。截断 $i$ 是到 $e_i$ 为止不变、之后保持常数的辅助势，最低作用量为 $m_i$。已造好的有限段使 $m_j$ 逐段严格下降，故其截断极小轨道单向趋于相应端点。

固定 $i>0$，记 $e=e_i,\ C_i=2\sqrt{\phi(e)}$，改用归一化变量
$$
 F=4\phi/C_i^2,\quad u=2B'/C_i,\quad p=BT'/C_i,\quad k=hB/C_i.
$$
同一 $T$ 处的截断 $i$ 零参数极小轨道记作 $(w,q)$。对 $0<T<e$，
$$
 w^2+q^2=F,\quad w_T=-q/2,\quad 2q q_T=wq+F_T,
 \quad w\ge1,\quad q>0,\quad (w,q)(e)=(1,0).
$$
任取 $h>0,\ M\ge m_i$ 且穿过 $e$ 的解。由单调性和视界条件 $T'>0$。能量壳给 $u^2+p^2=k^2+w^2+q^2$，且 $u\ge k$。由[台阶势稿 §5](rotation-stair.md)，到达 $e$ 前 $u\ge w$。具体地，起点按质量有序，在 $u=w$ 时 $p^2=q^2+k^2$，而 $2B(u-w)'/C_i=q(p-q)>0$，故不能向下穿越。

设 $s=\log k$，下标 $s$ 表示沿非极端轨道求导。直接代入得
$$
 k_s=k,\qquad T_s=2p/u,\qquad p_s=p+F_T/u .
$$

**目标。** 对每个给定的 $K\ge1$，仅用固定前段找出 $\sigma>0$，使到达 $e$ 时
$$
 0<p_e<\sigma\quad\Longrightarrow\quad k_e>K.              \tag{3}
$$
只需 $F_T(e)=F_{TT}(e)=0$。$\sigma$ 无须对所有前段统一。

## 7. 小参数区间的标量速度上界

令 $Z=e-T$。$q^2=F-w^2\le F-1=o(Z^2)$。先证在靠近 $e$ 的左邻域内 $q_T>-1/32$。微分给
$$
 2q q_{TT}=-q^2/2+F_{TT}+(w-2q_T)q_T .
$$
取 $F_{TT}\le1/64,\ q<Z/32$ 的左邻域。若某处 $q_T\le-1/32$，右侧严格负，故 $q_T$ 不能再向上穿过 $-1/32$。由 $q(e)=0$ 和中值定理得该处 $q\ge Z/32$，矛盾。

固定该邻域内 $T_0<e$，取 $a\ge6$ 使 $a q(T_0)^2\ge1$。置 $\kappa=1/\sqrt a$。在 $T_0\le T\le e$ 且 $k\le\kappa$ 的部分，有
$$
 p^2\le (1+a k^2)q^2 .                                     \tag{4}
$$
若此部分非空，因 $k$ 递增，起点就是 $T_0$，在该点由 $u\ge w$ 和能量壳得到 (4)。

**首次接触。** 令 $D=(1+a k^2)q^2-p^2$。在 $T<e$ 的零点，$b=p/q=\sqrt{1+a k^2}\le\sqrt2$，$b-1\ge a k^2/3$。由壳得 $u^2\le w^2+k^2$，故 $u\le w+k^2/2$，从而
$$
 wb-u\ge a k^2/4 .
$$
沿轨道微分，用 §6 的 $2q q_T$ 消掉势导数，得零点处
$$
 D_s=\frac{2q^2}{u}\big(wb-u+2a k^2 b q_T\big)>0 .
$$
因此 $D$ 始终非负，末端用连续性。特别是正速度穿过 $e$ 必须有 $k_e>\kappa$。以下把这个固定下界增大到预设的 $K$。

## 8. 到达时的阈值

给定 $K\ge1$，在 $0<R\le e-T_0$ 中取足够小的一个，使最后 $R$ 长的区间上
$$
 8K q\le\kappa Z,\qquad -Z\le F_T\le0 .
$$
这是 $q=o(Z)$ 和 $F_{TT}(e)=0$ 的直接结果。只要 $k\le\kappa$，由 (4) 得 $4K p\le\kappa Z$。另有两个不等式贯穿最后的区间，
$$
 [k(Z+p)]_s=k\big[ Z+2p+(F_T-2p)/u\big]\ge0,\qquad
 (p/k)_s=F_T/(uk)\le0 .
$$
用到了 $u\ge w\ge1$。由 $-Z_s=2p/u\le2p$ 和 $k_s=k$，第二式给出任意剩余距离的上界
$$
 Z(s)k(s)\le 2p(s)(k_e-k(s)).
$$

若 $k_e\le K$，入口 $T=e-R$ 处必有 $k\ge\kappa$。否则由 $k_e>\kappa$，区间内某处 $k=\kappa$，此时
$$
 0<Z\kappa\le 2p(K-\kappa)\le\kappa Z/2 ,
$$
矛盾。于是第一式给 $K p_e\ge k_e p_e\ge\kappa R$，即证
$$
 \boxed{\quad\sigma=\kappa R/K\quad\text{满足 (3)}.\quad}
$$

**定量版本。** 若前段在端点无限阶平坦，则每个整数 $N>1$ 都有 $q\le c_N Z^N$。故 $R$ 可取为 $c'_N K^{-1/(N-1)}$，这里 $c'_N>0$ 只依赖前段和阶数。对充分小的 $p_e$ 取 $K=(\kappa c'_N/(2p_e))^{(N-1)/N}$，得到 $k_e$ 至少按 $p_e^{-1+1/N}$ 增长。此估计只用于穿越该固定端点且 $M\ge m_i$ 的解。

## 9. 任意薄的新增段如何排除视界

以 $x=(T-e_i)/2\in[0,L]$ 为新增段坐标。给定 $r=C_{i+1}/C_i=1-d$，$0<d<1$，置 $\delta=1-r^2,\ f=1-F$，故 $0\le f\le\delta$。对非极端轨道令
$$
 J=p^2+f=1-u^2+k^2,\qquad J_x=2up .
$$
设视界标量值在本段内部，仍假设 $M\ge m_i$。因到视界 $p\to0$，有 $p_e^2=J(0)<\delta$。先固定 $K$，再取 $\sqrt\delta<\sigma$。由 (3)，全段 $u\ge k\ge k_e>K$。

**充分检验。** 只要有 $C^1$ 函数满足
$$
 A(0)=0,\qquad A\ge f,\qquad A_x^2\le4K^2(A-f),             \tag{5}
$$
就有矛盾。确实，$J-A$ 起初为正，在正值处 $J_x=2up>A_x$，因此不可能在视界趋于非正值。故视界在本段时 $M<m_i$。首段和后文的大段沿用[无平台稿 §6](rotation-trace.md)的 $K=1$ 检验，直接由 $u\ge1$ 保持性得到，无须左邻域。

**光滑实现。** 取 $\psi(v)=e^{-1/v}$ 当 $v>0$，否则取零。以 $v=x/L$ 和 $\beta>0$ 定义
$$
 a_\beta(v)=v\,\frac{\beta\psi(1-v)}{\psi(v)+\beta\psi(1-v)},\qquad
 K_\beta(v)=2\int_0^v a_\beta(t)\,dt,\quad \kappa_\beta=K_\beta(1),
$$
$$
 A=\delta K_\beta(v)/\kappa_\beta,\qquad
 f=\delta(K_\beta(v)-a_\beta(v)^2)/\kappa_\beta .
$$
由[无平台稿 §7](rotation-trace.md)，$f$ 内部导数严格正，两端无限阶平坦，$\kappa_\beta\uparrow1$，且 (5) 只需 $\delta\le\kappa_\beta K^2 L^2$。允许 $L/\sqrt\delta$ 任意小，只要先增大 $K$ 再按前段选小 $\delta$。

## 10. 逐段精确指定局部损失比

$P_L(v)$ 是右端归一化代价为 $v$ 时传到左端的归一化最低代价。$G_i(v)$ 是在 $e_i$ 取代价 $C_i v$ 时，从标量原点读出的代价。由[无平台稿 §§8–9](rotation-trace.md)，$G_0(v)=C_0v,\ G_{i+1}=G_i\circ P_L,\ m_i=G_i(1)$。已选各段均有 $P_L(1)<1$，故 $G_i$ 严格递增、凹且 $C_i$-Lipschitz。目标是
$$
 \rho_i=\frac{1-P_L(1)}d=\rho,\qquad 0<\rho<1 .
$$
正长度、严格下降且确实降低截断值的段必有 $r<P_L(1)<1$。严格下界由局部极小轨道上 $u_x=-p<0,\ u(L)=r$ 得到。

**先定比例。** 固定前段和 $\rho$，取 $\lambda=(1-\rho)/4,\ K=2/\lambda$。对每个充分小的 $d>0$，§9 的阈值都成立。令 $\theta=\arccos r$，在
$$
 \lambda\sqrt\delta\le L\le\theta
$$
调长度。因 $\sin\theta=\sqrt\delta\le\theta$，区间非空。只要 $\kappa_\beta\ge1/2$，所有长度均满足 (5)。

**两端夹住目标。** 光学弦长给 $P_L(1)\le\sin(L+\arcsin r)$，在左端
$$
 P_L(1)\le r+\lambda\delta\le1-d+2\lambda d<1-\rho d .
$$
右端理想弦值为一。由[无平台稿 §9](rotation-trace.md)的逼近，取有限的 $\beta$ 充分大，使 $P_\theta(1)>1-\rho d$。固定该 $\beta$，连续调 $L$ 即得到精确目标。所得 $P_L(1)<1$，保留下一步的严格递增性。

**可改为指定真实间距。** 在已定前段和比例下，$\Delta_i=G_i(1)-G_i(1-\rho d)$ 对 $d$ 连续严格递增且从零开始。因此可以改为指定任意充分小的正间距，$d$ 唯一确定。三者不能相互独立指定。

## 11. 同一势上实现无穷多个比例

给定正数 $b_k$，$D_k=b_k-b_{k+1}>0$，满足
$$
 20D_0\le b_0,\qquad 12D_{k+1}\le D_k .
$$
给定严格递增的编号 $0=N_0<N_1=1<N_2<\cdots$。第 $k$ 组的插入段是 $N_k\le i<N_{k+1}-1$，最后一段为大段。**在所有插入段上，任给 $\rho_i\in(0,1)$ 和上限 $\eta_i>0$，同一个光滑严格递减势可同时实现**
$$
 m_{N_k}=b_k,\qquad 0<d_i<\eta_i,\qquad (1-P_{L_i}(1))/d_i=\rho_i
$$
其中后两项只针对插入段。$N_1=1$ 保证第一次用 §8 时已有正长度前段。若只指定比例序列，可取每个后续组至少一个插入段。

**归纳。** $C_0=b_0$。在组首 $G(1)=b_k,\ G(19/20)\le b_{k+1}$。初始由第一项限制成立。每组只有有限个插入段，用 §10 依次选取，令 $d_i<\min(\eta_i,2^{-i})$ 并使
$$
 \sum L_i\le1/1000,\qquad C_0\sum d_i\le D_k/1200 .
$$
这可逐项平分预算，因为 $L_i\le\arccos(1-d_i)\to0$。由 $P_L(v)\le v+L$，插入后 $\widetilde G(949/1000)\le G(19/20)$，质量消耗不超过 $D_k/1200$。故可直接用[无平台稿 §§9–10](rotation-trace.md)的大段，取 $r=7/25$，调长度精确命中 $b_{k+1}$，并恢复下一组所需余量 $D_k/12$。

每组大段长度有统一正下界，故拼接局部有限。取 $\phi=C_i^2(1-f)/4$，负半轴取 $\phi(0)+\psi(-T)$。所有有限位置光滑且势正，临界点恰为各 $e_i$。新增段不改动前段截断问题。

## 12. 为什么这些数确实缺失

对每个截断及无限拼接的势，非常数非极端解只能把视界落在某个开段 $(e_i,e_{i+1})$。临界点处的视界圆盘数据由局部唯一性只给常标量。由 §9 和大段的同类比较，上侧 $M<m_i$。下侧用截断 $i+1$ 的光学下界，因该解只访问此前各段，$M^2\ge m_{i+1}^2+h^2$。

**开区间填满。** 先截断在 $e_{i+1}$。由[台阶势稿 §§2、6–7](rotation-stair.md)，非极端极小解有质量趋于 $m_{i+1}$，故最终视界只能在该开段。沿每条相应射击分量向左走，视界处光滑，向标量原点的过零横截。若左端 $h$ 不趋零，紧性与连续依赖使左端仍可横截或给出不可能过零的常标量。于是 $h\to0$，零参数极限只能趋于 $e_i$ 或更早临界点，作用量至少 $m_i$。上界迫使质量趋于 $m_i$，介值即填满。后续拼接不改变这些解。

截断下端经有限尾替换趋于 $w_*=\lim b_k$。各临界点的二阶导数为零，由[台阶势稿 §7](rotation-stair.md)的极端正则性检验，只能有常标量光滑极端解。于是
$$
 B_+=\{m_i:i\ge0\},\qquad B_{\rm reg}=\{m_i:i\ge1\}.
$$

**反例。** 在无穷多个插入段取 $\rho_i=1/2$，或取趋于一的任意序列，$d_i\to0$ 沿这些段成立。上轮的一致趋零条件失效。大段的 $d_i=18/25$，未要求整列 $d_i$ 趋零。大段间距至多 $D_k$，插入间距至多 $C_0 2^{-i}$，故间距仍有全部正次幂可和性。

给定 $a_i>0$ 趋零，可从 $k=2$ 起选 $N_k$ 足够大，使 $i\ge N_k$ 时 $k\max(a_i,a_{i-1})\le b_{k+1}-w_*$。则 $(m_i-w_*)/a_i$ 和 $(m_{i+1}-w_*)/a_i$ 同时趋于无穷。

## 13. 局部损失怎样传回无穷远

§3 的轨道改除以 $C_i$，在 $e=e_i>0$ 处 $w(e)=1$。记 $D=w-u$，$\epsilon=D(e)$。比较相邻轨道时 $\epsilon=\rho_i d_i$，而 $\Delta_i=m_i-m_{i+1}=C_iD(0)$。在共同区间上 $0<D\le\epsilon$，$w+u\ge1$。由 $p^2=q^2+(w+u)D$，
$$
 p+q\le(w+u)(2q+\sqrt D),\qquad
 D_T=\frac{(w+u)D}{2(p+q)}\ge\frac{D}{4q+2\sqrt D}.
$$
若最后 $R$ 的区间有 $q\le Q$，$Q>0$，则 $4Q\log D+4\sqrt D$ 的导数至少为一。积分得
$$
 R\le4Q\log\frac{\epsilon}{D(e-R)}
       +4(\sqrt\epsilon-\sqrt{D(e-R)}).
$$
只要 $8\sqrt\epsilon\le R\le e$，
$$
 \boxed{\quad\Delta_i\le C_i\epsilon\exp(-R/(8Q)).\quad}      \tag{6}
$$
固定无限阶平坦的前段，取 $R=8\sqrt\epsilon$ 及 $Q=c_N R^N$。任给整数 $N>1$，都存在依赖该前段的 $c'_N>0$，对充分小的 $\epsilon$ 有
$$
 \Delta_i\le C_i\epsilon\exp(-c'_N\epsilon^{-(N-1)/2}) .
$$
这说明即使固定 $\rho_i$ 很接近一，缩小 $d_i$ 后真实质量差仍能远小于本地读数。不同前段的常数可能相差很大，故不能把这一式直接对 $i$ 求和。

## 14. 只控制前段的另一种全指数判据

若只求间距幂和，可放弃全局高阶导数界。仍按 §13 比较相邻轨道。对每个正整数 $m$，假设存在常数 $A_m>0$，每项有 $0<R_i\le e_i$，满足
$$
 \sqrt{C_i}\le A_m R_i^{2m},\qquad
 16m q_i(T)\le e_i-T\quad(e_i-R_i<T<e_i).
$$
这些半径和启用条件的起始编号都可随 $m$ 改变。允许 $\rho_i$ 任意。由 §13，在 $Z=e_i-T\ge8m\sqrt{d_i}$ 时
$$
 2m D\le ZD_T ,
$$
所以 $Z^{2m}D$ 对 $T$ 非降。在 $Z=8m\sqrt{d_i}$ 时用 $D\le d_i$。若 $R_i$ 本身更小，直接用相同的平凡上界。得到
$$
 R_i^{2m}D(e_i-R_i)\le (8m)^{2m}d_i^{m+1},\qquad
 \Delta_i\le A_m(8m)^{2m}\sqrt{C_i}\,d_i^m .
$$
任给 $p>0$，选 $mp\ge1$，则 $\Delta_i^p$ 至多为常数乘 $C_i^{p/2} d_i$。用 $C_{i+1}=C_i(1-d_i)$ 及
$$
 \min(p/2,1)\,C_i^{p/2}d_i\le C_i^{p/2}-C_{i+1}^{p/2}
$$
即可求和。尤其，若对所有 $i$，$q_i(e_i-Z)/Z$ 在 $Z\downarrow0$ 一致趋零，因 $C_i\le C$，可取固定半径。这个条件控制的是前轨道最后一段的速度。上轮条件控制的是下一次下降的局部损失。两种证明均不要求给定真实解的分支唯一。

## 15. 证明范围与待解问题

**后续进展。** [整组压缩稿](rotation-packing.md) 将相对质量差与面积重置结合，证明不需高阶导数增长界的加权平方根和，另给长指数下降段的真实失解例和非球对称约束比较。

**Lean 4。** 本稿新增十个模块共 42 条定理，入口为 [BlackHoles](../LeanSmallProblems/BlackHoles.lean)。

- [Separation](../LeanSmallProblems/BlackHoles/RotationFloorSeparation.lean) 证明两轨道相对差的指数比较与高度界。[Rolle](../LeanSmallProblems/BlackHoles/RotationFloorRolle.lean) 证明任意阶零点递推和整块宽度估计。[Tail](../LeanSmallProblems/BlackHoles/RotationFloorTail.lean) 的 `fromEndpoints` 从端点数据、曲率见证、双重尾界和导数界证明 §4 的无穷求和。
- [Tangent](../LeanSmallProblems/BlackHoles/RotationFloorTangent.lean) 证明终端斜率比较。[Passage](../LeanSmallProblems/BlackHoles/RotationFloorPassage.lean) 证明小 $k$ 不等式。[Gate](../LeanSmallProblems/BlackHoles/RotationFloorGate.lean) 证明剩余距离与到达阈值。[Landing](../LeanSmallProblems/BlackHoles/RotationFloorLanding.lean) 证明缩放及给定阈值下的停步排除。
- [Ratio](../LeanSmallProblems/BlackHoles/RotationFloorRatio.lean) 证明弦长估计、长度适配、比例介值和以真实间距反解高度。[Screen](../LeanSmallProblems/BlackHoles/RotationFloorScreen.lean) 证明 §13 的微分与积分压缩及幂次估计。[Regular](../LeanSmallProblems/BlackHoles/RotationFloorRegular.lean) 由 §14 的窗口数据证明全指数可和。

每项通过 Lean MCP 的 `lean_verify`，各文件诊断为空，专题入口构建与独立公理检查通过。MCP 进程退出时有异步清理警告。未做数值枚举。

**分析输入。** 场方程及约束重建、端点数据的几何来源、取无穷列极限、§5 的对数势版本、平滑逼近、拼接和非极端射击续接仍为分析证明。未作独立人工核对或首创性认定。任意光滑正势的间距全指数命题仍待证。§12 排除了仅靠局部损失比趋零来解决它的路线。后续可检查无统一半径的密集端点块是否仍有整体的传回估计。这里未处理旋转或一般动力学稳定性。
