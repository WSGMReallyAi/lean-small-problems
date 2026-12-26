# 量子表与无信号表的绝对距离差

[前稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/12febdf3a2ffcbcbdab52a982875498937ac8fc0/notes/chsh-sign-size.md)固定了删行保留比例的最小值。本篇比较在这一条件下原始最优 TV 能取多大。即使两类表的最差保留比例完全相同，它们可同时达到的绝对距离也不同。

## 01　结论

伙伴有两个输入，分别有 $2,m$ 个答案，$m\ge4$。旁观者允许任意有限多个输入及答案，Alice 固定，无附加测试，允许共享随机性。用前稿记号，限定 $D_m(\tau)/D(\tau)=R$ 为最差比例。记在这一条件下 $D(\tau)$ 的无信号最大值为 $D_{\mathrm{NS}}$，相应的量子上确界为 $D_{\mathrm Q}$。

**定理。** 以下结论对有限维张量积、空间张量积和交换算子模型分别成立。下界均只需有限维和 $m+1$ 个二元行。

- 任意 $m\ge4,\ 0<\tau\le1$，都有 $D_{\mathrm Q}<D_{\mathrm{NS}}$。第 5 页给显式界。
- $m=4$ 时，$D_{\mathrm Q}/D_{\mathrm{NS}}=\sqrt2-1$，且取到。普通 TV 下 $D_{\mathrm{NS}}=1/6$，量子最大值为 $(\sqrt2-1)/6$。
- 对每个固定 $0<\tau\le1$，令 $p=\lceil m/2\rceil$，则
$$\boxed{\displaystyle\lim_{m\to\infty}p^{3/2}
 \left(1-\frac{D_{\mathrm Q}}{D_{\mathrm{NS}}}\right)
 =\frac{1+\tau}{\tau}.}$$

普通 TV 对应 $\tau=1/2$，极限常数是 3。证明分别给出任意量子表的必要损失，以及一族达到同一首项的量子表。有限 $m$ 的全体精确值还需进一步研究。

## 02　参数与已有 Bell 界的关系

置 $q=\lfloor m/2\rfloor$，两组字母 $P,Q$ 的大小分别为 $p,q$。令
$$a=2(1+\tau),\quad b=2(1-\tau),\quad h_r=ra+b,\quad
 l_r=a+(r-2)(a-b),$$
$$H=h_p+h_q,\quad N=\sum_{G=P,Q}\max\{h_{|G|},|G| l_{|G|}\}.$$
由前稿 $s=D_m(\tau)/2$，$D(\tau)=2s/R$，$D_{\mathrm{NS}}=2/(RN)$。故要控制的是 $Ns$。按前稿合并到字母行 $M_i$ 及回答组别的中心行 $C$。沿用其第 9 页的 $E,U,L,V,J$，未标组时两组相加。特别地
$$U=\sum_{G,i\in G}\Pr(s_G,M_i),\quad
 L=\sum_i\Pr(i,\neg M_i),\quad E=U+L\le 1-Ns.$$

**与 Pironio 面的对照。** 对 $P$ 组，合并 $Q$ 为一个字母，取 $T$ 为伙伴负号事件。字母对应的旁观事件取 $M_i$，合并字母对应 $C=Q$。则
$$h_p s=\sum_k\langle(T+P_k-I)B_k\rangle-\langle T\rangle.$$
这里 $P_k$ 是合并后的字母投影，$B_k$ 为相应旁观事件。直接展开即前稿 (2)。$Q$ 组另有对称一式。

这正是 [Yang–Qian，式 (9.1) 与定理 9.1](https://arxiv.org/abs/2612.25647v1) 研究的面。其固定边缘最优值分别给出两条上界。本篇要同时控制两组、同一中心的互补回答，以及同组不同字母的交叉概率。下一页起独立证明。

## 03　把中心答案移到伙伴算子上

可用向量态 $\psi$ 与投影测量。对一般交换模型，先作 GNS。对一个有限 POVM，用列等距 $v\mapsto(\sqrt{E_i}v)_i$ 作投影扩张。可把该等距扩充为原空间与目标空间直和上的酉，分块取 $0,V^*,V,I-VV^*$。目标空间的坐标投影在原空间部分补任一固定答案。所有块仍与对方代数交换。每个输入用独立辅助空间，先扩一方再扩另一方，原有两方概率保持。空间模型可在各方分别操作。

记伙伴正号投影为 $Y$，负号为 $I-Y$。伙伴字母投影为 $P_i$，字母组投影为 $P_G$。简写 $P_0=P_P$，并令 $Y_P=Y,\ Y_Q=I-Y$。旁观者点击投影仍写 $M_i$，中心答 $P$ 的投影为 $C_0$，令
$$S=2C_0-I,\qquad F=Y+P_0-I.$$
由前稿 (2) 及总量等式有
$$T=\langle S\psi,F\psi\rangle=E+Hs.$$

**转移引理。** 存在伙伴代数中自伴收缩 $K_n$，使伙伴生成的含幺 C* 代数中任一自伴元 $B$ 满足
$$\langle S\psi,B\psi\rangle
 =\lim_n\operatorname{Re}\langle K_n\psi,B\psi\rangle.$$
把 $S\psi$ 在实 Hilbert 空间中投影到所有 $K\psi$ 的闭包，其中 $K$ 取伙伴生成的含幺 C* 代数的自伴元。取逼近最小距离的序列。因 $S$ 与 $K$ 交换，将 $K$ 的谱截到 $[-1,1]$ 只会减小到 $S\psi$ 的距离。投影的勾股恒等式保证截断后仍趋向同一投影，得到结论。

## 04　一个同时约束两组的圆盘

取上页的收缩 $K=K_n$。在每字母一个分量的直和空间令
$$x_i=P_i\psi,\qquad
 y_i=\sigma_G P_i K Y_G\psi\quad (i\in G),\qquad
 \sigma_P=1,\ \sigma_Q=-1.$$
则 $\|x\|=1,\ \|y\|\le1$。关键是
$$P_0KY-(I-P_0)K(I-Y)=P_0K+KY-K.$$
取期望实部，得到 $\operatorname{Re}\langle x,y\rangle\to T$。此处无需 $K$ 与伙伴投影交换。

在这个直和上令 $M=\bigoplus_i M_i$。记
$$\|(I-M)x\|^2=L,\qquad k=\|My\|^2\le U.$$
后一个界是因为 $M_i$ 与所有伙伴算子交换，逐项有 $\|M_iP_i K Y_G\psi\|\le\|M_iY_G\psi\|$。分成点击和未点击两部分，
$$\operatorname{Re}\langle x,y\rangle
 \le\sqrt{(1-L)k}+\sqrt{L(1-k)}.$$
右端的平方加上
$$(\sqrt{(1-L)(1-k)}-\sqrt{Lk})^2$$
等于一。后一项括号内乘以根号之和等于 $1-L-k$。根号之和至多一，故括号至少是 $1-L-k\ge1-E\ge0$。取极限得
$$\boxed{(E+Hs)^2+(1-E)^2\le1.}\qquad (4)$$
这个界与维数无关。它直接排除了 $s=1/N$，因为那会迫使 $E=0$。

## 05　有限菜单的显式上界

令 $x=Hs$，$\beta=N/H\ge1$。由 (4) 和前稿的概率预算
$$x\le\sqrt{2E-E^2}-E,\qquad \beta x\le1-E.$$
第一条曲线在 $E=1-1/\sqrt2$ 达到最大 $\sqrt2-1$。若 $\beta\le1+1/\sqrt2$，第二条在此处与第一条相容。否则上界由上升段与第二条的交点给出。合并为
$$\boxed{x\le
 \begin{cases}
 \sqrt2-1,&1\le\beta\le1+1/\sqrt2,\\
 2(\beta-1)/(\beta^2+(\beta-1)^2),&\beta>1+1/\sqrt2 .
 \end{cases}}$$
求交时用 $1-E=\beta x$ 代入 (4)。两种情况下 $\beta x$ 的上界均严格小于一，给出对量子上确界的严格分离。

**边缘界可叠加。** 若 $\alpha=\Pr(+)$，记 $d=(1-t)/(n-1)$，则上引定理 9.1 给出
$$f_n(t)=\frac{t-d+\sqrt{(t-d)^2+4ntd}}2,$$
$$h_ps\le f_{p+1}(1-\alpha)-(1-\alpha),\qquad
 h_qs\le f_{q+1}(\alpha)-\alpha.$$
它们是使用每一个面分别最优化的必要条件。即使不引用该文，前四页也已独立给出本页方框里的联合上界。

**大菜单。** 当 $\tau$ 固定时 $\beta$ 与 $p$ 同阶。方框只能保证相对缺口至少为 $p^{-2}$ 阶。第 7–10 页通过不同字母之间的交叉概率改进阶数并确定首项。

## 06　何时能以一个 CHSH 策略达到圆盘最高点

先设 $m=2r$，$r\ge2$。在 $P,Q$ 各均匀选一字母 $i,j$ 作共享标志。双方共享实 Bell 对。伙伴第一测量为 $(X+Z)/\sqrt2$，第二测量为 $(X-Z)/\sqrt2$，正负结果分别报 $i,j$。此页 $X,Z$ 为实 Pauli 矩阵。中心测 $X$，正号答 $P$。选中的 $i$ 行测 $Z$，负号点击，$j$ 行正号点击，其余行不点击。

记 $\lambda=1/\sqrt2$。由 Bell 对上的 Pauli 相关性，组内均匀，且
$$\pi_G=\tfrac12,\qquad E_G=\tfrac{1-\lambda}{2},\qquad
 J_G=\tfrac{1-\lambda}4,\qquad A_G=\tfrac{1+\lambda}4,$$
$$ V_G=0,\qquad W_G=\tfrac{1-\lambda}4.$$
其中 $A_G=\Pr(s_G,C=G)$。特别地 $A_G-J_{\bar G}-E_G=(\sqrt2-1)/2$。取 $s=(\sqrt2-1)/H$。前稿第 9 页的跨组界自动满足，同组界化为
$$\frac{r l_r}{h_r}\le
 \frac{3\lambda-1}{2(\sqrt2-1)}=1+\frac1{2\sqrt2}.$$
因此在这个范围内，量子最大值就是 $2(\sqrt2-1)/(RH)$。$m=4$ 时 $l_2=a,\ h_2=2a+b$，故对全部 $0<\tau\le1$ 覆盖，并且 $N=H$。

同一张表中的第一和第二测量始终只需一对量子比特，加上区别共享标志所需的经典信息。前稿的局域混合给出全部较小的正距离。

## 07　把同组误点击变成一个范数界

写 $V=V_P+V_Q$ 为同组错误字母的点击概率之和。以下引理不涉及中心，也不需要不同 $M_i$ 之间交换。记
$$D_G=\sum_{i\in G}M_i,\qquad f_G=2(I+D_G)^{-1},
 \qquad B_i=M_i f_G\quad(i\in G).$$
由 $4t\le(1+t)^2$ 有 $\sum_{i\in G} B_i^*B_i\le I$。另有
$$\boxed{\sum_{G,i\in G}
 \|P_i\psi-B_i P_G\psi\|^2\le V+2L.}\qquad (5)$$

**证明。** 令 $x_i=P_i\psi$。先用 $M_i$ 代替 $B_i$，左边为 $V+L$。事实上每行在本字母的分量贡献未点击，在同组其余字母的分量贡献误点击，各分量正交。

固定一组，简写 $D,f$。因 $P_i$ 与全部旁观算子交换，换用 $B_i$ 后平方和的改变量为
$$\sum_{i\in G}\left(
 \langle x_i,D(f^2-I)x_i\rangle
 +2\operatorname{Re}\langle M_i x_i,(I-f)x_i\rangle\right).$$
令 $z_i=(I-f)x_i$。用恒等式
$$D(I-f^2)-2(I-f)=(D+2I)(I-f)^2,$$
将每项写成
$$-\langle z_i,(D+2I)z_i\rangle
 -2\operatorname{Re}\langle (I-M_i)x_i,z_i\rangle
 \le \|(I-M_i)x_i\|^2.$$
逐项相加即得 (5)。这里先归一化 $M_i$ 的总和，再用本字母上的误差控制归一化造成的变化，保留了 $V$ 前的系数一。

## 08　任意量子表的必要损失

令 $u=1-Ns$。本页假定 $q\ge3$ 且两组都有 $r l_r\ge h_r$，固定正 $\tau$ 时对充分大的 $m$ 成立。前稿的同组界给出
$$J\le u-E,\qquad V\le(p-1)(u-E).$$
写 $c=\|F\psi\|^2$。正交投影恒等式给出
$$F^2=\sum_G P_G Y_G P_G=\sum_G Y_G P_G Y_G.$$
令 $Z=\sum_{G,i\in G}\|Y_G P_i\psi\|^2$。用 (5) 和组内列收缩性，
$$\sqrt Z\le\sqrt{V+2L}
 +\left(\sum_{G,i\in G}\|B_i Y_G P_G\psi\|^2\right)^{1/2}
 \le\sqrt{V+2L}+\sqrt c.$$

另一方向，将 $c=\sum_{G,i\in G}\operatorname{Re}\langle P_i\psi,Y_G\psi\rangle$ 按 $M_i$ 与 $I-M_i$ 分开。点击项可在左向量插入 $Y_G$，未点击项可在右向量插入 $P_i$。分别用柯西不等式，
$$c\le\sqrt{UZ}+\sqrt{Lc}\le
 \sqrt{2u c}+\tfrac12\sqrt{p-1}\,u.$$
最后用 $V+2L\le(p-1)(u-U)$。定义
$$\kappa=\frac{\sqrt2+\sqrt{2+2\sqrt{p-1}}}{2}.$$
故 $\sqrt c\le\kappa\sqrt u$。另一方面
$$\sqrt{E+Hs+J}=\|(Y+C_0-I)\psi\|
 \le\sqrt c+\sqrt J,$$
因为中心与伙伴组投影的差作用于态的平方范数为 $J$。于是
$$\boxed{u\ge\frac{H/N}{H/N+\kappa^2+2\kappa}.}\qquad (6)$$

## 09　用一个秩参数同时控制两类误差

对大小为 $r$ 的组，先在此组内构造归一化策略。取 $1\le k<r$，$g=k/r$。在 $\mathbb C^r$ 上选对角线恒为 $g$ 的秩 $k$ 正交投影 $A$，例如离散傅里叶基前 $k$ 列的投影。取 $0<t<1$，定义
$$T_r=\frac tk A+\frac{1-t}{r-k}(I-A),\quad
 v_i=\sqrt r\,T_r^{1/2}e_i,\quad
 \psi_r=r^{-1/2}\sum_{i\in G}e_i\otimes v_i.$$
每个 $v_i$ 单位，故态已归一化。伙伴第一输入以 $A^{\mathsf T}$ 报本组符号 $s_G$，第二输入测标准基。中心总答 $G$。组内行 $i$ 的点击投影为 $v_iv_i^*$，异组行从不点击。

本组字母均匀，$L=J=W=0$，第一输入报本组的概率为 $t$。对应的旁观侧未归一化条件态为 $t A/k$。由 $\langle v_i,A v_i\rangle=t$ 得
$$U=\frac{t^2}{g}.$$
同组所有字母对的点击总和为 $r\operatorname{Tr}(T_r^2)$，减去对角贡献一，得到
$$V=\frac{(t-g)^2}{g(1-g)}.$$

写 $d_r=h_r/(r l_r)$。为使第 2 页和前稿的同组约束同时饱和，选择 $t$ 使
$$t-\frac{t^2}{g}=d_r(1-\omega_r),\qquad
 \omega_r=\frac{t^2}{g}+\frac{(t-g)^2}{(r-1)g(1-g)}.\qquad (7)$$
这样在一组内，第一项损失随秩上升而减小，另一项在所需参数区间随秩上升而增大。

## 10　选择整数秩，拼成同一张表

以下证明允许 $\tau$ 随 $m$ 变化，只要求 $\tau\sqrt p\to\infty$。此时 $d_r\sqrt r\to0$ 且 $d_r r^{3/2}\to\infty$。取最近整数
$$k=\left\lfloor d_r r^{3/2}+\tfrac12\right\rfloor.$$
于是 $g\sim d_r\sqrt r$。充分大时 $k<r-1$，$4d_r<g$。(7) 左减右在零处为负，在 $t-t^2/g=d_r$ 的较小根处为正。取中间的根，故 $t=O(d_r)$，从而 $\omega_r=o(1)$、$t\sim d_r$。代回两项分别得到
$$\omega_r\sim\frac{2d_r}{\sqrt r}.$$

选择组别的概率为 $f_G$，用共享标志运行相应策略，组内再作均匀随机重标号。具体取
$$s=\left(\sum_G\frac{r l_r}{1-\omega_r}\right)^{-1},
 \qquad f_G=\frac{s r l_r}{1-\omega_r},\quad r=|G|.$$
(7) 使 $A_G-J_{\bar G}-E_G=f_G(t-t^2/g)=h_r s$。同组界由 $\pi_G-E_G-r l_r s=f_G V/(r-1)$ 达到，右侧 $V$ 指该组归一化策略。跨组点击为零。故前稿第 9 页判据全部通过。

由 $q/p\to1$，两组的 $d_r$ 都与 $H/N$ 等价。因此构造实现
$$1-Ns=\sum_G f_G\omega_r\sim\frac{2H}{N\sqrt p}.$$
因 $\kappa^2\sim\sqrt p/2$，(6) 给出相同首项。又 $H/N\sim(1+\tau)/(2\tau p)$，故第 1 页极限成立。允许变化的 $\tau$ 时，精确表述为相对损失与 $(1+\tau)/(\tau p^{3/2})$ 之比趋于一。

## 11　结果的量词与可复核边界

**取等和取极限。** 第 9–10 页的每一张表都在它自己的菜单上严格达到最小保留比例。仅有最大绝对尺度的首项使用了极限。第 8 页的界对任意维、两组不等分、中心有错误和点击有遗漏的情形均成立。因而没有把构造中的完美识别假设带入上界。

**实模型。** 复张量积构造也能用有限维实张量积实现。将各方复矩阵按 $A=A_0+iA_1$ 写成 $A_0\otimes I+A_1\otimes J_0$，其中 $J_0$ 是二维实空间的九十度旋转。在两个辅助实平面上取 $J_0\otimes I=I\otimes J_0$ 的二维子空间，例如用 $(|00\rangle-|11\rangle)/\sqrt2$ 及其第一侧旋转像作基。将原态的实部和虚部分别附到这两个基向量上。两方算子保持这一子空间，作用就是复算子的实化，从而保留全部所用概率。

**与既有结果的区别。** 第 2 页明确使用了 [Yang–Qian 的公开预印本](https://arxiv.org/abs/2612.25647v1) 作单面比较。其式 (9.6) 也从对称向量系构造量子态。本文第 9 页改变谱的重数，并把同组误点击率纳入选秩条件。一般投影扩张、CHSH 取等、均匀重标号和傅里叶投影均是标准工具。没有把文献检索当作优先权认证。

**证明状态。** 本文数学论证依赖前稿的逐字母条件和逆向实现。量子上界的转移与列收缩、下界的态与测量及两侧匹配尚无完整 Lean 形式化，亦未获独立复核。
