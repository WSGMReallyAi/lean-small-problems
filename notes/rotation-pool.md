# 有限旋转下多场普通轴正则性与电势权重的联合误差

## 1. 哪一部分原问题有了新答案

沿用[原题](rotation-coupling.md)的四维定常轴对称理论，场继承对称性，渐近平坦，远端标量为零，保留感应磁势，无磁单极、轴子或标量势。指定有限个场、有限个标量及实矩阵 $A$，行向量为 $\alpha_i$，
$$
16\pi\mathcal L=\mathcal R-\tfrac12|d\sigma|^2-\sum_i e^{-\alpha_i\cdot\sigma} F_i^2,
\qquad G^0=AA^{\mathsf T},\qquad D_i=G^0_{ii}.
$$
指定单个非极端视界轴段长 $h>0$、独立实电荷 $Q_i$ 和有限实角动量 $J$。考察[直接法](rotation-direct.md)的所有全局极小映射。质量由解给出。

**普通轴定理。** 任选取向 $\epsilon_i=\pm1$，记 $G_{ij}=\epsilon_i\epsilon_j G^0_{ij}$。若某个取向通过 §2 的检验，则每个极小映射在两条普通外轴上处处满足源积分判据。一个方便的充分条件为
$$
\boxed{\quad 0<b\le 2,\qquad D_i\le3+b,\qquad
 b-1\le G_{ij}\le 1-b/2\quad(i\ne j).\quad}                   \tag{1}
$$
这里没有对 $J,Q_i$ 的小量限制。行数不进入 (1)。例如任意多条相互正交的行可各自取 $0\le D_i\le4$。若全部非对角元为 $1/3$，则可取到 $D_i=13/3$。这些都是闭端点。秩限制仍服从给定 $A$ 的实际维数。

**反求权重。** 记 $d_i=2Q_i\Phi_i/h$，$D=\sum_i d_i$，$D\ne0$ 时 $\lambda_i=d_i/D$。§§7–9 只用输入给出 $d_i$ 相对静态值的联合误差和 $D>0$ 的充分条件。五场例子对全部 $|J|\le1$ 严格排除 $\lambda_5=Q_5^2/\sum Q_i^2$。该结论覆盖全部极小分支，未假设唯一性。

**证明地位。** 本文补上这一矩阵范围的普通轴步骤。存在、内点、端点、远端和时空解释沿用项目分析稿，仍待独立核对。仅给 $Q,J,A$ 时的[尺度反例](rotation-work.md)仍成立。没有由此得到任意矩阵或通用闭式。

## 2. 逐行判据和取向

固定取向。要求 $0<b\le2$、$0\le D_i\le3+b$，以及每行都有 $0<u_i\le1$ 使
$$
\begin{aligned}
 (1-u_i)(D_i-3)&\le(4-b)u_i,\\
 4u_i&\le1+G_{ij},\qquad 2u_i\le1-G_{ij}\quad (j\ne i).
\end{aligned}                                                        \tag{2}
$$
这里 $u_i$ 是辅助系数，和几何势无关。取 $u_i=b/4$ 即知 (1) 足够。若 $n\ge2$，每行都有邻行，由 $D_i-3\le4u_i$ 和 $6u_i\le2$ 得
$$
 D_i\le\min(13/3,\ 4+G_{ij},\ 5-2G_{ij}) .
$$
故 §1 两个上限在 (2) 内确实达到最优。它们只限制本判据。单场仍宜用[单行稿](rotation-joint.md)的 $D_1\le7$。

**直接消去连续参数。** 令 $e_i=(D_i-3)_+$。若有正项取 $b=\max_i e_i$，全零时取 $b=1$。若 $b>2$ 则检验失败。有正项时这是最小容许 $b$，减小 $b$ 只放宽 (2)。正项取
$$
 u_i=\frac{e_i}{4-b+e_i}.
$$
这是最小可行候选。任一非对角元绝对值达到或超过一即失败。其余行取 $u_i$ 为 1 与所有 $(1-|G^0_{ij}|)/4$（$j\ne i$）的最小值，两个取向均满足该行的逐对限制。

**消去符号搜索。** 每一对只须检查 $\pm G^0_{ij}$ 是否落在
$$
 [4\max(u_i,u_j)-1,\ 1-2\max(u_i,u_j)].
$$
两个都允许则不连边，都不允许则失败。只有一个允许就在图上记录相对符号。每个连通分量任选一点置正，沿边传播。矛盾恰好对应某个闭环的符号积为负。故给定 Gram 矩阵后仅需二次数量的有理运算或实数比较。这里判定的是 (2) 有解。失败不推出物理解不存在。

## 3. 两个对数估计为什么能合用

在普通轴小圆柱中采用[向量稿 §§3–4](rotation-vector.md)的局部电磁对偶、轴常数平移和归一化。变号行同时交换电磁势并修正中心势，保持扭转一形式及能量，实际物理荷不动。下式已取选定取向，$\beta_i=\epsilon_i\alpha_i$。令 $\xi=\log X=2\log\rho+v$，$X=g_{\phi\phi}$，$w=(\xi,\sigma)/2$，$a_i^\pm=(1,\mp\beta_i)$。在单个正交微分方向取
$$
\begin{aligned}
 x_i&=e^{-a_i^+\cdot w}\chi_i,& p_i&=e^{-a_i^+\cdot w}d\chi_i,\\
 y_i&=e^{-a_i^-\cdot w}\psi_i,& q_i&=e^{-a_i^-\cdot w}d\psi_i,\\
 z&=e^{-\xi}(Y-2\psi\cdot\chi)/2,&
 Z&=e^{-\xi}(dY-4\psi\cdot d\chi)/2.
\end{aligned}
$$
令 $U=z-x\cdot y$，星号把 $(x,p,q,U,Z)$ 换为 $(y,q,p,-z-x\cdot y,-Z)$。设
$$
\begin{aligned}
 r&=1+b/4,\quad\gamma=4-b,\quad W=1+4(|x|^2+rU^2),\\
 g_i&=1+D_i,\quad f_i(x)=\frac{g_i x_i^2}{1+g_i x_i^2},\quad
 s_i=(1-u_i)/u_i,\\
 \tau_i&=\begin{cases}s_i&D_i\ge3,\\50+4s_i&D_i<3.\end{cases}
\end{aligned}
$$
比较函数为
$$
 \Psi=\log W+\log W^*+
 \sum_i\tau_i[\log(1+g_i x_i^2)+\log(1+g_i y_i^2)].
$$
共享对数含唯一的物理扭转势。逐行对数补偿其非对角项，共享对数反过来补偿强行的对角损失。由 (2)
$$
\begin{aligned}
 &0\le s_i\le\tau_i,\quad4s_i\le g_i\tau_i,\quad\tau_i(D_i-3)\le\gamma,\\
 &(1+s_i)(1+G_{ij})\ge4,\qquad(1+s_i)(1-G_{ij})\ge2\quad(i\ne j).
\end{aligned}                                                        \tag{3}
$$
反过来取 $u_i=1/(1+s_i)$，由 (3) 和原对角限制恢复 (2)。

## 4. 保留扭转项并配对不同的行

以下所有 Laplace 公式按方向分摊，最后求和。置
$$
\begin{aligned}
 P&=-2|x|^2|p|^2+2\sum_{ij}G_{ij}x_i^2p_j^2-4(x\cdot p)^2,\\
 Q&=6|x|^2|q|^2-2\sum_{ij}G_{ij}x_i^2q_j^2+(4+b)(x\cdot q)^2 .
\end{aligned}
$$
$Q$ 在本节表示二次式。由[向量稿 §4](rotation-vector.md)的一般 $r$ 公式和 Cauchy 不等式（取该稿 $a=4$），
$$
\begin{aligned}
 \Delta\log W&\ge4(|p|^2-|q|^2)+4\mathcal R/W,\\
 4\mathcal R&=4(P+Q-\gamma|x|^2|q|^2)+\gamma W(|q|^2+Z^2)\\
 &\quad+b|q-2Zx|^2+2bZ^2 .
\end{aligned}                                                        \tag{4}
$$
第二行是恒等式。尤其 $8-4r=\gamma$，保留 $U^2Z^2$ 的系数使 $Z^2$ 的控制与 $W$ 大小无关。

由[逐行链式公式 §3](rotation-twist.md)，独立对数之和的 Laplace 下界为 $C+M+C^*+M^*$，其中仅略去非负平方，
$$
\begin{aligned}
 C &=2\sum_{i\ne j}\tau_i f_i(x)[(1+G_{ij})p_j^2+(1-G_{ij})q_j^2],\\
 M &=\sum_i\tau_i\left[\frac{g_i(q_i+2x_iZ)^2}{1+g_i x_i^2}
             +(3-D_i) f_i(x)q_i^2\right].
\end{aligned}
$$
设 $t_i=4x_i^2/W$，则 $\sum t_i\le1$，且 (3) 给 $\tau_i f_i(x)\ge s_i t_i$。在 $4(P+Q-\gamma|x|^2|q|^2)+WC$ 中，对 $i\ne j$，$x_i^2p_j^2,x_i^2q_j^2$ 的系数下界分别为 $16,4(4+b)$。将两种顺序合并，连同点积交叉项至少为
$$
16(x_i p_j-x_j p_i)^2+4(4+b)(x_i q_j+x_j q_i)^2 .
$$
对角项为 $8(D_i-3)x_i^2p_i^2+8(3+b-D_i)x_i^2q_i^2$，第二项非负。因此
$$
 \Delta\log W+C\ge4(|p|^2-|q|^2)+\gamma(|q|^2+Z^2)
             -\sum_i2(3-D_i)t_i p_i^2 .                              \tag{5}
$$

## 5. 弱耦合行怎样共用同一份扭转能量

从 (5) 扣去的每项都与另一侧的 $M_i^*$ 配对。对 $D_i\ge3$，扣项非正，且 $\tau_i(D_i-3)\le\gamma$。对 $0\le D_i<3$，记 $e=3-D_i,\ g=g_i,\ p=p_i,\ y=y_i,\ t=t_i$。有
$$
 p^2\le (p-2yZ)^2+24y^2p^2+Z^2/6 .
$$
右减左恰为 $4y^2Z^2+(12yp-Z)^2/6$。加上 $gy^2p^2$ 后乘 $2et$，使用 $e\le3$、$t\le1$、$2(g+24)\le50g$ 和 $\tau_i\ge50$，除以 $1+gy^2$ 得
$$
 2etp^2\le M_i^*+tZ^2 .
$$
因此两类行统一满足
$$
 2(3-D_i)t_i p_i^2+\gamma(1-f_i(y))p_i^2
       \le M_i^*+\gamma p_i^2+t_i Z^2 .
$$
这里关键是 $\sum t_i\le1$。不论有多少弱行，总共至多借用一次 $Z^2$。将 (5) 和星号式相加，
$$
\boxed{\quad
 \Delta\Psi\ge
 \gamma\sum_i\left(\frac{q_i^2}{1+g_i x_i^2}+\frac{p_i^2}{1+g_i y_i^2}\right)
       +2(3-b)Z^2 .\quad}                                           \tag{6}
$$
该式在所有有限势值处非负，不需要先知道势有界。若两种逐行分母均不超过 $B\ge1$，由 $b\le2$ 得
$$
 |p|^2+|q|^2+2Z^2\le B\Delta\Psi.
$$
这里把 $B$ 留到次平均之后才固定。场数无关的是允许的耦合范围及 (6) 的系数。局部界 $B$ 仍可依赖输入和圆柱位置。

## 6. 从比较函数回到时空

令 $\mathcal K$ 为全部方向 $|p|^2+|q|^2+2Z^2$ 之和。在整个小圆柱中 $-\Delta_3 v=2\mathcal K$ 分布成立，$\mathcal K$ 可积。逐方向式 (6) 求和先给出轴外次调和性。

**跨轴。** 取 $\eta$ 为轴向坐标，$l=\log(\rho_0/\rho)$。按[向量稿 §6](rotation-vector.md)，几乎处处的径向切片能量 $E(\eta)$ 局部可积。由轴迹及 Cauchy 不等式，归一化的 $x,y,z$ 皆受 $C(1+E)^2e^{CE}$ 控制。故
$$
 0\le\Psi\le C(1+E),\qquad |v|\le C(1+\sqrt{lE}).
$$
对非负测试函数乘以在 $l\le L$ 为一、$l\ge2L$ 为零的光滑截断。二阶截断误差由
$C L^{-2}\int_L^{2L}(1+\sqrt l)\,dl=o(1)$ 控制，一阶交叉项指数衰减。由此 $\Psi$ 跨轴次调和。次平均给局部上界，共享对数即控制 $x,y$，因而在较小柱中有统一 $B$。

**排除坏点。** 再次截断给 $\Delta_3\Psi\ge\mathcal K/B$。于是 $\Psi+v/(2B)$ 次调和，故 $v$ 局部向上有界。以任一轴心 $P$ 为中心，$v$ 与源 $2\mathcal K$ 的局部 Newton 势相差调和函数。球面平均把势核改为 $1/(4\pi\max(\delta,|\xi-P|))$。沿好半径 $\delta\downarrow0$ 用单调收敛得到
$$
 \int_{B_R(P)}\frac{\mathcal K(\xi)}{|\xi-P|}\,d^3\xi<\infty .
$$
这正是[边界稿 §§8–11](rotation-edge.md)的充分条件，覆盖每个普通轴心。回到原取向时能量不变。

**依赖链。** 极小映射和内正则性取自[直接法](rotation-direct.md)。[端点稿](rotation-rod.md)处理视界两极，视界内部与远端用[边界稿](rotation-edge.md)。与本节结合，才可用[四维重建稿](rotation-spacetime.md)恢复正则外区及非极端视界邻域。未证明深内部延拓或全局事件视界判定。

## 7. 一次控制全部电功的偏差

余下公式回到原取向。假设带电行间 $C_{ij}=1+G^0_{ij}\ge0$，这是 (2) 自动满足的较弱条件。可略去零荷行，其电功为零。记
$$
 a_i=2Q_i^2/h^2,\quad B_i=(-1,\alpha_i),\quad C_{ij}=B_i\cdot B_j,\quad
 R=4J^2/h^4,\quad L=a^{\mathsf T}Ca .
$$
用 $W_0(a)$ 表示[静态稿 §2](rotation-work.md)的值函数。由[能量稿 §§2–3、11](rotation-envelope.md)，约化最小值 $\mu=m/h$ 满足 $W_0(a)\le\mu\le W_0(a)+R$。电能和磁能除以 $h$ 后记为 $E_i,H_i$，则 $d_i=E_i-H_i$。对 $|z_i|\le1$、$0<t\le1$ 同时把 $\chi_i$ 乘 $\sqrt{1+tz_i}$，删除磁势和扭转势。静态比较给出
$$
 W_0(a+t\delta)\le\mu-\sum H_i+t\sum z_i E_i
     \le\mu+t\sum z_i d_i,\qquad \delta_i=a_i z_i.                   \tag{7}
$$
这只收一次旋转代价。轴上有疑点时也可作变分比较，物理解解释另需正则性。

**静态下界。** 静态泛函为 $\int_0^1(s|U'|^2/2+\sum_i a_i e^{B_i\cdot U})\,ds$，其中 $s=1-h/r$，$U(1)=0$。设 $U$ 和 $U+V$ 分别在 $a$ 和 $a+t\delta$ 取到极小。令 $f_i=e^{B_i\cdot U}$、$d_i^0=a_i\int f_i$。由 $(sU')'=\sum a_i B_i f_i$ 及 $C\ge0$ 逐项成立，得到 $f_i\le1$。在新参数下用指数函数的切线下界，原参数的一阶变分为零，于是
$$
 W_0(a+t\delta)-W_0(a)-t\sum z_i d_i^0
 \ge\int_0^1(s|V'|^2/2-tF\cdot V')\,ds ,
 \quad F(s)=\sum_i\delta_i B_i\int_0^s f_i .
$$
分部积分没有边界项，因为 $F(0)=0,V(1)=0$。令 $L_z=|\delta|^{\mathsf T}C|\delta|$，其中绝对值逐项取。则 $|F(s)|^2\le s^2 L_z$。完成平方给右边至少为 $-t^2 L_z/4$。

## 8. 无级数的归一化条件和区间

结合 (7) 和静态下界，先用 $z$ 与 $-z$，再取各分量误差的符号，得到
$$
\begin{aligned}
 \left|\sum z_i(d_i^0-d_i)\right|&\le tL_z/4+R/t,\\
 \boxed{\quad\sum_i |d_i-d_i^0|\le tL/4+R/t.\quad}
\end{aligned}\tag{8}
$$
只取第 $i$ 行时用 $C_{ii}a_i^2$ 代替 $L$。有电荷且 $0<R\le L/4$ 时，取 $t=2\sqrt{R/L}$ 得联合误差 $\sqrt{RL}$。$R=0$ 取极限。上述比较允许多个极小分支。

**分母。** 记 $k_i=(Ca)_i$，$\ell_i=\sum C_{ij}a_j k_j$。静态方程给
$$
 0\le -\log f_i(s)=\sum_j C_{ij}a_j\int_s^1\frac1r\int_0^r f_j(v)\,dv\,dr
       \le k_i(1-s).
$$
故 $\int_0^1 f_i\ge(1-e^{-k_i})/k_i\ge1/(1+k_i)$，零点取连续值。沿 $a$ 到 $2a$ 积分静态值函数的导数，结合 (7) 取 $t=z_i=1$，得到
$$
 \boxed{\quad D\ge W_0(2a)-W_0(a)-R
                \ge \sum_i\frac{a_i}{1+2k_i}-R .\quad}              \tag{9}
$$
单行加倍给 $d_i\ge a_i/(1+k_i+C_{ii}a_i)-R$。只要有非零荷，(9) 对每个电荷尺度都给出了显式的非零旋转区间。不要求 $2(\max C_{ii})\sum a_i<1$。

**只用有理运算。** 代入 $f_j(v)\ge1-k_j(1-v)$ 回估 $-\log f_i$，在 $s$ 上积分得到下界 $k_i/2-\ell_i/3$。系数 $1/3$ 来自 $\int_0^1(r-r^2/2)\,dr$。对 $x\ge0$ 使用 $1-x\le e^{-x}\le1-x+x^2/2$，可得
$$
 a_i\max\{1-k_i/2,1/(1+k_i)\}\le d_i^0
 \le a_i\min\{1,1-k_i/2+\ell_i/3+k_i^2/6\}.                          \tag{10}
$$
再用 (8)–(9) 即得输入决定的区间。下界非正时保留未归一化电功，不推断分母为零。

## 9. 五场例子与可复算的程序

指定 $A=2I_5,\ Q=(1,2,3,4,5),\ h=200,\ |J|\le1$。判据 (1) 取 $b=1$，各 $u_i=1/4,\tau_i=3$。采用 (8)–(10)，$t=1/20$。此时
$$
 a_i=i^2/20000,\qquad k_i=(55+4i^2)/20000,\qquad
 L=6941/20000^2,\qquad R\le4/200^4 .
$$
联合绝对误差至多 $8541/32000000000$。$D$ 的外包为 $[0.0027410568,0.0027416485]$。向外舍入得到

| 分量 | 下界 | 上界 |
|---|---:|---:|
| $\lambda_1$ | 0.0181920088 | 0.0182326675 |
| $\lambda_2$ | 0.0728001786 | 0.0728548431 |
| $\lambda_3$ | 0.1637385664 | 0.1638215900 |
| $\lambda_4$ | 0.2908943295 | 0.2910280489 |
| $\lambda_5$ | 0.4541094882 | 0.4543283363 |

直接取 $D\ge55/20000-L/2-L/80-20R$ 及
$$
 d_5\le a_5[1-k_5/2+(L+4a_5k_5)/3+k_5^2/6]+5a_5^2/80+20R
$$
就能证明
$$
 \lambda_5\le\frac{797017469}{1754276380}<\frac5{11}.
$$
这说明裸电荷平方比例在该区间失效。区间仍含静态值，不能据此断言旋转改变了多少。

**运行。** [程序](../scripts/rotation_pool.py)复用[输入校验](../scripts/rotation_work.py)和[向外舍入](../scripts/rotation_envelope.py)，仅用 Python 标准库。可只给 A 或 Gram，加入其余物理输入则同时给电功界。程序中的 J 表示角动量绝对值上限。例子和[边界核对](../scripts/rotation_pool_check.py)可用如下命令复现。

~~~sh
echo '{"h":200,"J":1,"charges":[1,2,3,4,5],"step":"1/20",
 "A":[[2,0,0,0,0],[0,2,0,0,0],[0,0,2,0,0],
      [0,0,0,2,0],[0,0,0,0,2]]}' | python3 scripts/rotation_pool.py
python3 scripts/rotation_pool_check.py
~~~

## 10. 对照旧范围、核验与剩余问题

**真正新增的范围。** 对 $G^0=dI_n$，[向量稿 §8](rotation-vector.md)的 (V) 只到 $\min(4,3n/(n-1))$。更一般地，§9 的平均行长平方界至多 $3+4/n$。现在任意 $n\ge5$ 都能取 $4I_n$。另一族 $4I_n+\mathbf1\mathbf1^{\mathsf T}/3$ 对 $n\ge4$ 也超过旧平均界。这两族正定，标量维数至少为 $n$ 即可实现。取非零且绝对值互异的荷列时，旧行合并要求同组 $4(Q_i^2-Q_j^2)=0$，不能使用。所有行都强于 3，也不能把多余行放进旧弱行组。比较的是项目中给定判据对全部 $h,Q,J$ 的保证，不能由此排除其他构造。

**核验与文献。** 本轮经 Lean MCP 逐项核验、黑洞入口构建和独立公理检查，只用标准三公理。MCP 在返回结果后有事件循环关闭日志。核验范围如下。

- [PoolRow](../LeanSmallProblems/BlackHoles/RotationPoolRow.lean) 和 [PoolGram](../LeanSmallProblems/BlackHoles/RotationPoolGram.lean) 处理逐行分母、弱行及双和。
- [PoolLap](../LeanSmallProblems/BlackHoles/RotationPoolLap.lean) 和 [PoolRange](../LeanSmallProblems/BlackHoles/RotationPoolRange.lean) 由向量微分表达式到 (6)、局部源控制和矩阵范围。链式法则在真实解上的适用、符号图算法、跨轴与重建仍为分析论证。
- [PoolWork](../LeanSmallProblems/BlackHoles/RotationPoolWork.lean) 处理平方、删磁后的比较、联合绝对误差推论、分母正性推论、指数下界和五场末步有理比较。静态变分、积分估计和程序未形式化。

核对[文献笔记 §4](rotation-prior.md)并补查 alphaXiv。[Yazadjiev §4](https://arxiv.org/abs/1009.2442) 在其假设下给单场 $\alpha^2\le3$ 唯一性，[Herdeiro 等](https://arxiv.org/abs/2506.15798) 研究一般单场有限旋转的数值解。均未用来推断此处的多场存在或唯一性。没有据检索断言首创。

**下一步取舍。** 本文扩大了[联合能量稿](rotation-envelope.md)中可解释为正则外区的范围。要去掉 (2)，优先检验轴坏点放大极限的源球质量除以半径能否趋零，见[集中稿](rotation-seed.md)。例如 $G^0=5I_5$ 已经超出本判据。要把权重外包收缩到唯一读数，还需证明给定数据的所有极小分支电功比例相同或有可执行的选支规则。一般耦合的闭式解还缺从输入直接构造完整场的公式。
