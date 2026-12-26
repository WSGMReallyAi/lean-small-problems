# Erdős 677 的任意高度单候选定理与联合窗口

2026-12-26。接续[任意高度联合判据](erdos677-joint-height.md)。[本轮 Lean 提交](https://github.com/WSGMReallyAi/lean-small-problems/commit/1064ab3244eb1c434a9899ab64fab879e99c26a1)。

**主结论。** 固定长度、周期类和高度带后，先分别逼近同一数的根和根的平方。由两个剩余类算出一条直线和一个二次方程，联立后至多取两个有符号整数根。只用幂界、同余和二次方程就能把它们压到至多一组起点。此时尚未检验两区间的乘积比或最小公倍数。对这组起点，任一配对子族、任一阶窗口条件失败，都能排除整个带内该类的所有起点。**尚未证明每次都会失败。**

## 1. 量词和变量

设 $k\ge2,\ m\ge n+k,\ n\ge0$。写 $P_a=\prod_{i=1}^k(a+i)$，$M_a=\operatorname{lcm}_{1\le i\le k}(a+i)$，$\ell_a=P_a/M_a$，$L_j=\operatorname{lcm}(1,\ldots,j)$，$L_0=1$。本文称 $M_m=M_n$ 为碰撞，记 $\Delta_0=|M_m-M_n|/\gcd(M_m,M_n)$。

任选 $L_{k-1}\mid q,\ q\ge29k^2$，例如 $q=29k^2 L_{k-1}$。选 $0\le a,b<q$ 和正整数 $N$，保持

$$
m\equiv a,\quad n\equiv b\pmod q,\qquad
x=2m+k+1,\quad y=2n+k+1,\quad kN\le y\le2kN.
$$

由损耗的周期性，令 $g=\gcd(\ell_b,\ell_a),\ A=\ell_b/g,\ B=\ell_a/g$。在此类中，碰撞等价于 $A P_m=B P_n$。为保留正反窗口的原记号，另记 $d=m-n,\ X=m+n+k+1$，于是 $x-y=2d,\ x+y=2X$。

取 $\xi=(B/A)^{1/k}$，**独立**选择两组整数近似

$$
1\le v\le N,\quad |v\xi-u|\le\frac1{N+1},\qquad
1\le s\le16N^2,\quad |s\xi^2-r|\le\frac1{16N^2+1}.
$$

[CenterProbe.exists_approx](../LeanSmallProblems/Erdos677/CenterProbe.lean) 和 [BandConic.probes_exist](../LeanSmallProblems/Erdos677/BandConic.lean) 给出存在性。Lean 使用等价的非负整数幂比较。任取一组合法近似即可，不必猜测真实起点，不要求任何一组是下逼近。

## 2. 从一次近似到二次近似

**一次。** 对称配对给出 $(x/y)^k\le P_m/P_n$，而 $4^kP_n^2\ge(y^2-(k-1)^2)^k$。由 [CenterProbe.band](../LeanSmallProblems/Erdos677/CenterProbe.lean)，碰撞蕴含

$$
-2k<uy-vx<5k.
$$

令 $x_0=2a+k+1,\ y_0=2b+k+1$。记 $[z]_j$ 为模 $j$ 的最小非负代表元。令 $e=[uy_0+2k-vx_0]_{2q}$，则 $0<e<7k$ 且 $uy-vx=E=e-2k$。

**二次。** 令 $K=k-1,\ c=k^2-1,\ T(z)=3z^2-c,\ F=y^2-K^2$。配对族

$$
w_i=12(n+i)(n+k+1-i)=3\big(y^2-(2i-k-1)^2\big),\quad 1\le i\le k
$$

的算术平均为 $T(y)$，乘积为 $12^kP_n^2$。每项在 $[3F,3F+3K^2]$ 中。[QuadraticMean.adj_am_lower](../LeanSmallProblems/Erdos677/QuadraticMean.lean) 把均值误差控制到二阶。一般地，若 $w_i\in[D,D+H],\ D>0$，均值为 $T$，令 $w'_i=2D+H-w_i$。则 $w_iw'_i\ge D(D+H)$，而两均值之积至多为 $(2D+H)^2/4$。对 $w'_i$ 用算术几何平均不等式，可得

$$
\left(\frac{4D^2T}{4D^2+H^2}\right)^k\le\prod_i w_i\le T^k.
$$

在从 $n$ 到 $m$ 的平移中，所有 $w_i$ 同加 $R=12dX$。[AdjustedRatio.shift_ratio](../LeanSmallProblems/Erdos677/AdjustedRatio.lean) 使用恒等式
$(w_i+R)(T^2+Rw_i)-w_i(T+R)^2=R(w_i-T)^2$，
再对 $T^2+Rw_i$ 取几何平均。合并两侧估计得

$$
\frac{T(x)}{T(y)}
\le \left(\frac{P_m}{P_n}\right)^{2/k}
\le \frac{T(x)}{T(y)}\left(1+\frac{K^4}{4F^2}\right).
$$

左侧在 $k\ge3,m>n$ 时严格。这里的均值修正把相对误差从 $O(K^2/y^2)$ 降至 $O(K^4/y^4)$，使分母上界可取到 $16N^2$。

若 $N\ge2$，则 $y\ge2K$。碰撞时 $x\le4y$，故 $T(x)\le48y^2$。设 $J=rT(y)-sT(x)$。由 [QuadraticProbe](../LeanSmallProblems/Erdos677/QuadraticProbe.lean) 及 [BandConic.collision_band](../LeanSmallProblems/Erdos677/BandConic.lean)，

$$
-c<J<343k^2.
$$

具体地，近似误差至多 $T(y)/(16N^2+1)<c$。另一项至多
$sT(x)K^4/(4F^2)\le342k^2$，这里用了 $3y^2\le4F$ 与 $kN\le y$。常数仅取方便的充分值。

由 $T(2n+k+1)=12n^2+12n(k+1)+2(k+1)(k+2)$ 可知 $J$ 的模 $12q$ 值已定。计算

$$
j=[rT(y_0)+c-sT(x_0)]_{12q},\qquad C=\frac{j+(r-s-1)c}{3}.
$$

[QuadraticLock](../LeanSmallProblems/Erdos677/QuadraticLock.lean) 给出 $0<j<344k^2$，$J=j-c$，$ry^2-sx^2=C$。因 $T(x)-T(y)\ge k^2$，若 $r\le s$，便有 $J\le-k^2$，矛盾。于是 $r>s$ 且 $C>0$。代码用整数除法定义 $C$，真实碰撞时分子必为三的倍数。

## 3. 直接恢复起点与唯一性

置

$$
D=rv^2-su^2,\quad \mathcal R=srE^2+DC,\quad z=rvy-sux.
$$

[ConicLine.conic_identity](../LeanSmallProblems/Erdos677/ConicLine.lean) 给出

$$
\boxed{z^2=\mathcal R,\qquad Dx=uz-rvE,\qquad Dy=vz-suE.}
$$

* 若 $D\ne0$，先检验 $\mathcal R$ 是否为整数平方，再分别对两个符号检验整除、起点同余、顺序和高度带。
* 若 $D=0$，令 $p=2suE,\ t=sE^2+v^2 C$。若 $p=0$ 则因 $C>0,\ v>0$ 无解，否则 $y=t/p,\ x=(ut-pE)/(vp)$。同样检验整除及范围。
* 若 $N=1$，$y\le2k,\ x\le8k$，故 $m,n<q$，直接使用 $(a,b)$。此分支不使用二次近似的误差界。

再要求 $B^2\le16^k A^2$ 和

$$
B^2(y^2-K^2)^k\le A^2(x^2)^k\le B^2(y^2)^k.
$$

[BandUnique](../LeanSmallProblems/Erdos677/BandUnique.lean) 证明，任意两个满足这些界的候选有相同的中心分数。事实上，同一带内 $y'/y$ 及 $y/y'$ 均至多为 2，且 $y,y'\ge2K$。两侧幂界推出 $|x'y-xy'|<8K^2$，同余使其被 $2q$ 整除。故 $x'y=xy'$。同一个非零 $C$ 随后固定比例尺。

[BandTest.candidate_unique](../LeanSmallProblems/Erdos677/BandTest.lean) 对固定 $a,b,k,q,N,u,v,r,s$ 只要求 $k\ge2,\ q\ge4K^2$ 和两对坐标都满足候选条件，就推出它们相等。此步不使用近似的合法性或 $P_m A=P_n B$。证明真实碰撞一定通过候选条件时，才使用第 1 节的周期、模数和近似假设。

[BandTest.test_iff](../LeanSmallProblems/Erdos677/BandTest.lean) 把上述反解写成对任意附加谓词 $W(m,n)$ 的充要检验。取 $W$ 恒真可先找候选。取 $W$ 为 $P_m A=P_n B$ 与其他所需条件的合取，exact_test 就能判定此带此类有没有真实碰撞。附加谓词可判定时，检验亦可判定。

## 4. 任意子族的正反窗口

以 $S\subseteq\{1,\ldots,\lfloor k/2\rfloor\}$ 表示选中的配对。设
$f_i(z)=(z+i)(z+k+1-i)$。有 $f_i(m)=f_i(n)+dX$。令 $M_S$ 是 $f_i(n)$ 在 $S$ 上的最小公倍数，$N_S$ 是所有参与配对的单项的最小公倍数。

[PairLcm](../LeanSmallProblems/Erdos677/PairLcm.lean) 和 [CenterRemoval](../LeanSmallProblems/Erdos677/CenterRemoval.lean) 对任意同和正整数对给出精确公式，应用到此处即

$$
M_S=N_S\gcd(N_S,2n+k+1),\qquad
Q_S=\frac{dX}{\gcd(dX,M_S)}
=\frac d{\gcd(d,N_S)}\frac X{\gcd(X,N_S)}.
$$

把未选项全部并入系数 $a_S=A P_m/\prod_{i\in S} f_i(m)$，$b_S=B P_n/\prod_{i\in S} f_i(n)$，记 $g_S=\gcd(a_S,b_S)$。碰撞时每个非空 $S$ 都有 $a_S<b_S$ 且 $g_S Q_S\mid b_S-a_S$。

记 $q_d=d/\gcd(d,M_n), q_X=X/\gcd(X,M_n)$。偶长取全部配对就有 $q_dq_X\mid B-A$，无须 $q_d,q_X$ 互素。任意长度可把每一对算两次并计入中心平方，得 $q_dq_X\mid B^2-A^2$。若 $k=2h+1,\ h>0$，设 $x_c=m+h+1,\ y_c=n+h+1,\ g_c=\gcd(x_c,y_c),\ u_c=g_c/\gcd(g_c,L_h)$。只把中心留在外面，得到

$$
\gcd(Ax_c,By_c)\ q_dq_X u_c^2\mid By_c-Ax_c,\qquad
\boxed{g_c^3 q_dq_X < L_h^2(B-A)y_c}.
$$

[PairCut.nonzero](../LeanSmallProblems/Erdos677/PairCut.lean) 直接从反向不等式推出 $\Delta_0>0$。

## 5. 联合删项和任意阶精度

[WindowValuation](../LeanSmallProblems/Erdos677/WindowValuation.lean) 对平移和反射统一使用 $x_i=\varepsilon y_i+D$。若 $D>0,\ \varepsilon=\pm1,\ A\prod x_i=B\prod y_i,\ \gcd(A,B)=1$，令 $q_S=D/\operatorname{lcm}_{i\in S}\gcd(D,y_i)$，则对 $i\in S$ 有

$$
\gcd\left(|A-\varepsilon^{|S|}B|,q_{S\setminus\{i\}}\right)=q_S.
$$

原区间正反窗口分别满足
$\gcd(|B-A|,d/\gcd(d,L_{k-1}))=q_d$ 和
$\gcd(|B-(-1)^k A|,X/\gcd(X,L_{k-1}))=q_X$。

对配对族，令 $L=L_{\lfloor k/2\rfloor-1}L_{k-2}$，$Z=dX/\gcd(dX,L)$，
$c_i=\gcd(dX,f_i(n)),\ w_i=c_i/\gcd(c_i,L)$，$F_S=\gcd(|a_S-b_S|/g_S,Z)$。因为 $f_j(n)-f_i(n)=(j-i)(k+1-i-j)$，不同配对的公因数都整除 $L$。[WindowBalance](../LeanSmallProblems/Erdos677/WindowBalance.lean) 先在任意有限族上拆出高于公共界的素数幂，再得到

$$
F_S\prod_{i\in S}w_i=Z,\qquad F_{S\setminus\{i\}}=F_S w_i,\qquad
\boxed{\prod_{i\in S}F_{S\setminus\{i\}}=Z F_S^{|S|-1}}\quad(S\ne\varnothing).
$$

首式也允许空集。取全部配对时，最后一式的各项只需用周期系数、删掉的一对及奇长中心计算。

更高阶取 $M=M_S,\ Q=Q_S,\ v_0=M/\gcd(dX,M),\ z_i=M/f_i(n)$，置

$$
U_j=\sum_{\substack{T\subseteq S\\1\le |T|\le j}}Q^{|T|}v_0^{j-|T|}\prod_{i\in T}z_i,\qquad
P_j^*=\gcd(U_j,Q^{j+1}).
$$

[HarmonicWindow](../LeanSmallProblems/Erdos677/HarmonicWindow.lean) 和 [CutHarmonic](../LeanSmallProblems/Erdos677/CutHarmonic.lean) 给出 $P_0^*=Q,\ P_1^*=Q\gcd(Q,\sum_i z_i),\ P_j^*\mid P_{j+1}^*$。对每个非空 $S$ 和每个 $j\ge0$，碰撞强迫

$$
\gcd(b_S-a_S,g_S Q^{j+1})=g_SP_j^*\le b_S-a_S.
$$

若 $Q=1$，各阶精度始终为 1。提高次数本身不能保证出现矛盾。

## 6. 剩余问题与复核

[WindowTerminal.reject](../LeanSmallProblems/Erdos677/WindowTerminal.lean) 把候选唯一性和第 5 节的任意一项失败联立。对每个 $m',n'$ 在同一带同一类内都得到 $\Delta_0(m',n',k)>0$。无候选时直接用 BandTest.whole_band。

WindowTerminal.all_heights 对固定的 $k,q$ 给出原命题的等价条件。所有 $a,b<q$、所有正整数 $N$ 下，最终乘积检验都须失败。因为 $\lfloor y/k\rfloor$ 总能选作带参数，任意高度都覆盖了。各带可以重叠。这个定理没有消掉对 $N$ 的全称量词。还要证明对每一组允许参数，候选必为空或在末端失败。

另有两个独立间隔结论。[CenterTwice.band_twice](../LeanSmallProblems/Erdos677/CenterTwice.lean) 只需 $2q\ge7k$、同一系数对和同余类，就把带内真实碰撞数压到至多二。若有 $Au^k\le Bv^k$ 的有效一次近似，CenterProbe.band_unique 可降至一，Dirichlet 逼近本身不保证此方向。[TriangleGap.triangle_gap](../LeanSmallProblems/Erdos677/TriangleGap.lean) 证明同一模 $q$ 剩余类的三组碰撞，若 $L_{k-1}\mid q$ 且 $n_1<n_2<n_3$，则

$$
2q^2(n_1+1)<(n_3-n_1)(k-1)^2.
$$

证明先沿直线考察乘积比的对数导数，用同序加权不等式和 Rolle 定理排除三点共线，再用两个中心分数行列式控制三角形面积。非零的二倍面积被 $q^2$ 整除。间距不能排除同类首个碰撞。

[统一入口](../LeanSmallProblems/Erdos677/All.lean) 构建通过。新增 20 个文件的 160 条公开结论逐项检查公理，依赖限于 propext、Classical.choice、Quot.sound。Lean MCP 对 20 个新文件及统一入口返回空诊断，客户端在退出清理时报告事件循环已关闭，独立的 Lake 和 Lean 检查均成功。另行检查恒真谓词及末端乘积比较的 Decidable 实例。独立代理只读审阅 BandConic、BandTest、WindowTerminal，未发现以真实碰撞为前提证明候选唯一的循环，未独立重建全部模块。未做数值枚举，没有增加外部文献假设。原题 erdos_677 的 sorry 保留。
