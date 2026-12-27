# Erdős 677 的大点插值与全表交数预算

设 $k\ge2,\ m\ge n+k,\ n\ge0$，$M_a=\operatorname{lcm}(a+1,\ldots,a+k)$，$H=\log m$。假设 $M_m\mid M_n$。记
$$
 L=L_k,\qquad g_z=\gcd(m+i,n+j),\qquad
 U_z=\frac{g_z}{\gcd(g_z,L)},\qquad z=(i,j)\in[k]^2 .
$$

**结论（纸笔）。** 在 $H\ge k^2$ 时一致地有
$$
 \boxed{\frac{1}{kH}\sum_z\left|\log U_z-\frac Hk\right|
   \ll \frac{k}{\sqrt H}.}                    \tag{1}
$$
特别地，沿 $k\to\infty,\ H/k^2\to\infty$ 的任意序列，全表对数权趋于均匀，且至少 $(1-o(1))k^2$ 格各含不同的 $p>k$。因此该高度下三行所恢复的**首个**真实碰撞也必须满足这个密度和质量条件，无须有第二个点。

[逐格高阶消去](erdos677-packets.md) §5 的同类收敛结论要求 $H/(k^2\log k)\to\infty$，[二项式插值](erdos677-multiscale.md) 在 $H\gg k^2$ 给正比例支撑。这里把辅助式选成在大点消失，再由局部交数控制格上误差。无需另以大点高度超过结式范数来保证辅助式在大点**不**消失。以下所有隐常数绝对。

## 1. 一个辅助式的局部上界

令 $P(x)=\prod_{i=1}^k(x+i)$。由[单向整除时的小系数](erdos677-packets.md) §5，有互素正整数 $1\le A<B\le L$，使
$$
 F(x,y)=A P(x)-B P(y),\qquad F(m,n)=0.
$$
由[乘积曲线](erdos677-gcd.md) §3.1，$F$ 绝对不可约。

对任意非负整数 $a=qk+r,\ 0\le r<k$，定义
$$
 B_a(x)=\left(\binom{k+x}k\right)^q\binom{k+x}r .
$$
这里幂作用于整个二项式。这样可以使用任意高次数，却只需清除长度 $k$ 以内的分母。

任取整数 $D\ge1$ 和非零有理多项式
$$
 R(x,y)=\sum_{\substack{a+b\le D\\0\le b<k}}c_{ab}
  B_a(x) B_b(y),\qquad c_{ab}\in\mathbb Z,\quad
 |c_{ab}|\le B_*,\quad R(m,n)=0 .
$$
设 $r_z$ 为 $R$ 与 $F$ 在 $(-i,-j)$ 的交数，若 $R(-i,-j)\ne0$ 则记为零。因 $\deg_y R<k$，两者无公共分量。平面 Bézout 定理给出
$$
 \sum_z r_z\le kD.                                                \tag{2}
$$
我们证明
$$
 \boxed{\log U_z\le \log B_*+O\big(D+k+kr_z\big).}        \tag{3}
$$

### 整系数局部坐标

取 $x=-i+Lu,\ y=-j+Lv$。将 $F$ 乘非零有理常数，得等价方程
$$
 f(u,v)=a_0u\prod_{\ell\ne i}\left(1+\frac{Lu}{\ell-i}\right)
       -b_0v\prod_{\ell\ne j}\left(1+\frac{Lv}{\ell-j}\right)=0 .
$$
这里 $(a_0,b_0)$ 由
$\big((-1)^{i-1} A\binom{k-1}{j-1},(-1)^{j-1}B\binom{k-1}{i-1}\big)$
约去公因子得到，故互素且绝对值均为 $\exp(O(k))$。因 $L\le4^k$，各 $s$ 次齐次部分的系数一范数至多 $\exp(O(ks))$。取
$$
 w=a_0u-b_0v,\qquad t=c_0u+d_0v,\qquad a_0d_0+b_0c_0=1
$$
且 $|c_0|+|d_0|\le\exp(O(k))$。作此整基变换后，$f=w+\sum_{s\ge2}f_s(w,t)$，$f_s$ 齐次，仍有 $\|f_s\|_1\le E^s$，可取 $E=\exp(C k)\ge2$，$C$ 为绝对常数。

在原点沿曲线有唯一整系数形式解 $w=W(t)=O(t^2)$。其系数满足
$$
 |[t^s]W|\le\exp(O(ks)) .
$$
例如以非负系数形式解 $Z=\sum_{h\ge2}E^h(Z+t)^h$ 逐次控制各系数。在 $t_0=1/(16E^2)$ 处从零迭代，若 $0\le Z\le t_0$，下一值至多 $(2Et_0)^2/(1-2Et_0)\le t_0$。每阶系数最终稳定，故系数至多 $t_0^{1-s}$。逆变换所得 $u(t),v(t)$ 均无常数项，满足同样的指数级上界。

### 分块基清掉全部局部分母

对于 $1\le h\le k$，
$$
 \binom{Lu}{h}=\frac{Lu}{h}\prod_{l=1}^{h-1}\left(\frac{Lu}{l}-1\right)
 \in\mathbb Z[u] .
$$
由 Vandermonde 展开，$\binom{k-i+Lu}h$ 也整系数。故
$$
 G(u,v)=R(-i+Lu,-j+Lv)\in\mathbb Z[u,v].
$$
其 $s$ 次齐次部分一范数至多 $B_*\exp(O(D+k+ks))$。为验证此界，先以 $u/L$ 代 $u$、$v/L$ 代 $v$。每个 $\binom{u}h$ 的系数一范数至多 $1$，因为 $u(u-1)\cdots(u-h+1)$ 的范数不超过 $h!$。于是 $\binom{k-i+u}h$ 范数至多 $2^k$。每个基项至多含 $D/k+2$ 个这样的因子，基项数至多 $(D+1)^2$。最后乘回 $L^s$ 即得。

### 大点整除首个非零系数

写
$$
 G(u(t),v(t))=\sum_{h\ge r_z}e_h t^h,\qquad e_{r_z}\in\mathbb Z\setminus\{0\}.
$$
这里恰好以交数为首阶，因为 $f$ 在原点光滑，局部形式参数为 $t$，且两次线性换元均在特征零可逆。由前述系数估计，
$$
 |e_{r_z}|\le B_*\exp(O(D+k+kr_z)).
$$
合成时只需总次至多 $r_z$ 的项，每个单项式至多用 $2^{r_z}$ 个有序正整数分拆。

对每个 $p\mid U_z$，大点的局部坐标 $u=(m+i)/L,\ v=(n+j)/L$ 都在 $p\mathbb Z_p$ 内，最小赋值为 $e=\nu_p(U_z)$。整基变换保持最小赋值。因 $f=0$，$w$ 的赋值至少 $2e$，所以 $\nu_p(t)=e$。又 $w=W(t)$，这是因为级数收敛，且任意两个在 $p\mathbb Z_p$ 内的解之差乘以一个形如 $1+p\alpha$ 的单位为零。因 $R(m,n)=0$，代入除去 $t^{r_z}$ 得 $p^e\mid e_{r_z}$。各素数合并即 $U_z\mid e_{r_z}$，证明 (3)。这个论证保留了小素数在 $L$ 以上的全部指数。

## 2. 在同一个大点选式并合并误差

令 $l=\min(k,D+1)$，$N=l(D+1)-l(l-1)/2$ 为基函数数目。它们因最高次单项式各异而线性独立。在大点各值都是非负整数且不超过 $(2m)^D$。取
$$
 B_*=\left\lceil(2N(2m)^D)^{1/(N-1)}\right\rceil .
$$
系数从 $0,\ldots,B_*$ 中选择，共有 $(B_*+1)^N>NB_*(2m)^D+1$ 种，取同值两式之差即得 §1 所需非零式。对 $D\ge k$ 用 $N=k(D+1)-k(k-1)/2$，对 $D<k$ 用 $N\ge D^2/2+1$，均有
$$
 \log B_*\le \frac{D H}{N-1}+O(1)\le \frac Hk+O(H/D+1).
$$
以下取 $D\ge k$。用 (2)、(3) 求和，得
$$
 \sum_z(\log U_z-H/k)_+
 \ll k^2\big(H/D+D\big).
$$
另一方面各格 $U_z$ 的乘积为 $M_m/L$，故总量至少 $kH-\log((k-1)!\,L)$，负偏差至多比正偏差多 $O(k\log k)$。取
$$
 D=\max\left(k,\left\lceil\sqrt H\right\rceil\right)
$$
得到 (1)。未限制 $D$ 相对 $m$ 的大小，二项式基取值为零也允许。

## 3. 首例的检验范围

设 $\rho=k/\sqrt H$。任意格集 $S$ 的归一质量与 $|S|/k^2$ 相差至多 $O(\rho)$。任意给定 $0<\epsilon\le1$，除 $O(\rho k^2/\epsilon)$ 个格外，
$$
 m^{(1-\epsilon)/k}\le U_z\le m^{(1+\epsilon)/k}.
$$
当 $H/k^2\to\infty$ 时取 $\epsilon=\sqrt\rho$。按格子互素性，还可删去至多 $\pi(k)$ 格，使余格的每个 $U_z>1$ 都只含大于 $k$ 的素数。对[三行恢复](erdos677-mirror.md) §2 中的镜像量，$U_z U_{\bar z}$ 的对数除以 $2$ 后仍满足 (1)，由三角不等式及镜像是置换即得。因而对真实碰撞可以直接用三行给出的镜像值检验全表偏差。

**任意子集上的单侧加强。** 对非空格集 $S$，不要求 $H\ge k^2$，由 (2)、(3) 得
$$
 \sum_{z\in S}(\log U_z-H/k)_+\ll |S|H/D+k|S|+k^2 D .
$$
其中 $k|S|$ 一项在 $D<k$ 时尤其重要，单个一次基在网格上的值也可能有 $k-1$。若 $|S|>H$，直接用全表总量 $\sum_z\log U_z\le k\log(2m)\ll k\sqrt{|S|H}$。否则 $k|S|\le k\sqrt{|S|H}$，当 $|S|H\ge k^2$ 时取 $D=\lceil\sqrt{|S|H}/k\rceil$，否则直接用 $U_z\le 2m$。统一得到
$$
 \boxed{\sum_{z\in S}(\log U_z-H/k)_+\ll k\sqrt{|S|H}.}           \tag{4}
$$
因此偏差超过 $\lambda>0$ 的正偏差格至多 $O(k^2H/\lambda^2)$ 个。若 $H/k^2\to\infty$，则对任意固定 $\epsilon>0$，$U_z>m^\epsilon$ 的格子最终一个也没有。若 $H/k^4\to\infty$，则**所有格**同时满足 $U_z\le m^{(1+o(1))/k}$，这里使用 (4) 的单点情形。这是上侧界，不保证每一格有相同强度的下侧界。

以上仅是必要条件。尤其 $\rho$ 不小时 (1) 未给出有力的密度排除，也不能从总体偏差小断言每一格接近平均。尚未证明三行候选一定违反这些条件，[JetBox](../LeanSmallProblems/Erdos677/JetBox.lean) 已核验分块基、插值与系数盒界，[首项整除](erdos677-first-coefficient.md)另给出有限代数证明及 Lean 对应。解析估计和交数输入未形式化。
