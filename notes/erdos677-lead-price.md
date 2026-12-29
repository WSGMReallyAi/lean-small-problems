# Erdős 677 · 一个过点式能同时实现哪些首项

2026-12-29。接[局部交数与联合余数](erdos677-jet-obstruction.md) §8 给出的构造问题。与[只用大素数的判据](erdos677-rough-test.md)合读。这里不预设两段相等，也不预设一侧整除另一侧。

## 1　几种不同的最小值

沿用 $k\ge2,\ 0\le x,\ x+k\le y$，$P(X)=\prod_{i=1}^k(X+i)$，$M_x=\operatorname{lcm}_{i=1}^k(x+i)$，$L_b=\operatorname{lcm}(1,\ldots,b), L=L_k$，$f_x=P(x)/M_x$，$G=\gcd(M_x,M_y)$，$U=M_y/G,V=M_x/G,\Delta=|U-V|$。格子 $z=(i,j)$ 上用
$$
 n=x+i,\quad m=y+j,\quad g=\gcd(n,m),\quad W=W_z=g/\gcd(g,L),\quad\Omega=G/L=\prod_z W_z.
$$
网格的行放早端。$W_z$ 两两互素。全表大小 $\mathcal S$ 指 $P(y)\le(k-1)!G$。

| 要求 | 能达到的结果 |
| --- | --- |
| 任意阶数，各格用同一过点式，允许足够次数 | §2 给出每个整数首项的充要条件和显式共同次数界 |
| 各格单独用有限次数盒，指定第一阶 | §3 精确得到最小正值。第二变量少一度，全表至多多出一个素数 |
| 同一个有限次数盒内，任意选格同时取零 | §4 给出全部首阶余数的联合像。整行取零和只缺一个位置有本质区别 |
| 两式覆盖全表，剥去所有小素数幂 | [另一篇](erdos677-rough-test.md)给出最小共同次数上限和实数大小障碍 |

这里的“首项”指沿乘积曲线的形式分支展开，按指定阶读出一个整数，同时要求之前的系数均为零。允许指定值本身为零。最小正值的讨论另要求该项非零。整系数条件放在每个格子经 $L$ 平移缩放后的二元展开上。允许原多项式有有理系数；所有存在性构造甚至可取在整数点取整数值的式子。全篇不对其他系数施加绝对值上限。

## 2　任意指定各格阶数与整数首项

### 2.1　统一坐标

取 $X=-i+Lu,\ Y=-j+Lv$。记
$$
 T_i=\prod_{\ell\ne i}(\ell-i),\quad
 \psi_i(u)=u\prod_{\ell\ne i}(1+Lu/(\ell-i)),\qquad
 \frac ab=\frac{f_yT_i}{f_xT_j}
$$
其中 $a,b$ 互素且 $b>0$。曲线 $f_xP(Y)-f_yP(X)=0$ 在此格约成
$$
 F=b\psi_j(v)-a\psi_i(u)=w+O(2),\quad w=bv-au,\quad t=cu+dv,\quad bc+ad=1 .
$$
这是整可逆坐标。形式解 $F=0$ 上有 $u=bt+O(t^2),v=at+O(t^2)$。实际点记作 $u_*=n/L,\ v_*=m/L$，它未必在曲线上。

当 $p\mid W$，置 $\alpha=\nu_p L,e=\nu_p W$。由[旧推导 §2](erdos677-jet-obstruction.md) 或直接按层计数，
$$
 \min(\nu_p u_*,\nu_p v_*)=e,\qquad
 \nu_p(F_*)=e+\nu_p\Delta,\qquad p\nmid ab. \tag{1}
$$
$\nu_p(0)=+\infty$。确切地，$\nu_p(f_x)=\nu_p(T_i)$，另一端同理，且 $\nu_p G=\alpha+e$。用 $F_*=b f_y(M_y-M_x)/(LT_j)$ 即得 (1)。若 $\nu_p(F_*)>e$，由 $w_*\equiv F_*\bmod p^{2e}$ 和可逆性有 $\nu_p t_*=e$。

### 2.2　整数像定理

置
$$
 H_r(W)=\gcd(W^r,W\Delta),\qquad d_r(W)=H_{r+1}(W)/H_r(W).
$$

**定理 A。** 任意非空格集 $S$，任意 $r_z\ge0,A_z\in\mathbb Z$（阶数为整数）。存在同一个过点式 $R(x,y)=0$，对每个 $z\in S$ 沿分支均有 $R=A_z t^{r_z}+O(t^{r_z+1})$，当且仅当
$$
 d_{r_z}(W_z)\mid A_z\quad(z\in S). \tag{2}
$$
可取总次数至多 $(3k-2)(1+\max r_z)$。空集取零式即可。

**必要性。** 固定一格，截断至总次数 $r$。形式变换 $(w,t)\mapsto(F,t)$ 一次部分为恒等，逐阶逆变换仍为整系数，故
$$
 R=A t^r+F B+O((u,v)^{r+1})
$$
其中 $B$ 可取整系数截断式。在实际点，误差赋值至少 $(r+1)e$。若 $\nu_p F_*>e$，利用 $\nu_p t_*=e$ 可得 $\nu_p(W^r A)\ge\min((r+1)e,e+\nu_p\Delta)$。若 $\nu_p F_*=e$，则 $r\ge1$ 时右侧仅为 $e$，$r=0$ 时直接取常数项。合并为 $H_{r+1}(W)\mid W^r A$。又 $\gcd(W^r,H_{r+1})=H_r$，约分即 (2)。

**先构造一个格。** 用 $\binom{X+i}h,\binom{Y+j}h$，$1\le h\le k$，及其整系数多项式。由 Vandermonde 展开和
$$
 \binom{Lu}h=\frac{Lu}{h}\prod_{\ell=1}^{h-1}\left(\frac{Lu}{\ell}-1\right)
$$
知它们在所有格子局部整系数。一次系数 $C_h=(-1)^{h-1}L/h$ 的 gcd 是一。分别线性组合，得到 $u+O(u^2),v+O(v^2)$ 的提升。按总次数逐次扣除误差，任意整系数的 $r$ 阶二元截断都能提升为次数至多 $kr$ 的式子。令 $T$ 为 $t$ 的一次提升，$F_0$ 为 $F$ 的 $r$ 阶提升。$r=0$ 可取 $F_0=0$。

由 [JetExact 的 choose_iff](erdos677-first-coefficient.md) 对两坐标取 gcd，另得一个次数至多 $k$、本格常数项为零的式子 $D$，满足 $D(x,y)=W$。对每个 $p\mid W$，$F_0(x,y)\equiv F_*\bmod p^{(r+1)e}$，故
$$
 \gcd(F_0(x,y),D(x,y)^{r+1})=H_{r+1}(W).
$$
又 $W\mid T(x,y)$。由 (2) 知上式右边整除 $A T(x,y)^r$。从 $AT^r$ 减去 $F_0,D^{r+1}$ 的某个整数线性组合，即在实际点精确取零，又不改变分支的 $r$ 阶截断。所得 $R_z$ 次数至多 $k(r+1)$。

**合并成同一个式子。** 取基函数
$$
 \ell_i(X)=\binom{-X-1}{i-1}\binom{X+k}{k-i},\quad h_z=\ell_i(X)\ell_j(Y).
$$
它们在每格局部整系数。$h_z$ 在本格为一，在其他格为零。置 $D_0=1+\max r_z$，取 $\sum_{z\in S}h_z^{D_0}R_z$。每项仍过点，本格的指定首项不变，其他格的项在所需截断中消失。次数界随之得到。这个合并对属于同一个理想的辅助式普遍成立，因而也适用于必须同时经过多个实际点的约束。多点时单格的式 (2) 没有在这里证明。

### 2.3　能否靠提高阶数获得矛盾

最小非零首项绝对值的联合乘积恰为 $\prod_z d_{r_z}(W_z)$，且
$$
 d_0(W)=W,\qquad d_{r+1}(W)=\gcd\!\left(W,\frac{\Delta}{\gcd(W^r,\Delta)}\right),
 \qquad \prod_{j<r}d_j(W)=H_r(W).
$$
全表同阶时，$\prod_z d_r(W_z)=d_r(\Omega)$。逐素数即知 $d_r(W)=W\iff W^r\mid\Delta$。若 $\Delta>0$，从 $r=2+\lfloor\log_2\Delta\rfloor$ 起 $d_r(W)=1$。若 $\Delta=0$，全部阶数均为 $W$。这是过点**整数首项**的精确代价，强于只知道全部首项的共同因子，也区别于在实际点附近检查分支级数的后续系数。

在 $\mathcal S$ 下，$U,V\le L/k$，且 $\Omega\ge L$。后一条对 $k\ge4$ 见[停止判据 §5](erdos677-jet-obstruction.md)，$k=2,3$ 由 $L^2\le k\binom{2k}k\le G$。因此每个 $r\ge1$ 和 $1\le u\le k$ 都有
$$
 u\, d_r(\Omega)<\Omega\quad\Longleftrightarrow\quad M_x\ne M_y. \tag{3}
$$
不等时 $d_r(\Omega)\mid\Delta$ 且 $k\Delta<L$。相等时恰付出 $\Omega$。同式共用、不同格选不同次数和提高阶数都没有自动解决严格不等式的存在性。

## 3　单格第一阶已经可以在小次数盒中达到

限制为在整数点取整数值的有理多项式，$\deg_X\le k,\ \deg_Y\le K$，$K=k$ 或 $k-1$。等价地，取平移二项式乘积的整线性组合，反向由依次作有限差分得到。这一节每次只对一个格子要求 $R(-i,-j)=R(x,y)=0$。

**定理 B。** 可达的一阶整数系数恰为
$$
 \rho_z\gcd(W_z,\Delta)\,\mathbb Z. \tag{4}
$$
$\rho_z=1$，唯一的例外是 $K=k-1$，$k=p^\alpha$ 为素数幂，且 $k\mid n,k\mid m,\nu_p n\le\nu_p m$，这时 $\rho_z=p$。全表至多一个这样的格子。故各格可分开用式子时，所有最小正值的乘积是 $u\gcd(\Omega,\Delta)$，$1\le u\le k$。(3) 仍然适用。

**证明。** 去掉常数列。写 $N_h=\binom nh,\ M_l=\binom ml$，$1\le h\le k,\ 1\le l\le K$。实际取值与分支首阶组成的各列为
$$
 (N_h,bC_h),\quad(M_l,aC_l),\quad(N_h M_l,0).
$$
由 choose_iff，第一行 gcd 是 $Q_0=\gcd(n/\gcd(n,L),m/\gcd(m,L_K))$。将该行除以 $Q_0$ 后，第二行在第一行整数核上的像由全部二阶子式生成。事实上各子式由两列作消去达到。反向取第一行读数为一的整组合，与任一核向量配对，所得行列式即其第二读数。

固定素数 $p$，本节重记 $\alpha=\nu_p L,\ \beta=\nu_p L_K,\ t=\alpha-\beta\in\{0,1\},\ u=\nu_p n-\alpha,\ v=\nu_p m-\alpha$。若 $u<0$ 或 $v<0$，相应轴上取指标 $p^{\nu_p n}$ 或 $p^{\nu_p m}$，得到实际值为单位且导数被 $p$ 整除的一列。另一列可取导数单位，因为 $\gcd(a,b)=1$ 且当 $t=0$ 时两轴均有 $C_h$ 为单位。若 $t=1$ 则 $k=p^\alpha$，每一层 $p^d\le k$ 的命中数固定，每个 $T_i$ 也有相同的 $p$ 指数，故 $a,b$ 均为单位，取 $X$ 轴指标 $k$ 即可。此时无额外代价。

以下 $u,v\ge0$。有 $\nu_p f_x=\nu_p T_i$，即使 $u=0$ 也成立。对每个 $p^d\le k$，$n$ 命中，扣掉一次后恰余满足 $p^d\mid\ell-i$ 的其他下标数；更高层没有损耗。另一端同理，故 $a,b$ 均为单位。置 $e=\min(u,v)$，$q=\nu_p Q_0=\min(u,v+t)$。两列 $N_{p^\alpha},M_{p^\beta}$ 的赋值为 $u,v+t$，由乘积展开即知。一般有
$$
 N_h\equiv C_h n/L\bmod p^{2u+t},\qquad
 M_l\equiv C_l m/L\bmod p^{2v+t}.
$$
当 $t=1$，乘积中的所有分母 $\ell<h\le k=p^\alpha$ 少一层 $p$，故二次以上各项都多出一层。所有 $Y$ 导数系数也被 $p^t$ 整除。

若 $u\ne v$，上述特选两列之子式两项赋值不同，除去 $Q_0$ 后赋值恰为 $t+e-q$。此数仅在 $t=1,u<v$ 时为一，其他时候为零。需要下界一时，同轴 $X$ 子式一次项相消，原子式被 $p^{2u+1}$ 整除，涉及 $Y$ 或乘积列的原子式至少含 $p^{u+1}$。而 $e>0,u\ne v$ 时 $\nu_p\Delta=0$，与 (4) 一致。

若 $u=v=e$，所有未约分子式至少含 $p^{e+t+\min(e,\nu_p\Delta)}$。同轴及含乘积列的子式直接由展开得 $2e+t$ 层。异轴的主项是 $C_h C_l(a n-b m)/L$，余项至少 $2e+t$ 层，且
$$
 \min(e,\nu_p((a n-b m)/g))=\min(e,\nu_p\Delta)
$$
由 (1) 取线性部分得到，$e=0$ 时平凡。若 $\nu_p\Delta<e$，特选两列达到下界。否则用特选两列的乘积列和导数为单位的 $X$ 列，恰取 $2e+t$ 层。最后扣去 $q=e$ 层即为 (4)。这样连 $p\nmid W_z$ 的额外代价也一并核对了。

## 4　任意删格下的联合余数像

现在必须用同一条多项式。允许 $\deg_X\le K_X,\deg_Y\le K_Y$，两上限各自取 $k-1$ 或 $k$，仍在整数点取整数值。固定任意 $S\subseteq[k]^2$，要求 $R(x,y)=0$ 且 $R(-i,-j)=0$ 对所有 $z\in S$ 成立。只问各格一阶系数 $A_z$ 模 $W_z$ 的联合像，不把有限模数当成绝对值上界。

对 $z=(i,j)\in S$ 记 $n'=n/g,\ m'=m/g$。定义两个非负整数
$$
 d_X=\gcd\left(\{L\ell'_h(-i):(h,j)\notin S\}
 \cup\{LT_i/k!\ \text{若 } K_X=k\}\right),
$$
$$
 d_Y=\gcd\left(\{L\ell'_l(-j):(i,l)\notin S\}
 \cup\{LT_j/k!\ \text{若 } K_Y=k\}\right).
$$
空集 gcd 约定为零。对 $h\ne i$，$L\ell'_h(-i)=LT_i/((h-i)T_h)$。基函数的局部整系数保证这些读数均为整数。令
$$
 B_z=\operatorname{lcm}\left(\frac{d_X}{\gcd(d_X,m')},\frac{d_Y}{\gcd(d_Y,n')}\right).
$$

**定理 C。** 整张表指定余数 $\bar A_z\bmod W_z$ 可同时实现，当且仅当
$$
 \boxed{\gcd(W_z,B_z\Delta)\mid\bar A_z\quad (z\in S).} \tag{5}
$$
某一轴没有自由读数时 $B_z=0$，此格全部首阶余数只能为零。对 $p>k$，任一可用的轴向生成元都是 $p$ 进单位。故在 $(k-1,k-1)$ 盒内，一个格子要保留大素数的全部本原精度，只需在本行、本列各留一个自由位置。没有这样的位置时，即使 $\Delta\ne0$，对应格的一阶整除检验也自动通过。若 $W_z\mid\Delta$，两种方案在该格原本都只能读出零。

**证明。** 各轴取 $\ell_1,\ldots,\ell_k$，若上限为 $k$ 加上 $B(X)=\binom{X+k}k$，另一轴类似。这是整值多项式格的整基。低于 $k$ 次时在连续的 $k$ 个整数点上插值即可，等于 $k$ 次时先按第 $k$ 次差分扣掉顶项。作张量积后恰去掉 $S$ 对应的基函数，其他系数完全自由。

固定 $p^e\parallel W_z$。在 $\mathbb Z_{(p)}$ 内工作。每个自由基函数在指定格恰属三类：仅 $X$ 因子消失、仅 $Y$ 因子消失、两者均消失。第一类的实际值精确等于
$$
 (n/L)\,\delta_X\,\eta,\qquad \eta\equiv1\bmod p^e,
$$
其中 $\delta_X$ 是该基函数的缩放 $X$ 偏导。因为去掉单根因子后，实际值与格点值的各因子之比形如 $1+n/(h-i)$ 或 $1+m/(l-j)$，分母均整除 $L$。另一轴同理。第三类的实际值属于 $(n/L)(m/L)\mathbb Z_{(p)}$，一阶读数为零。除去 $g/L$，利用 $(g/L)/W_z$ 为单位，实际过点方程和一阶余数因而可写成
$$
 n'X'+m'Y'+W_z n'm' Z=0,\qquad A_z\equiv bX'+aY'\pmod {p^e}. \tag{6}
$$
其中 $X'\in d_X\mathbb Z_{(p)},Y'\in d_Y\mathbb Z_{(p)}$。仅用前两类时，两个理想可独立取遍且 $Z=0$。

由互素性可写 $X'=m'q,\ Y'=-n'(q+W_z Z)$。于是 $q$ 与 $q+W_z Z$ 分别落在定义 $B_z$ 的两个理想里。局部两理想按包含排序，取更小理想中的那个代表，就得到 $q$ 模 $p^e$ 有一个属于 $B_z\mathbb Z_{(p)}$ 的代表。反过来任取 $q$ 属于此最小公倍数理想，用 $Z=0$ 即可。故模 $p^e$ 的像由 $(bm'-an')B_z$ 生成。用 §3 的线性部分等式即可换成 $\Delta B_z$。

最后，局部见证只需有限个有理系数。乘上分母的公共倍数再乘其模 $p^e$ 的逆元，得到整数系数向量，精确保留过点和全部指定格的消失。不同格的 $W_z$ 两两互素，以整数线性组合按中国剩余定理拼接所有见证。由此同一条式子实现全部余数，包括各格不同素数对应的选择。没有声称同一条小次数式子能把每个绝对值也同时降到逐格最小。

## 5　对原题的意义

本节比较三个留存信息的层次。不限次数时，同一式的整数首项可以逐格拼接。小次数时，单格最小值与全表同时可行已有差别。任意删格时，这种差别在一阶余数上由两个方向的自由位置和导数 gcd 完全决定。旧的[整行消失阶刚性](../LeanSmallProblems/Erdos677/ContactBarrier.lean)说明了整行退化，(5) 还给出部分行列的精确损失。只保留大素数时，可以用两个互补的格集绕开整行障碍，参见[最优的两式构造](erdos677-rough-test.md) §3。

原题需要证明所有满足 $\mathcal S$ 的分离区间中，必有一格失败。若只优化上述整除读数，定理 A、B、C 和大素数判据都不会保证这个失败事件。与上轮相比，这次有了对全部输入的可达性结果和清晰的停止线，没有用更多局部必要条件缩小真实反例范围。改变方向时，应保留[补集比的符号与大小](erdos677-rough-test.md) §4，或直接寻找不依赖 $\Delta$ 的全局障碍。不能将各格能够单独实现的绝对值当成一次共同实现的结果。

## 6　核验边界

* [LeadPrice](../LeanSmallProblems/Erdos677/LeadPrice.lean) 验证 $H_r,d_r$ 的整数消去、各阶相消、任意有限格集首阶和全表同阶乘积。[LeadStop](../LeanSmallProblems/Erdos677/LeadStop.lean) 验证 (3)，其中 uniform 对 $y<7k$ 保留两处 $L_b^2\le8^b$ 的显式前提。
* [LeadLift](../LeanSmallProblems/Erdos677/LeadLift.lean) 和 [LeadGluing](../LeanSmallProblems/Erdos677/LeadGluing.lean) 在给定分支和取值环同态后，验证实际过点修正与同一理想中任意有限多个首项的拼接。[LeadProjection](../LeanSmallProblems/Erdos677/LeadProjection.lean) 验证本原行的全部二阶子式恰生成可达读数，包括整数实现。[LeadMask](../LeanSmallProblems/Erdos677/LeadMask.lean) 验证 (6) 整数模型的消去与实现。曲线具体坐标、二项式截断的构造、各素数的赋值比较、局部化和最后的具体拼接均为纸笔推导。
* 另四份模块的范围见[大素数判据 §5](erdos677-rough-test.md)和[二倍带 §4](erdos677-double-band.md)。三个专题合计十个模块，均由 [All](../LeanSmallProblems/Erdos677/All.lean) 导入。独立运行 `lake build LeanSmallProblems.Erdos677.All` 通过。逐条比对 68 条新增引理和定理的 `#print axioms` 输出，依赖仅涉及 propext、Classical.choice、Quot.sound。Lean MCP 通过 lmcp 调用 `lean_diagnostic_messages`，最终五批共 15 条响应，含五次总入口，均完整、无超时、无诊断项。客户端在各批返回后清理事件循环时另报 `Event loop is closed`。原题文件第 64 行的开放声明仍在，新增证明没有使用它。没有运行候选枚举。
