# Erdős 677 的整块单位与剩余类的逐位提升

接[短余数第 6 节](erdos677-short-scale.md)。本文为纸笔推导，未作 Lean 核验。取奇素数 $\lambda$，$k=Q=\lambda^e$，$e\ge1$，$m\ge n+k$，$n\ge0$。设

$$
 P_x=\prod_{i=1}^Q(x+i),\quad M_x=\operatorname{lcm}_{1\le i\le Q}(x+i),
 \quad A:B=(P_n/M_n):(P_m/M_m),\quad
 pg=2m+Q+1,\quad qg=2n+Q+1.
$$

两比约分，$A<B$，$\lambda\nmid pqAB$。记 $\nu=\nu_\lambda$，$\rho=p/q$。下文同余在 $\mathbb Z_{(\lambda)}$ 中计算。碰撞要求 $AP_m=BP_n$。相对精度 $j$ 指 $\nu(AP_m/(BP_n)-1)\ge j$。

## 1. 任意精度只需保留若干层

置 $r_x=x\bmod Q$，$H_x=\lfloor x/Q\rfloor+1$，$R=(Q-1)/2$，$\delta_x=r_x-R$。以区间中唯一的 $Q$ 倍数 $QH_x$ 为界，按非零余数 $i$ 排列其余因子，得到

$$
 \frac{P_x}{Q!}=H_x E_{r_x}(H_x),\qquad
 E_r(Y)=\prod_{i=1}^r(1+QY/i)
        \prod_{i=r+1}^{Q-1}(1+Q(Y-1)/i).
$$

模 $\lambda^b$ 逐系数约化时只保留 $\nu(i)>e-b$ 的项。因而 $1\le b\le e+1$ 时只需用 $\lambda^{b-1}$ 替换 $Q$，以 $\lfloor r/\lambda^{e-b+1}\rfloor$ 替换 $r$。在任何精度下，若 $\nu(H_m)=\nu(H_n)=h$，要检验相对精度 $j$，可先将两侧的 $H_x$ 同除以 $\lambda^h$，再将 $E$ 算到模 $\lambda^j$。若两赋值不同，最小公倍数的 $\lambda$ 指数已不同。

记 $u_r=\lfloor r/\lambda^{e-1}\rfloor$，$w_r$ 为下一位，$e=1$ 时取 $w_r=0$。设

$$
 h_d=\sum_{i=1}^d1/i,\quad v_r=\sum_{i=1}^{u_r}1/i^2,\quad
 b_r=h_{w_r}+(h_{u_r}^2+v_r)/2.
$$

则逐系数有

$$
 \begin{aligned}
 E_r(Y)&\equiv1+\lambda h_{u_r} &&\pmod{\lambda^2},\\
 E_r(Y)&\equiv1+\lambda h_{u_r}+\lambda^2(b_r-v_rY)
    &&\pmod{\lambda^3}\qquad(\lambda\ge5).
 \end{aligned}                                                     \tag{1}
$$

先看 $E_0$。最高层 $\nu(i)=e-1$ 的倒数和在约去 $\lambda^{e-1}$ 后模 $\lambda$ 为零。若 $\lambda\ge5$，此层倒数平方和模 $\lambda$ 也为零，因乘以 $2$ 置换非零剩余类。将 $j,\lambda-j$ 配对可得倒数和模 $\lambda^2$ 为零，故二次项和一次项都消失到所需精度。下一层约掉 $\lambda^{e-2}$ 后的倒数和模 $\lambda$ 为零。于是 $E_0\equiv1$。再看 $E_r/E_0$，前缀中最高层的每个因子展开为 $1+\lambda/j-\lambda^2(Y-1)/j^2$，下一层的部分和只贡献 $\lambda^2 h_{w_r}$。相乘即得 (1)，对 $\lambda=3$ 只取一次项。

## 2. 一个余数对的全部提升

设 $A\rho\equiv B\bmod\lambda$，固定 $s=\delta_m,t=\delta_n$，满足前篇的首位限制 $s\equiv \rho t\bmod\lambda Q$。写

$$
 C=(\rho t-s)/Q,\qquad H=H_n,\qquad H_m=\rho H+C.
$$

对下标 $m,n$ 简写 $E_m=E_{r_m}$，$h_m=h_{u_{r_m}}$，$b_m=b_{r_m}$，$v_m=v_{r_m}$ 等。固定方向与余数后，唯一待定变量是 $H$。定义

$$
 F(H)=A(\rho H+C)E_m(\rho H+C)-BH E_n(H),\qquad
 D=(A\rho-B)/\lambda+B(h_m-h_n).
$$

由 (1)，$F/\lambda$ 的系数全在 $\mathbb Z_{(\lambda)}$，且

$$
 \boxed{F(H)/\lambda\equiv AC/\lambda+D H\pmod\lambda.}            \tag{2}
$$

* 若 $D\equiv0$ 且 $\nu(C)=1$，该余数对在所有高度都失败。
* 若 $D$ 为单位，则任意不同的 $H,H'$ 都有
  $\nu(F(H)-F(H'))=1+\nu(H-H')$，因为差商除以 $\lambda$ 后模 $\lambda$ 等于 $D$。对每个 $b\ge1$，$F(H)\equiv0\bmod\lambda^{b+1}$ 恰给一个类 $H_b\bmod\lambda^b$。首位由 (2) 确定，每次增加 $\lambda^b z$ 时，$F/\lambda$ 的增量模 $\lambda^{b+1}$ 为 $\lambda^b D z$，故逐位唯一。
* 在单位情形，若 $C=0$，比较 $H$ 与 $0$ 即知每个实际正 $H$ 的相对精度恰为一位，不能碰撞。若 $C\ne0$，极限根的赋值为 $h=\nu(C)-1$，因为 $F(0)=AC E_m(C)$。对 $b>h$，上述整类都有 $\nu(H)=\nu(\rho H+C)=h$，通过相对精度 $b+1-h$。这是单素数处任意高精度都可能相容的原因。

若 $D\equiv0$ 且 $\nu(C)\ge2$，在 $\lambda\ge5$ 时再取一位得到

$$
 \frac{F(H)}{\lambda^2}\equiv
 \frac{AC}{\lambda^2}+
 \left(\frac{A\rho-B+\lambda(A\rho h_m-Bh_n)}{\lambda^2}
                  +B(b_m-b_n)\right) H+B(v_n-\rho v_m)H^2
 \pmod\lambda.
$$

故真二次且判别式为非平方时也可整类排除。若有单根，则从该根继续逐位唯一提升。

**确有真实余数在第二位被排除。** 取 $\lambda\ge5,\ e\ge4,\ A=1,\ B=2$，$t=1,\ s=2+\lambda^2$，指定 $\rho\equiv s+\lambda Q\bmod\lambda^2 Q$。两余数都小于 $Q/(2\lambda)$，故 $r_m,r_n$ 最高位同为 $(\lambda-1)/2$。于是 $D\equiv0$，$\nu(C)=1$。沿用前篇第 6.3 节构造，将其中选取方向及 $q$ 的模数从 $\lambda Q$ 提到 $\lambda^2Q$，中国剩余定理仍适用，因为 $\rho-1$ 是单位。所得真实区间有上述余数、真实系数 $1:2$ 和 $H_m\equiv2,\ H_n\equiv1\bmod\lambda$。它们通过首位与该素数的最小公倍数指数检验，同一方向上具有该余数对的所有尺度都被 (2) 排除。此处不排除其他余数对。

**与共同尺度合并。** 若 $a=\nu(t)<e$，每个 $H_b$ 给出

$$
 g\equiv\kappa_b=2q^{-1}(t+QH_b)\pmod{\lambda^{e+b}}.
$$

有[整除上界](erdos677-joint-pin.md) $g\mid G$ 时，互补平方 $x=(G/g)^2$ 满足

$$
 x\equiv(G/\lambda^a)^2(\kappa_b/\lambda^a)^{-2}
                       \pmod{\lambda^{e+b-a}}.                     \tag{3}
$$

由 $E_{Q-1-r}(-Y)=E_r(Y)$，余数同时取反会把 $H_b,\kappa_b$ 也取反，给出相同的 (3)。若 $0<x\le U<\lambda^{e+b-a}$，这一对正反分支合计至多剩一个整数，再验平方与整除。这个结论保留了方向的高位。若只固定 $\rho\bmod\lambda Q$，后续的 $H_b$ 可随方向变化。

## 3. 素数长度的 $1:2$ 方向中几乎所有存活类都能无限提升

取 $e=1,\lambda\ge5,\ A=1,\ B=2$。按前篇第 6.1 节，通过首位检验的非平凡提升与 $\lambda/4<t<\lambda/2$ 中的整数一一对应，$s=2t-\lambda$，$\rho\equiv2-\lambda/t\bmod\lambda^2$。此时 $C\ne0$，且

$$
 D_t\equiv-1/t+2(h_{R+2t-\lambda}-h_{R+t})\pmod\lambda.
$$

在 $N=\lfloor(\lambda+1)/4\rfloor$ 个 $t$ 中，**至多 $O(N^{2/3})$ 个有 $D_t=0$ 于 $\mathbb F_\lambda$**。事实上，若 $t,t+j$ 都在区间内，$j>0$，则

$$
 D_{t+j}-D_t=
 \frac1t-\frac1{t+j}
 +2\sum_{i=1}^{2j}\frac1{2t-1/2+i}
 -2\sum_{i=1}^{j}\frac1{t-1/2+i}\quad\text{于 }\mathbb F_\lambda.
$$

所有实际分母非零。作为 $t$ 的有理函数，它在零有单极点，因 $4j<\lambda$，其余项在零均正则。通分后分子次数至多 $3j+1$，所以间距为 $j$ 的双零点对至多 $3j+1$ 个。按顺序看相邻零点，间距超过 $J$ 的至多 $N/J$ 对，其余至多 $\sum_{j=1}^J(3j+1)$ 对。取 $J=\lceil N^{1/3}\rceil$ 即得。

因此，对除上述可能例外之外的每个存活类，**固定任一实现它的正方向 $p/q$**，第 2 节给出任意精度的唯一局部提升。若该方向在某个偶尺度 $g_0$ 实现过真实系数 $1:2$，还能在每一有限精度下保持真实系数。把 $g$ 限在 $g_0\bmod 2\operatorname{lcm}(1,\ldots,\lambda-1)$，与所需的 $\lambda$ 幂同余合并，取足够大的正代表。所有小于 $\lambda$ 的素数幂命中数不变，更高层不贡献周期损耗。前篇第 6.3 节保证每类至少有这样的方向。这里尺度可随精度变化，未要求 $g\mid G$，也未保证其余素数的最小公倍数指数相同。

**同一计数覆盖每个素数幂的倒数第二层。** 对 $e\ge1$，改取 $\nu(g)=e-1$，两余数变成 $\lambda^{e-1}s,\lambda^{e-1}t$。$R=\lambda^{e-1}(\lambda-1)/2+(\lambda^{e-1}-1)/2$，故两个最高位不变，$C=(\rho t-s)/\lambda$ 也不变。于是 $D_t$ 和例外数界完全相同，不受方向高位影响。这里的每个存活方向类均指模 $\lambda^2$ 的类，每类都有真实实现。具体地，在前篇第 6.3 节的构造中先指定模 $\lambda^2$ 的方向，选取参数时把 $\lambda Q$ 换成 $\lambda^2$，把 $t+Q$ 换成 $t+\lambda$。参数选好后将该节的尺度乘以 $\lambda^{e-1}$，使 $qg/2\equiv\lambda^{e-1}t+Q\bmod\lambda Q$。最高二进制层上乘以奇数不改变原来两个中心模最大二幂的值，其他层的周期损耗差仍为零。对固定的实现方向，再任意提升时只须保留 $g$ 模 $2L/\lambda^{e-1}$ 的类，其中 $L=\operatorname{lcm}(1,\ldots,Q-1)$。各 $\lambda$ 幂层的命中数差恒为零或不贡献损耗。

若允许改变方向的高位，则对任意 $e\ge1$，前篇第 6.3 节中每个实现的单位余数对都可保持原 $g,q$ 通过任意多位。取该节的 $W=L/L_*$，将 $p$ 增加 $2QWq\lambda z$。新方向仍约分，$m$ 的增量为 $QWqg\lambda z$，是 $L$ 的倍数，故保留真实系数。$H_m$ 增加 $Wqg\lambda z$，其步长恰有一个 $\lambda$ 因子，而 $Y E_m(Y)$ 的导数模 $\lambda$ 恒为 $1$，故每一下一位均可唯一指定。该结论固定的是方向模 $\lambda Q$ 的类。

## 4. 两个余数重合时的精确误差和任意迟的失败

令 $\sigma=\pm1$，$f=\nu(p-\sigma q)$，$c=\nu(B-\sigma A)$，$a=\nu(g)$。若 $a+f\ge e$，中心式给出 $\delta_m=\sigma\delta_n$ 与

$$
 \nu(H_m-\sigma H_n)=a+f-e.
$$

由反射恒等式和 (1)，$E_m(H_m)=E_n(\sigma H_m)$，而 $E_n(Y)-E_n(Y')$ 被 $\lambda^2(Y-Y')$ 整除。故

$$
 \boxed{\nu(P_m/P_n-\sigma)=a+f-e-\nu(H_n).}                       \tag{4}
$$

确实，$H_m E_n(\sigma H_m)-\sigma H_n E_n(H_n)$ 先提出 $H_m-\sigma H_n$ 后剩余因子模 $\lambda$ 为 $1$。式 (4) 不假设碰撞，可直接计算误差。碰撞时右侧必须等于 $c$，与[正反窗口进位](erdos677-mod-join.md)的约束一致。

特别地 $f\ge e$ 时，$a<e$ 必须有 $c<f$。若 $a\ge e$，则 $\delta_m=\delta_n=0$，$H_m=\rho H_n$，$\nu(H_n)=a-e$，此时 (4) 要求 $c=f$。还能得出

$$
 \nu(Ap-Bq)\ \ge\ f+2(a-e)+
 \begin{cases}3&\lambda\ge5,\\2&\lambda=3.\end{cases}             \tag{5}
$$

因为 $E_R$ 是偶多项式，其非常数系数由 (1) 都被 $\lambda^2$ 整除，$\lambda\ge5$ 时由半段倒数平方和模 $\lambda$ 为零进一步被 $\lambda^3$ 整除。代入 $A\rho E_R(\rho H_n)=BE_R(H_n)$，提取 $(\rho^2-1)H_n^2$ 即得。高层也可与[中心幂的配对展开](erdos677-central-powers.md)对照。

于是 $f\ge e,\ c>f$ 排除全部尺度，$f\ge e,\ c=f$ 时可用 (5) 继续检验。下面给出真实区间族，说明前一种排除可发生在任意晚的相对位数。

给定 $j\ge1$，取 $\lambda\ge5$，使 $\Sigma=\{\ell\text{ 素数}: Q/2<\ell<Q,\ \ell\ne\lambda\}$ 满足

$$
 2^{|\Sigma|}>\lambda^{e+j+1}.
$$

固定 $\lambda,j$ 让 $e$ 充分大即可，这直接来自素数定理。比较 $\Sigma$ 的各子集乘积模 $\lambda^{e+j+1}$，得两个不同的同余乘积。约去公共因子后记为 $A<B$，仍有 $c=\nu(B-A)\ge e+j+1$。

取 $L=\operatorname{lcm}(1,\ldots,Q-1)$，$L_*=\operatorname{lcm}(2,4,\ldots,Q-1)$，$W=L/L_*$。则 $AB\mid W$，$\lambda\nmid W$，$W$ 为奇数。指定

$$
 g=L_*/\lambda^{e-1},\qquad p-q=2\lambda^{e+j}W/(AB),\qquad
 m-n=\lambda^{j+1}L/(AB).
$$

这里 $g$ 是偶数且 $\lambda\nmid g$。选择任意大的正奇数 $q$，要求 $qg/2\equiv1+Q\bmod\lambda Q$，并在每个整除 $p-q$ 的其余奇素数处取 $q\equiv1$，保证 $\gcd(p,q)=1$。

还可独立指定每个 $\ell\mid AB$ 处的 $q$，因 $\ell\nmid g(p-q)$，$n\bmod\ell$ 遍历所有余数。长度 $Q$ 在该层多命中一次的起点集合非空且非全体。平移 $m-n$ 是非零平移，不能保持这个集合，两个方向的集合差均非空。对 $\ell\mid A$ 选 $n$ 段多命中一次，对 $\ell\mid B$ 选 $m$ 段多命中一次。中国剩余定理同时实现全部选择。其余小于 $Q$ 的素数幂均整除间距，等于 $Q$ 的层命中数固定，更高层不贡献损耗。因此实际系数就是 $A:B$，且 $m-n\ge Q$。

两段有 $\delta_m=\delta_n=1$，$H_m\equiv H_n\equiv1\bmod\lambda$，最小公倍数的 $\lambda$ 指数同为 $e$。由 (4) 得

$$
 \nu\left(\frac{AP_m}{BP_n}-1\right)=j,
$$

因为 $\nu(P_m/P_n-1)=j<c$。所以通过 $j$ 位后在第 $j+1$ 位失败。固定这个方向时 $c>f=e+j$，所有其他尺度也不能碰撞。此族说明固定精度的单素数检验会漏掉可由整方向赋值关系排除的情形，未断言这些区间通过其他独立检验。一般猜想仍未解决。
