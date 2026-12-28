# Erdős 677 的三项恢复、整行除数表与两行终止界

2026-12-28。接[负反射根与严格递降](erdos677-reflection.md)、[重数层与联合实现](erdos677-layers.md)。原题仍开放。这里有两个不同的结果。

* 任意个整数插值节点给出的整除检验，可以在原题中压到右段每个位置的一条二次多项式同余。取值不止能检测碰撞，还能恢复一定范围内各个区间的最小公倍数。固定间距后得到可预先生成的有限除数表。全表的公共起点是否总为空仍是问题。
* 把间距的因子按承载位置归组，两行的联合读数给出有效的终止范围。令 $L=L_k=\operatorname{lcm}(1,\ldots,k)$，$C_k=k\,2^k L^{4k+2}$。若有碰撞，且 $k\ge2$，则对**每一种**表示 $d=r p^e q^f$，其中 $p,q$ 为素数，$e,f\ge0$，必有
  $$
  d\le C_k r^{2k}.
  $$
  特别地，若 $r^{4k}\le d$，则 $d\le C_k^2$。固定 $k$ 时允许余因子 $r$ 变化。两个素数可以相同。定理也适用于两个互素合数，只要每个合数与左段最小公倍数的共同部分各由一项承载。推导见[两行终止界](erdos677-two-carriers.md)。这个分支上的阈值很大，未枚举阈值以下的候选。

## 1. 观察对象及量词

令 $k\ge1$，$n\ge0$，$m=n+d$，$d\ge k$，
$$
 P_j(T)=\prod_{\nu=1}^j(T+\nu),\quad
 M(t,j)=\operatorname{lcm}(t+1,\ldots,t+j),\quad
 f(t,j)=P_j(t)/M(t,j).
$$
省略第二参数时取 $j=k$。空乘积和空最小公倍数均取一。取
$$
 A=\frac{f_n}{\gcd(f_n,f_m)},\qquad B=\frac{f_m}{\gcd(f_n,f_m)},\qquad
 C=A f_m=B f_n,\qquad \Delta=M_m-M_n.
$$
由 [Period](../LeanSmallProblems/Erdos677/Period.lean) 和 [Alignment](../LeanSmallProblems/Erdos677/Alignment.lean)，损耗由 $t\bmod L_{k-1}$ 决定，$C\mid(k-1)!$，$kAB\mid L$。在实际起点评价时，
$$
 A P_k(m)-B P_k(n)=C\Delta.
$$
碰撞时 $B>A$。这个等式本身不提供矛盾。以下要验证的是，能否只读一批**节点附近的低次系数**就保证检测任何不相等的两段。

## 2. 任意节点、重复节点与最小通用分母

允许任意有符号距离表 $\mathbf x=(x_1,\ldots,x_s)$，节点为 $t-x_j$。允许重复、负数和零。记
$$
 D_{k,s}=\prod_{j=1}^s L_{\lfloor k/j\rfloor},\qquad
 v_p(D_{k,s})=\sum_{a\ge1}\min(s,\lfloor k/p^a\rfloor).
$$
与[重数层分解](erdos677-layers.md)的联系很直接。每个素数幂在 $1,\ldots,k$ 中有 $\lfloor k/p^a\rfloor$ 个倍数，这里只保留前 $s$ 个重数层。因此 $D_{k,s}\mid k!$。

用下式递归拆开连续积
$$
 P_k(t)=P_k(t-x)+x\sum_{i=0}^{k-1}P_i(t-x)P_{k-1-i}(t+i+1).
$$
把第二个连续积继续用余下的距离拆开。空表取 $J=0$，$E=P_k(t)$，递推中把已读出的项归入 $J$，剩余的差商归入 $E$。得到
$$
 P_k(t)=J_k(t,\mathbf x)+(\prod x_j) E_k(t,\mathbf x),\qquad
 k!\mid D_{k,s} E_k(t,\mathbf x).                                      \tag{1}
$$
证明中每次切在 $k=i+1+j$，只需 $k!D_{j,s}\mid D_{k,s+1}i!j!$。对每层 $q=p^a$，写 $w=\lfloor k/q\rfloor,u=\lfloor i/q\rfloor,v=\lfloor j/q\rfloor$，则 $w\le u+v+1$，所以 $w+\min(s,v)\le\min(s+1,w)+u+v$。这就是归纳所需的全部分母。见 [QuotientBudget](../LeanSmallProblems/Erdos677/QuotientBudget.lean) 和 [QuotientJet](../LeanSmallProblems/Erdos677/QuotientJet.lean)。

**最小性范围。** 对 $0\le s\le k$，使 (1) 对所有整数 $t,\mathbf x$ 成立的正整数分母，恰为 $D_{k,s}$ 的倍数。取 $t=0$，距离是 $[1,k]$ 中任意 $s$ 个不同整数。所有插值节点均为根，$k!=E\prod x_j$。因此任何分母都被每一个这样的乘积整除。反向的关键恒等式为
$$
 D_{k,s}=\operatorname{lcm}_{S\subset[1,k],\ |S|=s}\prod_{i\in S}i .
$$
对每个 $p$ 分别选取。第 $j$ 次用 $p^{\lfloor\log_p(k/j)\rfloor}$ 的倍数，至少有 $j$ 个可选，前面至多用了 $j-1$ 个。不要求同一组位置同时实现所有素数的最大指数。Lean 直接用差商的添点恒等式证明根上取值，见 [QuotientRoots](../LeanSmallProblems/Erdos677/QuotientRoots.lean) 和 [QuotientSharp](../LeanSmallProblems/Erdos677/QuotientSharp.lean)。这个最小性没有覆盖只允许重复同一点、只取真实右段或两多项式相减后的更小系统。$s>k$ 时差商为零，不主张最小性。

## 3. 为什么混合多个位置没有额外信息

把同一张距离表分别放在 $m,n$，检验
$$
 k!\prod x_j \mid D_{k,s}\big(AJ_k(m,\mathbf x)-BJ_k(n,\mathbf x)\big).   \tag{2}
$$
[QuotientRead](../LeanSmallProblems/Erdos677/QuotientRead.lean) 证明 (2) 等价于 $k!\prod x_j\mid D_{k,s} C\Delta$。右边只用于证明，不用预先知道 $\Delta$ 才能算 (2)。

固定 $s\ge1$ 和任意距离集 $S\subseteq\mathbb Z$，若每个单点重复 $s$ 次都通过，则任意 $\mathbf x\in S^s$ 都通过。把对应的 $s$ 条整除相乘，再去掉相同的 $s$ 次幂即可。反向取对角表。因此增加混合位置无益，条件是容许重复且阶数相同。即使 $S$ 无限，证明仍在同一对起点上进行。禁止重复时，反向推理缺少对角表。例如单看整数整除，$2\cdot3\mid6$，但 $2^2\nmid6$。这个例子只检验整除推理。

当 $S=(m,m+k]$，对角表全部通过又等价于
$$
 k! M_m^s\mid D_{k,s} C|\Delta|.                                         \tag{3}
$$
因为 $D_{k,s+1}/D_{k,s}=L_{\lfloor k/(s+1)\rfloor}\mid M_m$，在完整连续段上可以降阶。若删掉一部分位置，不能照搬此步。见 [QuotientMix](../LeanSmallProblems/Erdos677/QuotientMix.lean)。这里没有把任意高阶的原始同余统称为 (2)，结论限定在这个差商检验族内。

## 4. 任意高度只需要右段三项

令 $D=D_{k,3}$。这里的“三项”指常数项、一次项、二次项。对 $n+k\le m$，不使用 $M_m,M_n$ 的先后大小关系，有
$$
                  D\max(M_m,M_n)<M_m^3 .                               \tag{4}
$$
具体估计如下。

* 对 $j\ge1$，$4L_j\le4^j$。从 $L_j\mid L_{\lceil j/2\rceil}\binom j{\lfloor j/2\rfloor}$ 及中项上界归纳。于是 $8D\le13^k$，其中 $k\ge2$ 时只需前两个因子的节省以及 $4^{11}<13^6$，$k=1$ 直接成立。
* $2M_m\ge (2(m+k)/k)^k\ge4^k$。由 $M_m\ge k\binom{m+k}k$，将 $(m+i)/(k+i)$ 逐项与 $(m+k)/(2k)$ 比较，再用 $2k\binom{2k}k\ge4^k$。
* $M_n\le(2m/k)^{2k}$。当 $n\le k$，用 $M_n\le4^{n+k}$ 和 $2^n k^k\le(n+k)^k$，后者来自含 $n$ 个二和 $k-n$ 个一的算术几何平均。当 $n\ge k$，用 $M_n\le4^k\binom{n+k}k$ 和 $4k^2(n+i)\le(n+k)^2(k+i)$。
* 最后 $13(2m)^2k<(2(m+k))^3$。差为 $2(m-2k)^2(4m+k)+2m^2 k$。与前面三条相乘便得 (4)。

Lean 见 [QuotientHeights](../LeanSmallProblems/Erdos677/QuotientHeights.lean) 和 [QuotientCube](../LeanSmallProblems/Erdos677/QuotientCube.lean)。由 (3) 和 $C\mid(k-1)!$ 得 $k M_m^3\mid D|\Delta|$，再用 (4) 得 $\Delta=0$。于是 [QuotientDecision](../LeanSmallProblems/Erdos677/QuotientDecision.lean) 的 three、criterion、witness、universal 同时给出

$$
 M_m=M_n\ \Longleftrightarrow\
 \text{右段所有重复三次的检验通过}\
 \Longleftrightarrow\ \text{所有有限距离表的检验通过}.
$$

第一处的三可换成任意 $s\ge3$。不声称三是最小阶数。反例若存在，它一定通过全部这些检验，故证明完备性仍需结合其他独立信息才可能排除反例。

## 5. 用相同位置恢复不同区间的值

固定 $k\ge1$ 和 $m\ge k$，取任意 $0\le j\le k$。对每个右段位置 $x$ 计算
$$
 R_x(t,j)=\frac{D_{k,3}}{f(t,j)} J_j(t,(x,x,x)).
$$
除法在整个分子上进行。由 $D_{j,3}\mid D_{k,3}$、$f(t,j)\mid j!$ 和 (1)，这必为整数，且
$$
 R_x(t,j)\equiv D_{k,3}M(t,j)\pmod{x^3}.
$$
联立这些余数等价于模 $M_m^3$ 的一条同余。若 $t+j\le m$，可把该段嵌入起点 $\min(t,m-k)$ 的长 $k$ 左段。若 $m\le t$ 且 $t+j\le m+k$，它就在右段内。两种情形中 (4) 都保证目标数在 $[0,M_m^3)$ 中。因此联立余数在这个范围有唯一解，除以 $D_{k,3}$ 即恢复 $M(t,j)$。两段长度甚至可以不同，余数向量相同恰好等价于它们的最小公倍数相同。证明见 [QuotientCode](../LeanSmallProblems/Erdos677/QuotientCode.lean)。

这说明数据保留到哪一层。恢复的是连接值，未必恢复区间本身。这里未要求两个被恢复的区间互不相交，也没有假定不同长度的连接值一定不同。跨过 $m$ 的区间可以按 $m$ 切开，分段恢复再取最小公倍数。最后这一步是纸笔推论。

## 6. 先生成各行，再检验共同起点

固定 $k,d$ 以及 $n$ 的周期类 $a\bmod L_{k-1}$，因此 $A,B$ 也已知。对 $1\le i\le k$ 定义
$$
 W_i=M(d+i-k-1,k),\qquad
 F_i(T)=A P_k(T-i)-B P_k(T-d-i).
$$
把 $F_i$ 的前三项写为 $Q_i(T)=c_{i0}+c_{i1}T+c_{i2}T^2$。对单个 $P_k(b+T)$，这些系数可按
$$
 c_0(b,k)=P_k(b),\qquad c_{j+1}(b,k)=\sum_{h=0}^{k-1}P_h(b)c_j(b+h+1,k-1-h)
$$
递推。这正是 §2 在相同节点反复取差商得到的多项式。Lean 的 [QuotientTaylor](../LeanSmallProblems/Erdos677/QuotientTaylor.lean) 用递推定义系数，证明任意阶的取值恒等式及三项展开。

建表
$$
 \mathcal T_i=\left\{x\mid W_i:\ x\ge d+i,\quad
 x\equiv a+d+i\pmod{L_{k-1}},\quad k!x^3\mid D_{k,3}Q_i(x)\right\},
$$
其中 $x$ 取正因子。构造时不使用实际起点、实际高度或待比较的两个最小公倍数。对 $x=n+d+i$，反射 $y\mapsto x-y$ 把左段对应到 $[d+i-k,d+i-1]$，并保持与 $x$ 的最大公因数。所以 $x\mid M_n$ 等价于 $x\mid W_i$。由 §4，
$$
 \bigcap_{i=1}^k(\mathcal T_i-d-i)\cap\mathbb N
 =\{n\ge0:n\equiv a\bmod L_{k-1},\ M(n+d,k)=M(n,k)\}.
$$
[QuotientLists](../LeanSmallProblems/Erdos677/QuotientLists.lean) 从第一行的有限除数表取平移，再过滤其余行，证明所得集合准确，且基数至多一。唯一性沿用 [Row](../LeanSmallProblems/Erdos677/Row.lean) 的严格单调性。无需实际枚举就能证明这个有限算法的正确性。这里不主张枚举除数或周期比原有算法更快。

若固定所有外部模数但允许各次换起点，[反射根](erdos677-reflection.md)已给出通过全部检验却无正向乘积解的族。这里的模数是未知真实位置 $x$ 的三次幂，且所有 $x-d-i$ 必须相同。这是两种量词的分界。新表没有把旧反例当作 677 的反例。

## 7. 核验与来源

这两篇笔记对应 23 个新增 Lean 模块，公开定理和引理共 120 项。聚合入口 [All](../LeanSmallProblems/Erdos677/All.lean) 定向构建，逐项检查公理并对各文件和入口做 Lean MCP 诊断。原题 [Erdos677.lean](../LeanSmallProblems/Erdos677.lean) 的主命题仍有原占位证明，新结果没有依赖该命题。未运行候选枚举。

本轮通过 alphaXiv 检索连续区间最小公倍数、间距、六项特例及可约特化。相关记录见[既有文献核对](erdos677-literature.md)、[对齐整除](erdos677-alignment.md)与[局部根](erdos677-local-roots.md)。检索到的固定长度计算结果及外部特化定理均未作为本轮证明前提。未做优先权认定。
