# 固定平移下的损耗比、镜像条件和全高度排除

2026-12-28。起点为用户转交的另一场方法论研究会话的《Erdős #677 给研究 Codex 的数学反馈》。本文分别说明反馈中的结论、与本库的重合、进一步的推导和形式核验边界。原题仍未解。

固定 $k\ge1,d\ge k$，让 $n\ge0$ 变化，比较两段 $(n,n+k]$ 和 $(n+d,n+d+k]$ 的正整数。记
$$
 P_n=\prod_{i=1}^k(n+i),\qquad M_n=\operatorname{lcm}_{1\le i\le k}(n+i),
 \qquad f_n=P_n/M_n,\qquad L_a=\operatorname{lcm}(1,\ldots,a).
$$
以下 $D(n)=f_{n+d}/f_n$，$R(n)=P_{n+d}/P_n$，$B$ 专指反馈中的仅依赖 $k,d$ 的整数。约定 $L_0=1$。

## 1. 反馈的独立核对和查重

**§1–3 都成立。** 对 $q=p^e$ 写
$$
 c_q(n)=\left\lfloor\frac{n+k}{q}\right\rfloor-\left\lfloor\frac n q\right\rfloor,
 \quad \delta_q(n)=c_q(n+d)-c_q(n).
$$
每段含 $q$ 的倍数个数为 $\lfloor k/q\rfloor$ 或其后继，所以 $\delta_q\in\{-1,0,1\}$。若 $q\mid k$ 或 $q\mid d$ 则差为零。对 $q\le k$，两侧损耗的该层贡献都是计数减一。对 $q>k$，计数本身是命中指示量。由此
$$
 v_p(D(n))=\sum_{1\le e\le\lfloor\log_p k\rfloor}\delta_{p^e}(n),
 \qquad M_{n+d}=M_n\ \Longleftrightarrow\ R(n)=D(n).
$$
令
$$
 B=\frac{L_{k-1}}{\gcd(L_{k-1},\operatorname{lcm}(k,d))}
  =\frac{L_k}{\gcd(L_k,\operatorname{lcm}(k,d))},\qquad b_p=v_p(B).
$$
两式相等，因为从 $L_{k-1}$ 到 $L_k$ 只会加入整除 $k$ 的新幂层。逐素数看，$b_p$ 是 $p^e\le k$ 中既不整除 $k$ 又不整除 $d$ 的层数。将 $D(n)$ 写成最简正分数 $u/v$，则 $uv\mid B$。此结论对所有起点成立。碰撞时它才转移给 $R(n)$。

* 先忽略实际起点，满足 $u>v$ 的候选比例有 $(\prod_{p\mid B}(2b_p+1)-1)/2$ 个。每个指数独立取 $-b_p,\ldots,b_p$，非零向量按取负配对。$R(n)=\prod_i(1+d/(n+i))$ 严格递减，故每个候选比例最多对应一个起点。这里计数的是整除界的候选，未断言都能作为 $D(n)$ 或 $R(n)$ 实现。
* $k\ge2$ 且 $B>1$ 时取最大 $V$ 使 $V(V+1)\le B$。碰撞迫使 $v\le V$，并且
$$
 \frac1{V+1}\le 1-\frac vu
   =1-\prod_{i=1}^k\left(1-\frac d{n+d+i}\right)
   \le\sum_{i=1}^k\frac d{n+d+i}<\frac{kd}{n+d+1}.
$$
严格性来自第二项起分母均较大。因此 $n+d+1<kd(V+1)$。$B=1$ 时没有大于一的候选。$k=1$ 直接排除。这两条为纸笔推论。
* $f_n$ 是 [Farhi–Kane](https://arxiv.org/abs/0808.1507) 的 $g_{k-1}(n+1)$。本库 [Period](../LeanSmallProblems/Erdos677/Period.lean) 的 layers、exact_ratio、squeeze 已证明逐层读数、等价式，以及另含 $X=2n+d+k+1$ 的更强整除式。由 [Exclusive.squeeze](../LeanSmallProblems/Erdos677/Exclusive.lean) 还可把 $L_k$ 换为全表重复层的最小公倍数 $D_*$，详见[重复层笔记](erdos677-exclusive.md)。这些强化需要具体起点。$B=1$ 已在[精确周期](erdos677-literature.md)覆盖。另对照了 [Kapre 的分离界及素数幂方法](https://hexagonmath.org/2612.05245)，其间距下界和逐格估计与下文固定间距的可实现性问题不同。此处不主张文献首创。
* 反馈 §4 的共同起点要求关键。[此前的局部相容性](erdos677-escape.md)允许两个起点分别沿指定周期变化，并处理了局部乘积方程。本页始终固定整数差 $d$，在有限批素数上匹配全部幂层，未要求乘积方程在每一个局部域中成立。两种相容性不可直接相互替换。

## 2. 新问题和答案

固定 $k,d$，把 $z_p=v_p(D(n))$ 作为待指定的有符号整数。要区分三个问题。

1. **仅指定损耗比。** 两端 $\pm b_p$ 总能取到。各素数的极端方向可以独立指定并在一个任意高的起点同时实现，特别是 $D(n)=B$ 和 $1/B$ 都能实现。所以只依赖 $k,d$ 且对所有起点有效的整除上限已经最优。奇素数还可取遍中间所有整数。二进指数可能有空洞。
2. **再要求给定素数的最高幂相同。** 对奇素数有精确的区间 $[-b_p^*,b_p^*]$，上限由 §4 的向下递推算出。对二只需两个高层，§5 给出精确可行集 $\mathcal T_2$。不指定损耗指数时，任意预先指定的有限素数集都能全部通过，唯一例外是集合包含二且 $d\equiv\pm k\pmod{2Q}$，其中 $Q$ 是严格大于 $k$ 的最小二幂。
3. **再要求真实乘积比相同。** 这是完整 677 的剩余关口。第 2 步可以预先指定所有可能影响损耗的素数以及所有可能出现在两段共同因数中的素数。§7 给出它与镜像缺额的精确关系，并排除一族 $B$ 任意大的输入。

## 3. 上下两层的计数守恒

令 $q\ge1$，子层模数 $P=pq$。下式对任意整数底数 $p\ge1$ 都成立。
$$
 \sum_{t=0}^{p-1} c_{P}(n+tq)= c_q(n),\qquad
 \boxed{\sum_{t=0}^{p-1}\delta_{P}(n+tq)=\delta_q(n)}.                  \tag{1}
$$
因为母层的每个倍数位置在恰好一个提升中成为子层的倍数位置。形式证明使用 $\sum_{t=0}^{p-1}\lfloor(x+tq)/(pq)\rfloor=\lfloor x/q\rfloor$。改变 $n$ 为 $n+tq$ 时，所有整除 $q$ 的层都保持不变。

**直接推论。** 若某一层出现非零符号，那么在更高的每一层都可保持该符号。事实上若母层为 $+1$，子层不可能全都非正，负号同理。首次活跃的层可选任一符号，下文给出两个非空区间。此后逐层提升即可。这就解释了两端值为什么可达。

**精确计数。** 写 $r=k\bmod P,\ s=d\bmod P$，
$$
 w(P)=\min(r,s,P-r,P-s),\qquad
 a=\max(0,P-r-s),\qquad b=P-\min(r,s).
$$
正号出现在 $n\bmod P\in[a,a+w(P))$，负号出现在 $[b,b+w(P))$。由 $c_P(n)=\lfloor k/P\rfloor+{\bf1}_{n\bmod P+r\ge P}$ 直接相减可证。两区间同时为空恰在 $P\mid k$ 或 $P\mid d$。

固定母层剩余类，记 $N_+,N_-,N_0$ 为其 $p$ 个提升中各种符号的个数，$l=\lfloor w(P)/q\rfloor$。每个宽度 $w(P)$ 的区间中，给定模 $q$ 的位置有 $l$ 或 $l+1$ 个。因此
$$
 N_+,N_-\in\{l,l+1\},\qquad
 N_+-N_-=\delta_q(n),\qquad N_++N_-+N_0=p.
$$
若母层差非零，必有 $N_0=p-2l-1$。若 $p$ 为奇数且母层差为零，则 $N_+=N_-$，故 $N_0$ 为正奇数。

[ShiftPulse](../LeanSmallProblems/Erdos677/ShiftPulse.lean)、[ShiftFiber](../LeanSmallProblems/Erdos677/ShiftFiber.lean)、[ShiftLift](../LeanSmallProblems/Erdos677/ShiftLift.lean) 已核验这些公式。

## 4. 奇素数的准确可行区间和反向递降

令 $T_j(n)=\sum_{e=1}^{j}\delta_{p^e}(n)$，$c_j$ 为前 $j$ 层中活跃的层数。下文 $q=p^j$。定义条件
$$
 \mathcal F_j\quad\Longleftrightarrow\quad
                 2\left\lfloor w(p^{j+1})/p^j\right\rfloor+1=p .
$$
它仅取决于长度与间距。对奇素数 $p$，§3 说明

* $\mathcal F_j$ 不成立时，任意母层都能将下一层选为零。
* $\mathcal F_j$ 成立时，下一层可以为零当且仅当母层也是零。并且**任意母层**都能分别提升为正和负，因为 $l=(p-1)/2\ge1$。

**不附加高层条件。** $T_j$ 的像是整个整数区间 $[-c_j,c_j]$。从 $j=0$ 开始归纳。两个端点用 (1) 同号提升。任意层的总和零可沿全零路径实现。其余目标若在旧区间内，能补零就补零。若不能保证补零，就从目标向零靠一步的旧值提升，补上相应的正负号。这样既给出了存在性又给出了构造。

**附加下一层为零。** 令
$$
 A_0=0,\qquad
 A_j=\begin{cases}
 A_{j-1},&\mathcal F_j\text{ 成立},\\
 c_j,&\mathcal F_j\text{ 不成立}
 \end{cases}\qquad(j\ge1).
$$
则
$$
 \boxed{\{T_j(n):\delta_{p^{j+1}}(n)=0\}=[-A_j,A_j]\cap\mathbb Z.}       \tag{2}
$$
第一种情况下被迫有 $\delta_{p^j}=0$，于是 $T_j=T_{j-1}$。每个满足该母层条件的解都能再次提升为零。第二种情况下 $T_j$ 任意可取，补零不改变它。递推每次严格降低幂层，若中途停止，已得到完整可行域。

**全部高层。** 取 $E=\lfloor\log_p k\rfloor,\ Q_p=p^{E+1}$。定义 $b_p^*=A_E$。此时 $T_E=v_p(D(n))$，两段最高 $p$ 指数相等必有 $\delta_{Q_p}=0$。反过来，若两段在 $Q_p$ 层都缺席，最高指数都是 $E$。若都命中，各只有一个位置。再往上提升一层，至多两个子类会命中 $pQ_p$，而 $p\ge3$，可让两边同时避开它。两边最高指数此时都是 $E+1$，且 $T_E$ 保留。故
$$
 \boxed{\{v_p(D(n)):v_p(M_n)=v_p(M_{n+d})\}=[-b_p^*,b_p^*]\cap\mathbb Z.} \tag{3}
$$

[ShiftTree](../LeanSmallProblems/Erdos677/ShiftTree.lean)、[ShiftBack](../LeanSmallProblems/Erdos677/ShiftBack.lean) 和 [ShiftRatio](../LeanSmallProblems/Erdos677/ShiftRatio.lean) 已核验。这个有限递降只解决一个素数处的可行域，不能由它的终止性推出所有素数同时冲突。


## 5. 二进制的两层判据

写 $Q=2^{\lfloor\log_2 k\rfloor+1}$，则 $Q/2\le k<Q$。定义
$$
 \mathcal T_2=\{v_2(D(n)):0\le n<2Q,\ \delta_Q(n)=\delta_{2Q}(n)=0\}.
$$
这个有界表示不要求知道真实碰撞。它恰为要求两段最高二幂相同时的损耗指数像。

必要性由两段最高幂相等及计数周期性得到。反过来，若都没有命中 $Q$，则最高幂都是 $Q/2$。都命中 $Q$ 且避开 $2Q$ 时也成立。若都命中 $2Q$，把 $n$ 改成 $n+Q$，两边原来的 $Q$ 倍数仍各是唯一的 $Q$ 倍数，但都不再是 $2Q$ 倍数。低层和损耗指数不变。

**为何不能直接照抄奇素数的区间结论。** 例如 $k=5,d=9$。在模二层，偶起点给 $+1$，奇起点给 $-1$。模四时 $k,d$ 均余一，$\delta_4=1$ 只在余二时，$-1$ 只在余三时。两层非零时总同号，故总和不可能为零。即使暂不要求最高幂相等，整除界也允许本来无法实现的指数。

**不指定指数时有闭式答案。**
$$
 \boxed{\mathcal T_2=\varnothing\ \Longleftrightarrow\
         d\equiv k\text{ 或 }-k\pmod{2Q}.}                            \tag{4}
$$
正反两个方向分别说明如下。

* 若同余为 $k$，在 $Q$ 和 $2Q$ 两层，右段可以替换成紧邻左段的下一段。同余为 $-k$ 时交换两段。两相邻段合并成长度 $2k$ 的整段，其中至少有一个 $Q$ 倍数，至多一个 $2Q$ 倍数。若两次计数都匹配，总个数都要是偶数。于是至少两个 $Q$ 倍数且没有 $2Q$ 倍数，矛盾。
* 否则把 $d$ 模 $2Q$ 折到 $[0,Q]$，记所得距离为 $s$。先办正向，反向只须互换两段的起点剩余类。若 $s<k$，取 $n=Q-1-s$，两边同时命中 $Q$ 且都避开 $2Q$。若 $s>k$，取 $n=Q-s$，两边都不命中 $Q$。两方案都能保留最高幂相同的证书再向上平移。

[ShiftPeak](../LeanSmallProblems/Erdos677/ShiftPeak.lean)、[ShiftBinary](../LeanSmallProblems/Erdos677/ShiftBinary.lean)、[ShiftChoice](../LeanSmallProblems/Erdos677/ShiftChoice.lean)、[ShiftEven](../LeanSmallProblems/Erdos677/ShiftEven.lean) 已核验。特别是 (4) 直接排除了原题两个完整的间距剩余类，覆盖所有高度。$d=k$ 是此前已证明的边界情形。

## 6. 同一起点实现和精确量词

对每个素数 $p$ 定义
$$
 \mathcal T_p=\begin{cases}
 \mathcal T_2 & p=2,\\
 [-b_p^*,b_p^*]\cap\mathbb Z & p>2.
 \end{cases}
$$
固定任意有限素数集 $\Sigma$，要求它包含 $B$ 的所有素因子。任意给定一列整数 $z_p$ 和下界 $H$。

**联合定理。** 存在同一个 $n\ge H$，使
$$
 \forall p,\quad v_p(D(n))=z_p,\qquad
 \forall p\in\Sigma,\quad v_p(M_n)=v_p(M_{n+d})
$$
当且仅当 $z_p\in\mathcal T_p$ 对 $p\in\Sigma$ 成立，且 $z_p=0$ 对 $p\notin\Sigma$ 成立。

证明对每个指定素数取前面构造出的局部起点，保存到比其最高公共指数多一层。这一模数足以保持公共指数和全部损耗指数。各素数模数互素，用中国剩余定理合并，再加足够多次总模数。没有指定的素数在损耗比中没有自由度，因为它们都不整除 $B$。只要求 $\Sigma$ 上的损耗时不用包含全部 $B$ 的素因子。

**有限素数检验的准确局限。** 任给包含二的有限素数集 $\Sigma$，不指定损耗时有
$$
 \left(\forall H\ \exists n\ge H\ \forall p\in\Sigma\ \forall a\ge1,\quad
      p^a\mid M_n\ \Longleftrightarrow\ p^a\mid M_{n+d}\right)
 \quad\Longleftrightarrow\quad d\not\equiv\pm k\pmod{2Q}.
$$
左式内部的双向箭头仅指两个整除命题等价。若 $\Sigma$ 不含二便无例外。排除例外后，可以事先任意指定有限素数集，具体的最高幂和损耗仍须满足联合条件。不同 $\Sigma$ 所得的 $n$ 可以不同，不能把存在量词换到全部素数之前。

**与镜像行的连接。** 令 $F_i$ 取[镜像笔记](erdos677-mirror-tests.md)的整数缺额。利用已证明的乘积公式，
$$
 \forall i\in[1,k],\ p\nmid F_i \quad\Longleftrightarrow\quad
 v_p(M_n)=v_p(M_{n+d}).
$$
因为缺额乘积的 $p$ 指数恰为这两个指数之差的绝对值。故以上整个联合定理同样适用于所有镜像行的指定素数检验，$X=2n+d+k+1$ 始终由同一个 $n$ 决定。

[ShiftGlue](../LeanSmallProblems/Erdos677/ShiftGlue.lean) 的 powers 核验了任意有限素数集的全部幂层定理。[ShiftMirror](../LeanSmallProblems/Erdos677/ShiftMirror.lean) 核验了逐素数的镜像等价及联合实现。[ShiftSpec.all](../LeanSmallProblems/Erdos677/ShiftSpec.lean) 包含全部损耗指数和有限镜像约束。[ShiftSharp](../LeanSmallProblems/Erdos677/ShiftSharp.lean) 另证对全部素数任意同时指定损耗的端点符号和大于任意高度的 $D(n)=B$，此处不施加高层约束。

## 7. 真正排除的一族，且原整除上限可以任意大

对任意奇素数 $p$、任意 $E\ge1$，取
$$
 k=(p^{E+1}-1)/2,\qquad
 d\equiv k\pmod{p^{E+1}},\qquad
 d\equiv0\pmod{\ell^{\lfloor\log_\ell k\rfloor+2}}
 \quad(\ell\le k\text{ 为素数},\ \ell\ne p).
$$
约定即使 $k=1$ 也要求 $\ell=2$ 的同余。由中国剩余定理可取任意大的 $d\ge k$。

1. $p^E\le k<p^{E+1}$，且 $p$ 不整除 $k,d$。故 $B=p^E$，反馈的粗略计数允许 $p,p^2,\ldots,p^E$。由 §3–4，它们作为损耗比都能实现。二进制也没有落入 (4) 的例外。
2. 对 $0\le j\le E$ 令 $P=p^{j+1}$。由于 $P\mid 2k+1$，有 $k\bmod P=d\bmod P=(P-1)/2$。故 $w(P)=(P-1)/2$，$\mathcal F_j$ 成立。最高幂匹配迫使 $\delta_{p^{E+1}}=0$，再由 (1) 及正负提升计数一路退回，$\delta_{p^E},\ldots,\delta_p$ 全为零。
3. 其余素数不贡献损耗差，所以若最高 $p$ 幂相等，必有 $D(n)=1$。但 $R(n)>1$。对所有起点都没有碰撞。

特别地，**每个有限批素数的全部幂层检验可同时通过，损耗比单独可以达到上限，但这两件事跟严格增加的乘积在同一个起点不相容**。这解释了为什么只给两份等价判据取交得不到这个排除定理，须先固定间距并分析可提升的方向。

[ShiftMiddle](../LeanSmallProblems/Erdos677/ShiftMiddle.lean) 与 [ShiftFamily.family](../LeanSmallProblems/Erdos677/ShiftFamily.lean) 已对全部奇素数、全部非负整数 $E$ 及任意间距下限核验该构造与无碰撞结论。$E=0$ 是 $B=1$ 的退化情形。更一般地，[ShiftSharp.exclude](../LeanSmallProblems/Erdos677/ShiftSharp.lean) 只要求 $B$ 的每个素因子都是奇素数且 $b_p^*=0$。


## 8. 即使同一起点通过有限批全部镜像检验且损耗比大于一，仍可能全部排除

§7 的族中，最高幂匹配已经消灭所有严格大于一的损耗候选。本节给出不同机制。仍然固定 $k,d$，这次可以让上面的严格候选与有限批全部镜像检验同时通过。区间乘积等式还包含一个此前没有使用的数位条件。

### 8.1 单位部分的数位条件

设 $k=p^a$。将损耗比约成 $D(n)=u/v$。若两段的最小公倍数相等，除去两边共同的 $k!$ 得
$$
 v\binom{n+d+k}{k}=u\binom{n+k}{k}.
$$
由 Lucas 定理，$\binom{x}{p^a}\equiv\lfloor x/p^a\rfloor\pmod p$。于是
$$
 \boxed{v\left(1+\left\lfloor\frac{n+d}{k}\right\rfloor\right)
    \equiv u\left(1+\left\lfloor\frac n k\right\rfloor\right)\pmod p.}  \tag{5}
$$
$k=p^a$ 使 $p\nmid B$。若 $u\equiv v\bmod p$，两个系数可消去。特别地，若 $B$ 的每个素因子都模 $p$ 余一，这一步自动成立。因此
$$
 k\mid d,\quad pk\nmid d,\quad
 (\forall\ell\mid B,\ \ell\ {\rm prime}\Rightarrow \ell\equiv1\bmod p)
 \quad\Longrightarrow\quad
 \forall n,\ M_{n+d}\ne M_n .                                         \tag{6}
$$
确实，此时两个取整的差正好是 $d/k$，模 $p$ 非零。甚至不要求 $k\mid d$，若 $\lfloor d/k\rfloor$ 及其后继都不被 $p$ 整除，也可从 (5) 立即排除。后一条是纸笔推论。

[ShiftLucas](../LeanSmallProblems/Erdos677/ShiftLucas.lean) 的 digit、read、equal_digits、exclude 已核验 (5)–(6)。使用 Mathlib 的 **Choose.choose_modEq_choose_mod_mul_choose_div_nat**，从最低位起逐位递推。这里没有把其他论文中的未核验排除结果当作假设。

### 8.2 真实的分离定理

任意取不同奇素数 $p,\ell$，$\ell\equiv1\bmod p$，取 $k=p^a\ge\ell$。则存在任意大的固定 $d\ge k$，同时满足下列两条。

* 所有起点都不可能发生碰撞。
* 对任意预先指定的有限素数集 $\Sigma$ 和任意高度下限 $H$，有**同一个** $n\ge H$ 使得
$$
 D(n)=\ell>1,\qquad
 \forall r\in\Sigma\ \forall i\in[1,k],\quad r\nmid F_i .
$$

证明选取间距
$$
 d\equiv k\pmod{pk},\qquad
 d\equiv1\pmod{\ell^{\lfloor\log_\ell k\rfloor+1}},\qquad
 d\equiv0\pmod{r^{\lfloor\log_r k\rfloor+2}}\quad(r\le k\text{ 为其余素数}).
$$
这些同余互素相容，间距可任意大。在 $p$ 处 $k$ 吸收全部低层，其余素数除 $\ell$ 外由 $d$ 吸收，所以 $B=\ell^{\lfloor\log_\ell k\rfloor}$。第一条由 (6) 立得。

在 $\ell$ 处，令 $E=\lfloor\log_\ell k\rfloor\ge1$。由于 $d$ 模 $\ell^{E+1}$ 余一，宽度至多为一，故 $\mathcal F_E$ 不成立。$b_\ell^*=b_\ell=E$，可指定指数差为一。二进制处 $2Q\mid d$，可取零起点剩余类并指定损耗差为零。其余奇素数均可指定为零。将 $\ell$ 加入 $\Sigma$，由 §6 的联合实现定理得到第二条。事实上，完全相同的论证还给出 $D(n)=\ell^j$，$1\le j\le E$，每个给定的 $j$ 都能和这些检验同时实现。

[ShiftUnit](../LeanSmallProblems/Erdos677/ShiftUnit.lean) 与 [ShiftSeparation.separation](../LeanSmallProblems/Erdos677/ShiftSeparation.lean) 核验了上述两条，定理陈述取 $j=1$。例如 $p=3,\ell=7,k=3^a,\ a\ge2$ 给出无穷多不同长度。这里没有使用参数枚举。

**两种压缩的区别。** 检验某个素数的全部幂层，只看它在两个最小公倍数中的指数。这不保留去掉公共因子以后的乘积余数。即使某个比较满足全部指定的指数条件，且损耗比严格大于一，(5) 仍可失败。此处建立的是检验方法的分界，并没有构造原题的反例。

## 9. 附件另外两项边界及其加强

### 9.1 平移换项和连续性

对任意有限非空 $S\subset\mathbb Z$ 和 $h>0$，从 $s$ 向 $s+h$ 连边，取两端都在 $S$ 的边。各点入度、出度至多一，且沿边严格增加。所以每个分量是一条步长 $h$ 的极大等差串，包含单点串。起点集恰为 $S\setminus(S+h)$，故换掉的项数是 $|S|-|S\cap(S+h)|$。只换一项等价于仅有一条串。

这项来自反馈 §4，纸笔核对成立。本文 §3 的符号区域是普通模数下的一段连续剩余类，这一步用到了步长一。若步长 $h$ 在模该素数幂下可逆，可以把索引与平移同时乘逆元后使用相同的局部证明。若不互素，某些层可以完全缺席，不能直接照搬。

### 9.2 有限移相的加强结论

反馈 §5 正确。设 $f(i)$ 为正整数列，各素数幂的命中集均为完整剩余类。恰有非空有限素数集 $S$ 发生移相。对每个 $p\in S$ 取首次偏离的层 $e_p$。令 $Q_0=\prod_{p\in S}p$，则
$$
 f(Q_0^t)=\prod_{p\in S}p^{e_p-1}\qquad(t\ge\max e_p).
$$
在 $p$ 处它命中此前全部低层，偏离层和更高层无法命中，其余素数都不出现。

可以进一步任取一个偏离层 $a_p$，令 $T=\prod p^{a_p}$。对每个 $T\mid i$ 的正位置及任意素因子全部属于 $S$ 的正整数 $b$，
$$
                               f(ib)=f(i).
$$
因为在这些位置上各偏离层及更高层都缺席，其下各层对 $i,ib$ 的读数相同，其余素数不受乘 $b$ 影响。故每个 $T$ 的正倍数位置对应的值都会无穷次重复。[ShiftPhase](../LeanSmallProblems/Erdos677/ShiftPhase.lean) 已核验这个加强命题。

### 9.3 无穷稀疏移相可保留全列互异

这给出有限性假设的边界。保留[原五项](erdos677-join.md)中素数五的规则 $v_5(f(i))=v_5(i+1)$。在其余素数中对 $j\in\{1,7,8,9,\ldots\}$ 依次挑不同的新素数 $p_j>\max(6,2^j,j)$，规定
$$
                  v_{p_j}(f(i))=v_{p_j}(i-j+p_j).
$$
其他素数保留 $v_p(i)$。每个 $i$ 处只有有限多非零指数，因为对 $j>i$ 有 $0<i-j+p_j<p_j$。每层是一个完整剩余类且逐层嵌套。$p_j$ 整除 $f(j)$ 且不整除任何更早位置。$f(1)$ 含 $p_1$，它也不可能与位置二到六的值重复。对这五个位置，新增的全部素数都不出现，所以仍为 $2,3,20,1,6$，互异且两端各长二的并均为六。由此全列互异，无穷移相素数的倒数和还收敛。没有要求全列严格递增。此构造是纸笔结果。

反馈指出的统计范围也正确。五项的合并最小公倍数仍是 $60$，只取两端四项则由 $30$ 变成 $6$。不能把保留五项总值说成保留四项总值。

## 10. 任意长度的首个非零数位和固定间距的唯一提升

本节为纸笔推导。Lucas 乘积的两端都为零时，不能单靠 (5) 的原始数位来区分。以下有两种继续读取信息的方法。

### 10.1 任意长度与任意素数

记 $U_p(x)=x/p^{v_p(x)}$（正有理数也适用），$x_t$ 为非负整数 $x$ 的第 $t$ 个 $p$ 进位，个位编号为零。记 $z_p=v_p(u/v)$。假设 $D(n)=u/v$，且两段在 $p$ 处最高指数相同。此时两个组合数的赋值之差就是 $z_p$。要使 $R(n)=u/v$，进一步必须有
$$
 U_p(u/v)\equiv(-1)^{z_p}\prod_{t\ge0}
       \frac{(n+d+k)_t!\,n_t!}{(n+d)_t!\,(n+k)_t!}\pmod p .              \tag{7}
$$
各分母均为单位。证明先将 $x!$ 中全部 $p$ 的倍数单独取出。其余数每满一组 $p$ 项的单位积模 $p$ 为 $-1$，末段为 $(x\bmod p)!$。递归处理 $\lfloor x/p\rfloor!$，得
$U_p(x!)\equiv(-1)^{v_p(x!)}\prod_t x_t!\pmod p$。代入四个阶乘即证。

**读数所需精度。** 设 $h=\lfloor\log_p(d+k-1)\rfloor$。共同最高幂必整除某个正距离 $d+j-i\le d+k-1$，所以不超过 $p^h$。在每个位置上保留模 $p^{h+1}$ 的余数，就能读出是否出现超高幂，若没有则能读出其赋值与首个非零位。故确定最高指数是否相同以及相同情况下的 (7)，只需要 $n\bmod p^{h+1}$，与实际高度无关。直接按各位置单位相乘即可，避免逐位展开两个极大的阶乘。还可把 $h$ 换成 $\max_{|s|<k}v_p(d+s)$。

### 10.2 最高层各只命中一次，且对应距离恰含该幂

固定一对位置 $i,j\in[1,k]$ 和素数幂 $q=p^a$ 满足
$$
 q>\max(i-1,k-i,j-1,k-j),\qquad d+j-i=qc,\quad p\nmid c .
$$
写 $n+i=qz$、$n+d+j=q(z+c)$，要求 $z,z+c$ 均为 $p$ 进单位，故两边最高指数都恰为 $a$。置
$$
 A_i=\prod_{r\ne i}(r-i),\quad
 G_i(Z)=\prod_{r\ne i}\left(1+\frac{q}{r-i}Z\right)
$$
并类似定义 $A_j,G_j$。由于偏移的绝对值均严格小于 $q$，每个 $q/(r-i)$ 的分母约去后与 $p$ 互素，且分子为 $p$ 的倍数。因此 $G_i,G_j$ 模 $p$ 都是常数一。

**给定目标比值 $u/v$。** 先要求 $v_p(u/v)=v_p(A_j/A_i)$，不等即无解。若相等，令 $\rho=uA_i/(vA_j)$，它是单位。保留同一整数间距的乘积方程化为
$$
 F(z)=(z+c)G_j(z+c)-\rho zG_i(z)=0.
$$
模 $p$ 恰为 $(1-\rho)z+c$。

* 若 $\rho\equiv1\bmod p$，没有解。
* 若 $\rho\not\equiv1\bmod p$，模 $p$ 唯一解为 $z=c/(\rho-1)$，并且 $z$ 与 $z+c$ 均非零。对任意 $t\ge1$，从模 $p^t$ 的解提升到模 $p^{t+1}$ 时，$F(z+p^t h)\equiv F(z)+p^t h(1-\rho)\pmod {p^{t+1}}$，所以恰有一个数字 $h\bmod p$ 可用。

这给出该位置分支上完整的局部二分，包括任意精度的唯一提升。$p=2$ 时必落入第一种，解释了两个相同二进最高幂的命中位置之差必须再多一个二因子。$k=q$ 且 $q\mid d$ 时只可能 $i=j$，于是退化到 §8 的单位比较。与[此前可变间距构造](erdos677-escape.md)不同，这里 $z+c$ 由 $z$ 强制决定。相同底层工具还可比较[已有的单根提升](erdos677-short-scale.md)。

该二分不覆盖 $p\mid c$ 的情形，也不覆盖最高层重复出现的情形。唯一提升是 $p$ 进解，不能推出有正整数解。

## 11. 原题还缺什么

§7 与 §8 给出两种全高度排除。后一族证明了正的损耗方向和任意固定有限批镜像检验可以同时通过，真正缺失的是去掉公共因子后的余数。§10 说明非退化的单次命中分支不仅给出符号，还给出可逐位恢复的同一起点。

下一步值得检验的是，在固定候选 $u/v>1$ 和距离表后，哪些位置由相邻约束强制进入 §10.2，能否把它们的唯一提升与 $R(n)=u/v$ 的唯一实根及高度限制结合，排除全部合法正整数。多个不同素数分别有唯一提升并不直接矛盾，有限批仍可用中国剩余定理合并。尚未证明所有候选都要落在可产生矛盾的分支。
