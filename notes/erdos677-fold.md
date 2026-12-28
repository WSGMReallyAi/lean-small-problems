# 固定间距时，多层消去能排除哪些情形

2026-12-28，接[固定平移](erdos677-shift.md)与[终止性检验](erdos677-termination.md)。问题仍开放。用户转来的另一场方法论研究会话的《给 677 研究者的反馈 · 多层消去与方法边界》提出中间数位的传递、任意深度的实例、逐位算法和有限反馈检验。下文保留来源区别，重新推导，先问这种信息能否闭合。

## 1. 检验的权限和结论

取正整数 $k$，整数 $d\ge k$，起点 $n\ge0$。两段为 $(n,n+k]$ 和 $(n+d,n+d+k]$。设 $P_n,M_n$ 分别为第一段的乘积和最小公倍数，$f_n=P_n/M_n$。记
$$
 R(n)=P_{n+d}/P_n,\qquad D(n)=f_{n+d}/f_n,\qquad
 L_k=\operatorname{lcm}(1,\ldots,k),\quad
 B=L_k/\gcd(L_k,\operatorname{lcm}(k,d)).
$$
相等的最小公倍数会给出 $R(n)=D(n)>1$。这次只要求 $D(n)>1$ 和有限素数集 $\Sigma$ 上 $v_p(M_n)=v_p(M_{n+d})$，称后者为匹配。$\Sigma$ 可任意大，含二与 $B$ 的所有素因子，允许先知道 $k,d$ 再选。要求在任意高处找一个共同起点。第 2 节还允许指定每个素数处的低位。

记 $E_p=\lfloor\log_p k\rfloor$，$Q_p=p^{E_p+1}$，$Q=Q_2$，$s=\operatorname{dist}(d,2Q\mathbb Z)\in[0,Q]$。称 $1\le j\le E_p$ **活跃**，若 $q=p^j$ 既不整除 $k$ 也不整除 $d$。对活跃层，用下表判定其差被匹配强制为零的情形。

| 素数 | 封闭条件 |
| --- | --- |
| $2$ | $\lfloor k/q\rfloor=\lfloor s/q\rfloor$ |
| 奇素数 $p$ | 令 $t=Q_p/q$，则 $\lfloor k/q\rfloor=\lfloor d/q\rfloor\bmod t=(t-1)/2$，这里先对第二个商取余 |

**定理（Lean）。** 以下三项等价。

1. 对一个上述 $\Sigma$，存在满足匹配且 $D(n)>1$ 的起点。
2. 对每个上述 $\Sigma$ 和每个 $H$，都存在 $n\ge H$ 同时满足这两项。
3. $s\ne k$ 且至少一个素数有一个未封闭的活跃层。每个素数只需查第一活跃层。

若第 3 项不成立，所有高度的真实碰撞均已排除。若成立，则单用这两项无法排空。此时取 $H$ 足够大还有 $1<R(n)<D(n)$，因为可按第 3 节把 $D(n)$ 固定为某个大于一的整数，$R(n)\to1$。保留精确实数比值会改变问题。第 5 节计算了上述检验能排除的间距密度。

## 2. 固定任意低位的精确提升

写
$$
 c_q(n)=\left\lfloor\frac{n+k}{q}\right\rfloor-\left\lfloor\frac n q\right\rfloor,\qquad
 \delta_q(n)=c_q(n+d)-c_q(n).
$$
各层差在 $\{-1,0,1\}$ 内。$\delta_q=0$ 等价于四个商 $U,A,V,W$ 满足 $W+U=A+V$，四个分子依次为 $n,n+k,n+d,n+d+k$。置 $K=\lfloor k/q\rfloor,\ T=\lfloor d/q\rfloor$。四条边的商差只可能是对应的 $K,T$ 或其后继。若二阶差分非零，必有
$$
 W=U+K+T+1,\quad A=U+K+i,\quad V=U+T+i,\qquad i\in\{0,1\}. \tag{1}
$$
这是两个方向的加法进位被同一个非零差分确定的结果。

**奇数倍提升。** 对任意奇数 $t=2m+1$，若 $K,T$ 模 $t$ 都余 $m$，将 (1) 除以 $t$ 向下取整。$K$ 和 $T$ 中整倍数部分抵消后，左边为 $2\lfloor U/t\rfloor+1$，右边为 $2\lfloor(U+m+i)/t\rfloor$。奇偶不同，故
$$
 \delta_{qt}=0\ \Longrightarrow\ \delta_q=0 .
$$
这里 $q$ 可为任意正整数。取 $t=p$ 即转来稿件的传递引理，取 $t=Q_p/q$ 可一次跳过全部未读数位。

对奇素数，给定 $n\bmod q$，$q=p^j$，$0\le j\le E_p$，存在同余的匹配起点，当且仅当
$$
 \delta_q(n)=0\quad\text{或}\quad
 2\left\lfloor\frac{\min(k\bmod Q_p,d\bmod Q_p,Q_p-(k\bmod Q_p),Q_p-(d\bmod Q_p))}{q}\right\rfloor+1\ne t.
$$
由 [ShiftLift.criterion](../LeanSmallProblems/Erdos677/ShiftLift.lean) 直接用奇数 $t$ 代替单步底数得出能否升到 $\delta_{Q_p}=0$。若两段都命中 $Q_p$，再加 $Q_p$ 的倍数，同时避开下一层至多两个禁用类即可。若 $\delta_q\ne0$，两余数均非零模 $q$。于是上式中的等号恰好对应表中两个商都落在中间一格。恰在边界的整倍数由不活跃性单独处理。

**二进制。** 取 $q\mid Q/2$。若 $d\equiv s\bmod 2Q$，置 $a=n$。否则交换两段，置 $a=n+d$，有 $d+s\equiv0\bmod 2Q$。有精确判据
$$
 \boxed{\ \exists b\equiv n\bmod q,\ v_2(M_b)=v_2(M_{b+d})
 \quad\Longleftrightarrow\quad
 \left\lfloor\frac{a+k}{q}\right\rfloor\ne
 \left\lfloor\frac{a+s}{q}\right\rfloor.\ } \tag{2}
$$
先将间距视为 $s$。回到 $d$ 时，保留 $Q,2Q$ 两层的匹配即可。由 [ShiftEven.extend](../LeanSmallProblems/Erdos677/ShiftEven.lean)，必要时将起点加 $Q$，既保留模 $q$ 的低位，又把同时命中的两个 $2Q$ 倍数换成恰为 $Q$ 的奇倍数。

* 必要性。若右侧两商相等，它们在 $u=Q/2,Q,2Q$ 处也相等。在 $u$ 层，$k\ge u$ 使第一个端点的商至少增加一，故第二个端点也增加至少一。再加 $k$ 得到从 $a$ 到 $a+s+k$ 的商增加至少二，至多四。于是 $Q$ 层总增加量为一或二。匹配要求这个数为偶数，只能是二。此时 $2Q$ 层恰增加一，与同样的偶数要求矛盾。
* 充分性。两个商不等时，在两端点之间有 $q$ 的倍数 $x$，取左开右闭。置 $b=a+Q-x$，则 $b\ge0,\ b\equiv a\bmod q$，两新端点分处 $Q$ 两侧。若 $s<k$，两段都命中 $Q$ 且避开 $2Q$。若 $s>k$，两段都避开 $Q$。交换过的方向按前述同余换回。不同代表不影响商是否相等。

特别地，$q=1$ 精确恢复 $s\ne k$。当 $\delta_q\ne0$ 时，交换至多改符号，而 (1) 给出 $A-V=K-T$，(2) 即表中二进制条件的反面。条件只在非零差上才可这样简化。

**联合实现。** 给定任意有限素数集和每个素数自己的 $n_p\bmod p^{j_p}$，$0\le j_p\le E_p$。上述各判据同时成立，恰好等价于任意高处存在一个共同的、满足全部低位与匹配条件的起点。局部匹配时，保留到共同最高指数的下一层及指定精度，匹配就固定。再用中国剩余定理。参见 [FoldQuotient](../LeanSmallProblems/Erdos677/FoldQuotient.lean)、[FoldClass.joint](../LeanSmallProblems/Erdos677/FoldClass.lean)、[FoldDigits.full](../LeanSmallProblems/Erdos677/FoldDigits.lean)。

## 3. 同时实现端点和第一活跃层判定

假定 $s\ne k$。固定 $p$，置 $J_p$ 为未封闭的活跃层的最大编号，空时为零。置
$$
 b_p^\circ=\#\{j:1\le j\le J_p,\ p^j\nmid k,\ p^j\nmid d\}
          =\max(0,J_p-\max(v_p(k),v_p(d))).
$$
则
$$
 |v_p(D(n))|\le b_p^\circ\quad\text{若 }p\text{ 匹配}.\tag{3}
$$
每个素数可独立指定端点符号。对于任意上述 $\Sigma$，可以在任意高处、同一个起点上实现全部素数的指定端点，并保持 $\Sigma$ 上的匹配。特别地，
$$
 \max D(n)=\prod_{p\le k}p^{b_p^\circ}
$$
在这些匹配条件下取到，最小值是其倒数。这里不声称二进制的中间取值都能达到。

**证明。** 逐层计数得 $v_p(D(n))=\sum_{j=1}^{E_p}\delta_{p^j}(n)$。超过 $J_p$ 的差全部为零，低层每层至多贡献一个单位，得 (3)。若 $J_p>0$，先用 [ShiftTree.extreme](../LeanSmallProblems/Erdos677/ShiftTree.lean) 从第一活跃层起一直到 $J_p$ 保持同一指定符号。这个构造来自上一轮的计数恒等式
$$
 \sum_{h=0}^{p-1}\delta_{pq}(n+hq)=\delta_q(n).
$$
最高保留层非零且未封闭，第 2 节保证整个起点模 $p^{J_p}$ 类中有匹配提升，所有已安排的低层不动。故每个较低的活跃层也必未封闭。$J_p=0$ 时从模一开始提升即可。最后按素数合并，$\Sigma$ 外的损耗指数恒为零。特别地，只看第一活跃层就能判断是否存在任何未封闭的活跃层。

于是只要某一个 $b_p^\circ>0$，就能同时达到 $D>1$ 和有限批的匹配。反过来，若一切指数都只能为零，就与 $D>1$ 冲突。$s=k$ 时仅二就不能匹配。这证明了第 1 节定理。见 [FoldCut.attain](../LeanSmallProblems/Erdos677/FoldCut.lean)、[FoldScreen.possible、sharp、exclude](../LeanSmallProblems/Erdos677/FoldScreen.lean) 和 [FoldDigits.down、first_decides、odd_digits](../LeanSmallProblems/Erdos677/FoldDigits.lean)。

**回到真实起点。** 若真的碰撞，必有至少一个未封闭的活跃层同时满足 $\delta_{p^j}=1$ 和 $p^j\nmid X$，其中 $X=2n+d+k+1$。否则逐素数的损耗指数都非正，不能严格增长。$p^j\mid X$ 时反射已使差为零。见 [FoldFamily.witness_layer](../LeanSmallProblems/Erdos677/FoldFamily.lean)。反过来，用任意选定层消掉损耗时，应将已消去层取并集。不能先从 $B$ 扣掉数位封闭层，再不加区分地扣掉 $X$ 消去的全部层。

## 4. 每个长度都能排除的间距族

取 $s$ 与 $k$ 同除以二的商且不等于 $k$，即 $k$ 奇时取 $k-1$，偶时取 $k+1$。要求
$$
 d\equiv s\bmod 2Q,\qquad
 p^{E_p}\mid d\quad(3\le p\le k,\ p\ {\rm prime}).
$$
这是模 $4L_k$ 的一个剩余类，可取任意大的 $d\ge k$。二进制每个小层的两个商都相等，所有奇素数的小层均不活跃。第 1 节定理直接排除所有起点，同时 $s\ne k$ 保证此前只检查最高幂时任何有限素数集都可通过。事实上只要对每个奇素数有 $p^{E_p}\mid k$ 或 $p^{E_p}\mid d$，结论仍成立。见 [FoldFamily.adjacent_bits、choose、every_length](../LeanSmallProblems/Erdos677/FoldFamily.lean)。

例如取 $k=2^E+3$，$E\ge2$，则 $s=2^E+2$，$v_2(d)=1$，$B=2^{E-1}$。忽略匹配时这个极值可以实现。一旦最高二幂匹配，全部 $E-1$ 个活跃层都消失。这里让 $E$ 任意变化，无需核算具体长度。

反馈首篇的奇素数族 $k=1+(p^{e+1}-p)/2$ 也成立。$k,d$ 的个位模 $p$ 都是一，从第 1 位至第 $e$ 位全是 $(p-1)/2$。其余素数的小层由间距或长度吸收。它和[旧族](erdos677-shift.md#7-真正排除的一族且原整除上限可以任意大)的个位不同，在 $p=3$ 重合。单独的中国剩余定理选参和这个特定公式是纸笔复核，传递及适用的一般判据已在 Lean 中证明。第二篇仅保留一个活跃层的版本同理。

## 5. 方法的覆盖面

### 5.1 不用计数也能给出的整除门槛（Lean）

定义
$$
 \mathcal C_k=\{p\le k\text{ 奇素数}:(p-1)p^{E_p}\le 2k\le (p+1)p^{E_p}\},
 \qquad
 W_k=\prod_{\substack{3\le p\le k,\ p\ {\rm prime}\\p\notin\mathcal C_k,\ p^{E_p}\nmid k}}p^{E_p}.
$$
若 $s\ne k$ 且第 1 节的检验能排空，必有 $W_k\mid d$。否则存在上式中的某个素数，其最高小层活跃。封闭该层要求 $k$ 处在上述区间，矛盾。特别地，若 $k\le d<W_k$ 且 $s\ne k$，任何有限批的匹配与严格损耗增长都在任意高处同时可实现。

每个正整数 $E$ 至多对应 $\mathcal C_k$ 中一个素数。事实上 $p<r$ 为奇素数时
$$
 (p+1)p^E < (r-1)r^E.
$$
见 [FoldRange.sparse、divides、short](../LeanSmallProblems/Erdos677/FoldRange.lean)。

**无需渐近的失败族（Lean）。** 对每个 $k\ge6$ 和每个满足 $0<t\le k/2$ 的偶数 $t$，令 $d=tk$。即使问任意有限批素数，仍有任意高的起点同时通过匹配与 $D>1$。特别可固定 $t=2$，得到每个这样的长度都有同一形式的间距。证明如下。

1. $s=k$ 将导致 $2Q\mid(t\pm1)k$。$t\pm1$ 是奇数，只能有 $Q\mid k$，矛盾。
2. 用 [EscapePeriod.middle](../LeanSmallProblems/Erdos677/EscapePeriod.lean) 的 Bertrand 引理，取 $k/2<p<k$。此时 $p\ge5$，$E_p=1$，且 $p\nmid k$。由 $(p-1)p\ge4p>2k$ 知 $p\notin\mathcal C_k$。于是 $p\mid W_k$。但 $t<p$，故 $p\nmid tk$。由整除门槛及第 1 节定理得证。见 [FoldMultiple.arbitrary](../LeanSmallProblems/Erdos677/FoldMultiple.lean)。

这个失败族只能检验指定方法。例如在已经解决的长度四上，取 $d\equiv 8\bmod 144$。此时 $Q=8,\ s=8\ne4$，素数三的第一活跃层两商模三分别为一和二，允许 $D=3$。同样会留下起点，仍与 [erdos_677_k_four](../LeanSmallProblems/Erdos677.lean) 的无碰撞定理相容。

纸笔推论为 $L_k/W_k\le k^{2+\lfloor\log_3 k\rfloor}$。去掉的二幂至多 $k$，所有整除 $k$ 的最高奇素数幂乘积至多 $k$，每个特殊指数至多再花 $k$。所以 $\log W_k=\log L_k+O((\log k)^2)$。即使不用素数定理，$\binom{k}{\lfloor k/2\rfloor}\mid L_k$ 也给出 $L_k\ge 2^k/(k+1)$。该整除性由阶乘的逐层计数得到，每个 $p^j\le k$ 对二项式系数的指数至多贡献一。

### 5.2 精确的自然密度（纸笔）

这里先固定 $k$，在间距 $d$ 上取自然密度。与反馈末篇固定 $k,d$ 后在起点上取密度不同。$s=k$ 的两类占 $1/Q$。记其外还能被第 1 节检验排空的间距密度为 $\rho_k$。令 $E=E_p,\ u=v_p(k)$，每换素数重置这两个数。则
$$
 \boxed{\rho_k=\frac{c_2}{2Q}\prod_{3\le p\le k,\ p\ {\rm prime}}\frac{c_p}{p^{E_p+1}}.} \tag{4}
$$
对奇素数 $p$，若 $u\ge E$，则 $c_p=p^{E+1}$。若 $u<E$，令
$$
 C_{p,a}=\mathbf1\!\left\{
 \left\lfloor k/p^{a+1}\right\rfloor=(p^{E-a}-1)/2
 \right\}.
$$
有
$$
 c_p=p+(p^{u+1}-1)C_{p,u}+(p-1)\sum_{a=u+1}^{E-1}C_{p,a}.
$$
先有 $p$ 个模 $p^{E+1}$ 的间距类被 $p^E$ 整除。其它类按 $a=\max(u,v_p(d))<E$ 分组。第一个活跃层是 $a+1$，仅需封闭这一层。$C_{p,a}=1$ 时，$d$ 的高位被唯一指定。若 $a=u$，低 $u+1$ 位可以是任意非零串。若 $a>u$，只有第 $a$ 位非零，其下方全零。各组没有交叠。

对二，置 $U=2^E=Q/2$。若 $k=U$，$c_2=4U-2$。否则 $u<E$ 且
$$
 c_2=4+2(2^{u+1}-2)+2(E-1-u)=2^{u+2}+2(E-1-u).
$$
$U\mid d$ 给模 $4U$ 的四个类，含折叠端点 $0,2U$。其余 $s$ 都在内部，各对应两个原类，且 $v_2(s)=v_2(d)$。当 $a=u$，在 $k$ 所在长 $2^{u+1}$ 的半开二进区间中，去掉低位全零和 $s=k$ 两种值。$u<a<E$ 时，长 $2^{a+1}$ 的区间中只取中点。由中国剩余定理，各素数所占的比例相乘即为 (4)。

### 5.3 渐近和解释（纸笔）

对 $k\ge2$，
$$
 \frac1{L_k}\ \le\ \rho_k\ \le\ \frac{k^{2+o(1)}}{L_k}.
$$
将 (4) 乘以 $L_k$，局部因子为 $c_2/4$ 和 $c_p/p$，都至少为一，且至多为 $p^u(1+E_p)$。奇素数不在 $\mathcal C_k$ 且 $u<E_p$ 时因子恰为一，$u\ge E_p$ 时又至多 $p^u$。所有 $p^u$ 的乘积为 $k$。剩下只需控制二和 $\mathcal C_k$ 的 $1+E_p$ 乘积。置 $t=\log k$。小于 $t/(\log t)^2$ 的素数至多有 $t/(\log t)^2$ 个，贡献的对数为 $o(t)$。其余特殊素数的 $E_p$ 两两不同且至多 $t/(\log t-2\log\log t)$，每个因子的对数至多 $\log t+O(1)$，合计至多 $(1+o(1))t$。这一步不需素数分布估计。

**只在换算指数主项时调用经典素数定理** $\log L_k=\psi(k)\sim k$。于是
$$
 \rho_k=e^{-k+o(k)},\qquad W_k=e^{k+o(k)}.
$$
因此这组检验排空的总间距密度是 $1/Q+e^{-k+o(k)}$。这度量检验本身的能力。未通过排空的间距仍可能由其它方法证明无解。对随 $k$ 改变的短间距范围，应使用 5.1 的整除结论，不可直接用固定 $k$ 的密度。


## 6. 反馈的其它结论及反馈式检验的分界

**与已有推导的关系。** 附件中未要求匹配的最优端点、奇素数区间、二进制的两层检验、有限批匹配的分界和镜像行解释，分别可对照 [ShiftSharp](../LeanSmallProblems/Erdos677/ShiftSharp.lean)、[ShiftRatio](../LeanSmallProblems/Erdos677/ShiftRatio.lean)、[ShiftEven](../LeanSmallProblems/Erdos677/ShiftEven.lean)、[ShiftGlue](../LeanSmallProblems/Erdos677/ShiftGlue.lean)、[ShiftSpec](../LeanSmallProblems/Erdos677/ShiftSpec.lean)。三标记递推保留两侧的余段命中及借位，确实足以处理下一位。在同一个指数总和上合并时，若还要恢复位置或实际乘积，必须保留前驱或重新检验。奇素数的可行指数没有内部空洞，二进制则可能有。第 2 节的商判据还允许预先锁定低位。第 3 节的极值和第 5 节的密度无需保留整张指数表。

**多段。** 对固定偏移的若干段，检查首次超过长度的 $q=p^e$。全不命中可行。全命中时，携带者除以 $q$ 后模 $p$ 的余数不能占满所有类，否则每次共同平移都使真子集升层。若未占满，则一次共同平移可让全部停在该层。部分命中必失败。附稿中迫使某两段不同的最小段数
$$
 \min\left(p,\left\lceil q/\min(k,q-k)\right\rceil\right)
$$
在允许设计偏移时成立。段数更少时，命中或未命中的小侧覆盖不了所有相位，且少于 $p$ 个禁用类。相邻排布达到上界，因为总长度足以命中，且在取整项起作用时命中数小于段数。段数取 $p$ 且全命中时，连续 $p$ 个倍数恰有一个升层。这个结论不授权在两段问题里凭空添加第三段并要求它同值。

**加入严格损耗后的自适应版本（纸笔）。** 隐藏起点，允许任意有限值提示。每一步可按历史查询一个素数的两侧完整指数，允许预先知道 $D$。成功证书限于 $D\le1$ 或实际发现一对不匹配指数。存在与起点无关的有限步数上界，当且仅当第 1 节第 3 项为假。因为 $D$ 只有有限多值，未停分支上的共同正指数 $e$ 满足 $p^e\le d+k-1$，两个携带者的差给出这个界。故有界深度的整棵未停树只询问有限批素数。把它们并上二和 $B$ 的素因子后应用第 1 节即可。反向直接问这一固定的基础集合。若只允许真的指数失配，分界退回 $s=k$。

还能沿用附稿中容斥的定量思路。若第 1 节第 3 项为真，对 $p\le2k$ 同时固定极大损耗和匹配。可把最高指数安排为 $E_p$ 或 $E_p+1$，因而模 $pQ_p$ 可固定所有这些回答。令 $L=\prod_{p\le2k}pQ_p$，把起点写成首项 $1\le n+1\le H$。若有至多 $b$ 种提示、每种至多 $\ell$ 步，令 $m=b\ell$，则
$$
 \left\lfloor H/L\right\rfloor>(2k+1)^m\binom{m+2k}{2k}
$$
足以阻止统一成功。对大素数先回答两边都零，模拟全部提示。问过的不同大素数至多 $m$ 个。在选定模 $L$ 的数列里，各禁止至多 $2k$ 个余数。对前 $N=\lfloor H/L\rfloor$ 项用容斥和中国剩余定理，余下项数至少
$$
 N\prod_p(1-b_p/p)-\prod_p(1+b_p),\qquad b_p\le2k.
$$
这里 $b_p$ 只表示禁余数个数。第 $i$ 个大素数至少为 $2k+i$，第一乘积至少为 $\binom{m+2k}{2k}^{-1}$。幸存项取其真实提示即可，损耗比已固定大于一。此论证允许有限提示，不允许据未隐藏的起点自由改换证书。

固定 $k,d$ 且存在幸存项时，若检查所有 $p\le Y$，$Y\ge d+k-1$，幸存者在起点上的自然密度为某个正常数乘 $\prod_{d+k-1<p\le Y}(1-2k/p)$。因为大素数下两段的 $2k$ 个偏移互异，小素数部分连同 $D>1$ 都由固定模数决定。$k=d=1$ 时没有幸存项。此密度可趋零而每个有限精度仍有无穷多起点。引用素数的 Mertens 乘积定理才进一步得到常数倍 $(\log Y)^{-2k}$ 的等价式。这里的取极限顺序与 (4) 不同。

## 7. 路线判断及核验范围

上述判据找到了有限素数、严格损耗和有界反馈的共同终点。允许使用真实高度、逐项整除或实际乘积等式后，任意上移这一步即失效。对原题，固定 $D>1$ 时 $R(n)$ 严格递减，最多有一个候选根。尚缺统一排除这个根。下一步应检验能否借助整段乘积的严格次序或共同总数的实现位置，独立推出矛盾。只继续给预选的有限素数集添素数，无法改变第 1 节分界。另一条路线见[读取半径及公共位置](erdos677-localpay.md)。

本页形式化部分由 OpenAI Codex 编写，八个 Fold 模块的 55 个引理或定理已构建并检查公理。用于数字消去的充要条件、起点低位投影、端点联合实现、第一活跃层、排除族、特殊区间分离、整除门槛和偶数倍失败族均为 Lean 结果。密度、有限反馈、指定实例参数和渐近估计为纸笔结果。检索时对照了本库[文献笔记](erdos677-literature.md)及 [Farhi–Kane](https://arxiv.org/abs/0808.1507) 的周期函数。按题号、固定平移及素数幂在 alphaXiv 查到已有[分离界](https://hexagonmath.org/2612.05245)与固定长度六的工作，检索结果中未看到可直接代替上述覆盖面判定的结论。这不是完整查重，未主张首创。
