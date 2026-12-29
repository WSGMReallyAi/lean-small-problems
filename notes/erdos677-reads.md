# Erdős 677 · 对整段读数的一次闭合性检验

2026-12-29。接[第二组解和原列](erdos677-sync.md)第 7 节。用户提出先检查能否统一排除剩余分支，并比较不同方法保留了什么信息。这次直接研究偏差全为零的原列。**原题仍开放。** 取得了两项可用于选择路线的结果。

1. 在完整的连续区间上，任意删项、任意有限次最大公因数和最小公倍数的读数都有显式分解。每个正确读数中的周期部分和位置分配可以分开。即使同时用两段、允许任意整数矩阵权重，在共同模数上得到的全部同余也由同一张公因数表决定。
2. 有一个严格下降的过程，任何输入都会到达最大共同部分。在这里停止后，原题恰好还需要某个素数在下一层只在一侧留下单点。只证明下降不能保证这个结论。放开全表大小时有两组真实不交区间，连所有联合余数都相同，但单向整除不同。加回大小条件，两个一次矩就能恢复端点，不能沿用这个反例。

[附文](erdos677-read-masks.md)证明单点与最长同余类的二分，给出不做周期校正的精确适用条件及任意高障碍。下文不需先读附文。

## 1　从端点而非第二组解出发

设 $n=k-1\ge1$，早段 $(x,x+k]$、晚段 $(y,y+k]$ 的右端点为 $t=x+n+1,\ s=y+n+1$，原题有 $t\le y$。倒序编号 $I=\{0,\ldots,n\}$。下标 $t$ 表示右端点。写
$$
\begin{aligned}
L&=\operatorname{lcm}(1,\ldots,n),&
M_t&=\operatorname{lcm}_{i\in I}(t-i),&
D_t&=M_t/L,\\
h_i(t)&=\gcd(t-i,L),&
R_i(t)&=(t-i)/h_i(t),&
Q&=\gcd(D_t,D_s).
\end{aligned}
$$
每个 $d\le n$ 在整段中至少有一个倍数，故 $L\mid M_t$。对 $i\ne j$，$\gcd(t-i,t-j)\mid |i-j|\mid L$。按素数分层，$R_i(t)$ 两两互素且 $D_t=\prod_i R_i(t)$。取 $L_{k-1}$ 可以把所有只落在一个位置上的高层都保留下来，包括 $k$ 本身是素数幂时的那层。这里的 $Q$ 是两段最小公倍数的公因数除以 $L$，不是旧文中未除低层的 $G$。

在节点 $0,\ldots,n$ 上读整数向量 $u$，令
$$
\begin{aligned}
 A_i(t)&=\sum_{h=0}^n (-1)^{\max(h-i,0)}\binom th\binom hi
       =(-1)^{n-i}\binom ti\binom{t-i-1}{n-i},\\
 c_i(t)&=|A_i(t)|,\qquad E_t(u)=\sum_i A_i(t)u_i.
\end{aligned}
$$
第二个表达式只在 $t>n$ 使用。交换求和、用二项式反演得到
$$
 E_t\left(\binom{\cdot}h\right)=\binom th\quad(0\le h\le n),
 \quad \sum_i A_i(t)=1,\quad A_j(i)=\mathbf1_{i=j}.
$$
因此 $E_t$ 是整数值的多项式插值。这里使用 [ReadBase](../LeanSmallProblems/Erdos677/ReadBase.lean)。$c_i$ 也是[较早的跨段展开](erdos677-gcd.md)中的删一项二项式乘积。

**单点与整段的最大模数。** 对正整数 $d$，
$$
\begin{aligned}
(\forall u,\ E_t(u)\equiv u_i\bmod d)&\iff d\mid R_i(t),\\
(\forall u,v,\ E_t(uv)\equiv E_t(u)E_t(v)\bmod d)&\iff d\mid D_t. \tag{1}
\end{aligned}
$$
第一行在二项式基上就是 [JetExact.shift_iff](../LeanSmallProblems/Erdos677/JetExact.lean)。利用和为一，等价于 $d$ 整除除 $i$ 外的所有系数。因而
$$
\gcd_{j\ne i} c_j(t)=R_i(t),\qquad A_j(t)\equiv\mathbf1_{i=j}\pmod{R_i(t)} .
$$
第二行的充分性从第一行逐位置合并。必要性用两个不同的单位向量可得 $d\mid A_i A_j$ 对所有 $i\ne j$ 成立。对每个 $p^a\mid d$，总和为一给出某个 $p\nmid A_i$，所以 $p^a$ 整除全部其余项。故 $p^a\mid R_i$。见 [ReadLocal](../LeanSmallProblems/Erdos677/ReadLocal.lean) 与 [ReadMass](../LeanSmallProblems/Erdos677/ReadMass.lean) 的 `pair_iff`、`whole`。把成对乘积条件解释成任意向量的乘法性这一步是纸笔推论。

## 2　所有删项的校正倍数恰好编码哪个变量

记 $P_t=\prod_{i=0}^n(t-i)$，采用 [PascalPeak](../LeanSmallProblems/Erdos677/PascalPeak.lean) 的周期系数
$$
T_x=\frac{n!}{P_t/M_t},\qquad M_t=T_x (n+1)\binom t{n+1}.
$$
注意 $T$ 以起点编号。定义整数
$$
 W_i(t)=\frac{c_i(t)R_i(t)}{D_t}.
$$
每个 $R_j$ 在 $j\ne i$ 时都整除 $c_i$，故它是正整数。并且 $(R_i,c_i)=1$。由二项式公式
$$
 (t-i)c_i(t)=(n+1)\binom t{n+1}\binom ni
$$
消去整段乘积后得到
$$
 \boxed{\quad W_i(t)h_i(t)T_x=L\binom ni,\qquad
 c_i(t)=\frac{D_t}{R_i(t)}\,W_i(t).\quad}                            \tag{2}
$$
$h_i$、$T_x$ 都只依赖 $x\bmod L$，故 $W_i$ 也如此。

**逆向没有损失。** 令 $K_i=L\binom ni/W_i$。任意相邻两项给出 $\gcd(K_i,K_{i+1})=T_x$，因为相邻的两个 $h$ 互素。于是所有 $h_i=K_i/T_x$ 都能恢复。对每个 $1\le d\le n$ 取 $i=t\bmod d$，此时 $d\mid h_i$。另一段若有相同 $h_i$，就有 $s\equiv i\equiv t\bmod d$。所以
$$
 \big(W_i(t)\big)_{i\in I}=\big(W_i(s)\big)_{i\in I}
 \quad\Longleftrightarrow\quad x\equiv y\pmod L .                    \tag{3}
$$
当 $x<y$ 且 $M_t=M_s$ 时，每对相邻 $K$ 的公因数都严格下降，但所有位置读到的都是同一个 $T_y<T_x$。不能把这些下降相加当成独立矛盾。见 [ReadScale](../LeanSmallProblems/Erdos677/ReadScale.lean) 的 `phase`、`periodic` 和 [ReadPhase](../LeanSmallProblems/Erdos677/ReadPhase.lean) 的 `two`、`unequal`、`complete`。

**任意删项。** 对 $S\subseteq I$ 写 $D_t(S)=\prod_{i\in S}R_i(t)$。用 $S$ 外面的数据读 $S$，得到
$$
 \gcd_{j\notin S} c_j(t)=D_t(S)\gcd_{j\notin S} W_j(t).              \tag{4}
$$
令 $B$ 是左边。对 $j\notin S$，$B$ 与 $R_j$ 互素。于是 $B$ 整除 $D_tW_j$ 后可消去整个 $D_t(I\setminus S)$，得到 $B\mid D_t(S)W_j$。反向整除由 (2) 直接得到。空集的公因数按零计算，只有 $S\ne I$ 时可作除法。见 [ReadMix](../LeanSmallProblems/Erdos677/ReadMix.lean)。特别地，两半的跨度都不超过 $\lceil k/2\rceil$ 时，两个校正因子恒为一，[附文](erdos677-read-masks.md)说明了原因。

**两个位置也能读全段。** 对任意 $i\ne j$，都有
$$
 \operatorname{lcm}(c_i,c_j)=D_t\,\operatorname{lcm}(W_i,W_j).         \tag{5}
$$
因为 $R_i\mid c_j,\ (R_i,c_i)=1$，左边也是 $c_iR_i$ 和 $c_jR_j$ 的公倍数。再用 (2) 即得。故已知低层相位时，不需要为高层另找大量位置。相位未知时，直接去掉右边的校正因子可能出错，见附文。

## 3　任意多层最大公因数和最小公倍数

令 $F$ 由非空有限次取公因数、最小公倍数组成，叶子取自正整数向量 $v$，也允许只读一个叶子。对任意正整数 $q$，写 $\delta_q(a)=a/\gcd(a,q)$。逐素数看，$\min(v_p(a),v_p(q))$ 和 $\max(v_p(a)-v_p(q),0)$ 都保持有限非空最大、最小。因此
$$
 F(v)=F\big((\gcd(q,v_i))_i\big)\,F\big((\delta_q(v_i))_i\big).       \tag{6}
$$
取 $q=D_t$。由 (2) 和 $(R_i,c_i)=1$ 得
$$
 \gcd(D_t,c_i)=D_t/R_i,\qquad\delta_{D_t}(c_i)=W_i.
$$
定义 $S_F$ 为满足如下条件的位置 $i$。输入全为 1，但在 $i$ 处置 0，把公因数解释为最小、最小公倍数解释为最大，$F$ 的值仍为 1。每个 $p\mid D_t$ 只在一个 $R_i$ 上出现。于是
$$
                   F(c(t))=D_t(S_F)\,F(W(t)).                       \tag{7}
$$
这给出 (4)、(5) 的共同结构。$S_F$ 只取决于运算式，$F(W(t))$ 只取决于相位。

**两段的联合版本。** 若 $D_t=D_s=Q$，定义
$$
 U_{ij}=\gcd(R_i(t),R_j(s)).
$$
对取自两段的任意 $F$，用同样的 0、1 规则，但同时把早段的 $i$ 和晚段的 $j$ 置零，保留输出为 1 的格子，组成 $B_F$。则
$$
 F(c(t),c(s))=\left(\prod_{(i,j)\in B_F}U_{ij}\right)F(W(t),W(s)).    \tag{8}
$$
每个 $p\mid Q$ 在两段各有唯一的提供者，故在这两个位置以外，第一因子中的素数指数都等于 $v_p(Q)$。这证明了 (8)，没有把不同素数的提供者合并为同一整行。

若仅有 $Q=\gcd(D_t,D_s)$，(8) 的高层乘积仍正确，但周期部分须把早段的 $W_i(t)$ 换成
$$
 \widehat W_i(t)=\delta_Q(c_i(t))
 =W_i(t)\frac{D_t/Q}{R_i(t)/\gcd(Q,R_i(t))}                          \tag{9}
$$
并同样替换晚段。按每个素数的唯一位置可证 (9)。这还说明，当 $k\ge2$ 时，$\widehat W(t)=W(t)$ 当且仅当 $D_t=Q$。若有额外素数层，它会在提供者以外的所有位置留下因子。

[ReadFormula](../LeanSmallProblems/Erdos677/ReadFormula.lean) 核验了原子分解、(6) 以及单段代入后的两个因子，采用若干组先取最小公倍数再取公因数的形式。用分配律把任意嵌套改成此形式、(7) 的布尔解释及 (8)、(9) 为纸笔推论。这里没有断言带加减或乘积的任意表达式仍有这个性质。例如 $n=1,\ c=(t-1,t)$，两项和 $2t-1$ 不可能恒等于某个固定位置子集的 $R_i$ 乘积再乘只依赖模 $1$ 相位的常数。

## 4　任意整数矩阵的全部同余由哪一张表决定

两段即使不等长也可以分别按各自的 $n,m$ 定义。令
$$
 U_{ij}=\gcd(R_i(t),R_j(s)),\quad
 Q=\prod_{ij}U_{ij},\quad
 J(f)=\sum_{ij} A_i(t)A_j(s) f_{ij}.
$$
格子两两互素，允许为一。不同长度时这里的 $Q$ 是各自除去本段低层之后再取的公因数。由 (1)，
$$
\begin{aligned}
 J(f)&\equiv f_{ij}\pmod {U_{ij}},\\
 J(f)\equiv J(g)\pmod Q &\iff \forall i,j,\ U_{ij}\mid f_{ij}-g_{ij},\\
 \gcd(Q,|J(f)|)&=\prod_{ij}\gcd(U_{ij},|f_{ij}|),\\
 \gcd(D_t(S),D_s(T))&=\prod_{i\in S,j\in T}U_{ij}.                   \tag{10}
\end{aligned}
$$
反向也精确，取只在一个格子上为零、其余为一的 $f$，第三行就给出该格。所有模 $Q$ 的读数和带位置的公因数表互相决定。联合任意多组权重、取任意交叠矩形或重复细分，都无需重新选择提供者。

两列二值标记 $u,v$ 给出 $f_{ij}=u_i-v_j$，于是
$$
 J(f)=E_t(u)-E_s(v),\quad
 \prod_{u_i\ne v_j}U_{ij}=\frac{Q}{\gcd(Q,|E_t(u)-E_s(v)|)}.          \tag{11}
$$
[ReadJoint](../LeanSmallProblems/Erdos677/ReadJoint.lean) 的 `compare`、`measure`、`rectangle` 及 [ReadCuts](../LeanSmallProblems/Erdos677/ReadCuts.lean) 的 `agreement` 核验了以上等式的最小公倍数写法。二值情形也由研究交流中的另一条独立推导得到。取同一 $k$，若把 $L$ 改成 $L_k$，直接把各格整除式降模，乘积相应改成 $\gcd(M_t,M_s)/L_k$。不能混用两种归一化下的乘积。

### 共同部分何时不足，何时已经足够

任取 $t>n$，令 $s=t+M_t,\ r=t+M_s$。三段依次不交，因为 $M_t\ge t$、$M_s\ge s$。则
$$
 M_t\mid M_s,\qquad M_s\nmid M_r,\qquad
 \gcd(M_t,M_s)=\gcd(M_s,M_r)=M_t .
$$
第一项来自平移，第三项来自 $r\equiv t\bmod M_s$，而 $M_s\ge s>M_t$。由于 $M_t=LD_t$，沿其倍数平移保持所有二项式系数模 $D_t$ 的值。两对 $(t,s)$、$(s,r)$ 对每个整数矩阵 $f$ 的读数模 $D_t$ **完全相同**。由 (10)，连整张高层格子表也一致。[ReadAlias.twins](../LeanSmallProblems/Erdos677/ReadAlias.lean) 给出精确构造。两对的相等命题都为假，变化的是单向整除。

这个例子**不能**越过全表大小。若 $x+k\le y$ 且
$$
              P_s\le n!\gcd(M_t,M_s)=n!LQ,                           \tag{12}
$$
则由 $P_s=n!s\binom{s-1}n$ 和 [Height.double_lcm](../LeanSmallProblems/Erdos677/Height.lean) 得
$$
       2s\le Q,\qquad J((i)_{ij})\bmod Q=t,\quad J((j)_{ij})\bmod Q=s. \tag{13}
$$
相等必满足 (12)。[ReadBudget](../LeanSmallProblems/Erdos677/ReadBudget.lean) 已核验 (13)。所以在真正需要研究的范围内，带位置的共同表足够判定给定输入。要证明原题，仍须证明从任何这类表恢复出的端点不能使两段都没有额外素数层。用同一张表在几种表示下恢复同一对端点，不能由此导出矛盾。

## 5　把停止点用一个精确的命题写出来

对 $q\mid Q$，记 $B(t,q,p)$ 表示在模 $p^{v_p(q)+1}$ 下，$A_i(t)$ 仅有一个非零位置。由[附文](erdos677-read-masks.md)的二分，
$$
                   B(t,q,p)\iff qp\mid D_t.                         \tag{14}
$$
若不成立，非零位置包含整个最长同余类。成立时 $p\le t$。从任意正因数 $q\mid Q$ 出发，只在两侧同时满足 (14) 时替换 $q\gets qp$。有如下完整分类。

* $q\ne Q$ 时一定还有这样的素数。每一步 $Q/q$ 严格下降，至多 $\lfloor\log_2(Q/q_{\rm initial})\rfloor$ 步。
* $q=Q$ 时不存在使两侧同时成立的素数。此时**任一侧还有一次单点**就排除相等。恰好有
$$
 M_t\ne M_s\quad\Longleftrightarrow\quad
       \exists p\ {\rm prime},\ B(t,Q,p)\ \lor\ B(s,Q,p).             \tag{15}
$$
* 如果所有素数在两侧都留下最长类，所得正是相等。没有证明不相交和 (12) 会迫使 (15) 右边成立。实际走到 $Q$ 是有限算法，对所有合法输入都不能双侧同时停止是另一条命题。

[ReadStop](../LeanSmallProblems/Erdos677/ReadStop.lean) 的 `test`、`bounded`、`strict`、`both`、`interval` 核验了 (14)、下降、停止点和 (15)。$k=1$ 由原文件的 `erdos_677_k_one` 直接解决。本轮未用外部定理承诺所有输入都能被排除。

## 6　对原题下一步的影响

分组可以彻底分类，已知周期时任意两个位置就能还原 $D_t$。但是 (7)、(8) 说明，继续增加此类分组只能改变读取哪一部分已有因子，以及读到哪个周期倍数。哪怕保留全部整数权重，(10) 确定的也是模 $Q$ 的结果。应另查普通整数大小和同一个间距对所有方向的约束。

[割与斜线的供给检验](erdos677-read-cuts.md)进一步说明，割下界和每条直线的大小上界可同时通过，单靠这些不等式也没有闭合。尚值得检验的是实际有符号差值的整数商。令 $d=s-t$，$C_a=\prod_{i-j=a}U_{ij}$，则 $C_a\mid d+a$，不仅是 $C_a\le d+a$。若 $z_a=(d+a)/C_a$，任意两条线必须同时满足 $C_a z_a-C_b z_b=a-b$。在引入更多割之前，应先检验这些商共享同一个短代表是否会强迫某侧还有额外层。该问题尚未解决。

## 7　核验范围

本稿、[删项附文](erdos677-read-masks.md)及[割的附文](erdos677-read-cuts.md)区分机器核验和纸笔推论。本轮由用户确定研究方向与闭合性要求，Codex 推导、实现和核验。研究交流中关于割的启发与边界另见相应附文。复用了项目原有的二项式平移、周期损耗、素数层和高度引理以及 Mathlib 的 Kummer 公式。未做数值枚举，不主张首创。

新增 20 个 Lean 模块，124 条引理和定理。独立执行 `lake build LeanSmallProblems.Erdos677.All` 通过。逐条 `#print axioms`，123 条只依赖 `propext`、`Classical.choice`、`Quot.sound`，一条仅依赖 `propext`，没有 `sorryAx`。用 `lmcp` 运行 Lean LSP MCP 的 `lean_diagnostic_messages`，新增文件和汇总均成功返回完整空诊断。退出清理有 `Event loop is closed` 提示，已核对全部请求和返回记录。原题[第 64 行](../LeanSmallProblems/Erdos677.lean#L64)仍有 `sorry`。
