# Erdős 677　共同间距、混合乘积与逐行拼接

2026-12-29。接[整段插值](erdos677-reads.md)末节和[割与斜线](erdos677-read-cuts.md)。用户提出从多条方法共同保留的信息反查闭合性，本轮由 Codex 推导和实现。**原题仍未解决。**

设 $k\ge1,\ d\ge k,\ x\ge0,\ y=x+d$。以下用早段作行，位置从 1 开始。记
$$
 L=L_k=\operatorname{lcm}(1,\ldots,k),\quad
 M_t=\operatorname{lcm}_{i=1}^k(t+i),\quad P(t)=\prod_{i=1}^k(t+i),\quad
 \ell_t=P(t)/M_t,\quad D(a)=a/(a,L).
$$
$\ell_t$ 为已知周期损耗，可从各项与小整数的公因数计算，见 [Period.loss](../LeanSmallProblems/Erdos677/Period.lean)。这里 $L$ 取到 $k$，与上一轮倒序插值保留到 $k-1$ 的归一化有别。

**三项结果。**

1. 所有斜线商共用同一个最短正间距，逐条斜线甚至能用这个间距在同一短带内各自兑现，整表仍可能没有共同起点。见[纸笔构造](erdos677-quota-model.md)。这回答了上轮留下的放松模型问题。
2. 给定目标表，固定相位，早段满足 $G_*\le M_x<2G_*$，晚段满足 $M_{x+d}<2G_*$。只要每一行分别能在这些限制下兑现，所有见证自动重合，两段最小公倍数都等于 $G_*$。每次联查 $k$ 格足够，在这套检验中对固定 $k\ge3$ 不能统一降到 $k-1$。上界为 Lean 证明，下界为纸笔定理 A。若要求损耗严格增加，纸笔定理 B 只排除了降到 $k-2$。
3. 还可完全去掉表、指定间距和固定相位。把两段放在某个切点的两侧，每侧独立选各位置的起点。只固定该侧损耗和两侧共享的目标整数，混合乘积的一条整除就强迫同侧所有起点相等。该等价归约已用 Lean 核验。它没有证明这样的目标整数不存在。逐行先取最小公倍数的放松即使要求目标确为连续乘积仍可误判，详见附文第 9 节。

## 1　为什么逐项独立选择也能拼回同一个参数

**混合乘积定理。** $S$ 是非空有限集，允许的参数构成线性序的任意子集。对 $i\in S$，$v_i(t)$ 是在该子集上严格递增的正整数函数。设 $A>0,\ r\ge0$ 为整数，所有允许的 $t$ 满足
$$
                       rA\le F(t):=\prod_{i\in S}v_i(t)<(r+1)A .       \tag{1}
$$
从允许集为每个 $i$ 独立选择 $t_i$。若 $A\mid\prod_i v_i(t_i)$，则存在 $t$ 使全部 $t_i=t$，且 $F(t)=rA$。

证明只需比较最小见证 $a$ 和最大见证 $b$：
$$
           rA\le F(a)\le\prod_i v_i(t_i)\le F(b)<(r+1)A.
$$
中间的混合乘积只能是 $rA$。所以 $F(a)$ 也为 $rA$，只要任一坐标使用了更大的参数就会严格增加，矛盾。特别地，可以给各位置分配 $a_i$，$\prod a_i=A$，让第 $i$ 项单独验证 $a_i\mid v_i(t_i)$ 和任意附加条件。不需要 $a_i$ 两两互素。见 [QuotaMix.force、agree、gather](../LeanSmallProblems/Erdos677/QuotaMix.lean)。

**界限为何有用。** 对 $r=1$，上下两端即使只放宽一个任意小的固定比例，一般原理也会失效。取 $k\ge2$，参数集 $\{s,s+1\}$，$v_i(t)=t+i$。前 $k-1$ 项分配 $a_i=s+i$，最后一项 $a_k=(s+k+1)/j$，取 $j=1$ 或 $2$，选任意大的 $s$ 使 $j\mid s+k+1$。各项分别有见证，没有共同见证，因为第一项只能取 $s$，末项只能取 $s+1$。对 $A=\prod a_i$，
$$
            \frac{P(s)}A=j\frac{s+k}{s+k+1},\qquad
            \frac{P(s+1)}A=j\frac{s+k}{s+1}.
$$
$j=1$ 说明下端的作用，$j=2$ 说明上端的作用。此例为纸笔计算，只针对抽象拼接，未要求距离窗口和另一侧。若去掉严格递增，常值函数允许见证不同，附加条件还可让它们必须不同。

## 2　只让两侧共享一个目标整数

固定任意起点限制 $T$。对整数 $G>0$，设 $\mathcal E_k(G,T)$ 表示存在整数 $e>0$ 和**各自独立**的 $t_1,\dots,t_k\in T$，满足
$$
 \ell_{t_i}=e,\qquad eG\le P(t_i)<2eG\quad(1\le i\le k),\qquad
                        eG\mid\prod_{i=1}^k(t_i+i).                    \tag{2}
$$
这里只从真实段各取一项。应用 (1) 的 $v_i(t)=t+i$，得到 $t_i=t$ 且 $P(t)=eG$，故 $M_t=G$。反向由常值选择成立。对任意正整数 $r$，若改用 $[reG,(r+1)eG)$，最后的除数仍为 $eG$，结论改为 $M_t=rG$。

于是对全部 $k\ge1$，存在原题碰撞当且仅当
$$
 \exists b,G,\quad \mathcal E_k(G,\{t:t+k\le b\})\quad\text{且}\quad
                     \mathcal E_k(G,\{t:b\le t\}).                     \tag{3}
$$
左右的 $e$ 可不同。分界 $b$ 专用于不交条件，早段最晚到 $b$，晚段最早从 $b+1$ 开始。两侧没有联立指定间距，没有要求最先选出的各项来自同一段，亦无须预先分派同一个素数在另一侧落在哪个位置。[QuotaSides](../LeanSmallProblems/Erdos677/QuotaSides.lean) 的 `force`、`criterion`、`separate`、`original` 核验了这些量词。给定 $e,G$，(2) 的最后一条还等价于能把 $eG$ 分配成 $a_i\mid t_i+i$ 的乘积，按素数分派指数即可（纸笔）。

特别要限制这一压缩的解释。**同侧各项之间仍有一次完整的乘积整除。** 单独知道每个素数在某一位置的某次试验可以得到，并不能据此把全部素数同时放进 (2)。定义 (2) 的价值在于不必先处理矩阵的对应、步长的拼接及两侧的共同间距，且在原来极窄的取等高度外给出了允许独立取项的精确空间。用 `criterion` 把 (2) 改写回是否存在一段最小公倍数为 $G$，只能得到原题。

## 3　从同一个短间距能读到什么

给定目标表 $U_{ij}$，各格正且两两互素，记 $Q=\prod_{ij}U_{ij},\ G_*=LQ$。**不假设**格子与 $L$ 互素。实际高层 $V_{ij}=D(\gcd(x+i,x+d+j))$。坐标集合 $S$ 兑现指其中每格 $U_{ij}\mid V_{ij}$。写 $C_a=\prod_{j-i=a} U_{ij}$。有
$$
   V_{ij}=\gcd\big(D(x+i),D(d+j-i)\big),\qquad
   C_a\mid D(d+a) \quad\text{（全表兑现时）}.                         \tag{4}
$$
因为 $D$ 与取最大公因数交换，约去低层之前可先作差。固定一行 $i$，在全部右侧整除成立后，这一行的全部检查严格等价于
$$
                    R_i:=\prod_j U_{ij}\ \mid\ D(x+i).                 \tag{5}
$$
见 [QuotaLine](../LeanSmallProblems/Erdos677/QuotaLine.lean) 的 `gap`、`local_iff` 和 `all_paid`。固定相位的同余在 `local_iff` 两侧都保留。约去低层很重要。例如 $L=6$，$2\mid6$ 但 $2\nmid D(6)$。

若只看 $U_{ij}\mid d+j-i$，它等价于全部 $C_a z_a=d+a$ 共用此 $d$。设 $s,t$ 分别是满足 $U_{ij}\mid s+i,\ U_{ij}\mid t+j$ 的模 $Q$ 标准代表。上述条件精确等价于
$$
                              (s+d)\bmod Q=t .                           \tag{6}
$$
这是把两处起点消去后余下的一个同余。$d$ 短不能保证 $s$ 短。若格子还与 $L$ 互素，则任给相位 $L\mid x+l$，每个长 $LQ$ 的整数带都能实现这些整除。见 [QuotaGap](../LeanSmallProblems/Erdos677/QuotaGap.lean) 的 `quotients`、`eliminate`、`project`。对仅含格子两两互素的版本，前两步可在辅助模数 $1$ 上使用。上篇的[对角线商](erdos677-diagonal.md)还区分了保留低层时的商，不能把它们直接当成 $z_a$。

研究交流中另有独立工作从短间距可编码的表数研究同一现象，允许不同子集更换间距，给出整表最小间距过大的模型。本轮[互补构造](erdos677-quota-model.md)把这一自由度也拿掉，提前固定全部格子的同一个最短间距。两种模型失效处不同。

## 4　完整一行何时足够

固定 $d$、相位 $L\mid x+l$ 和任意另加的范围或条件 $T$。同一相位上
$$
             v_i(x)=D(x+i),\qquad L\prod_i v_i(x)=M_x.                \tag{7}
$$
第一式中的分母在相位内不变，所以 $v_i$ 严格递增。第二式由高于 $L$ 的每层只有一处命中得到。Lean 复用了 `Height.edges` 和 `Signal.full_mass`，令两段相同，见 [QuotaAxis](../LeanSmallProblems/Erdos677/QuotaAxis.lean)。

**整行定理。** 若对每个 $i$ 都存在 $x_i\in T$，满足指定相位、
$$
       G_*\le M_{x_i}<2G_*,\qquad M_{x_i+d}<2G_*                       \tag{8}
$$
并在 $(x_i,x_i+d)$ 上兑现该行全部格子，则必有同一个 $x\in T$ 兑现全表，且 $M_x=M_{x+d}=G_*$。

由 (5) 有 $R_i\mid v_i(x_i)$，$\prod R_i=Q$。在 (1) 取 $A=Q,\ r=1$，由 (7) 得所有 $x_i=x$ 且 $M_x=G_*$。全表兑现后
$$
          G_*\mid L\prod V_{ij}(x,d)=\gcd(M_x,M_{x+d}).
$$
晚段为 $G_*$ 的正倍数且严格小于其两倍，故也相等。反过来，真实碰撞直接取实际高层为目标表，每一行均有同一个见证。检验 (8) 可以只用 $P(t)$ 和 $\ell_t$ 做，不必先确定完整共同部分。

[QuotaRows.glue](../LeanSmallProblems/Erdos677/QuotaRows.lean) 核验了 (8) 首个范围换成 $[rG_*,(r+1)G_*)$ 后的整行拼接，`recover` 和 `criterion` 核验 $r=1$ 加晚段上界后的结论与原题双向归约。适用于全部长度和高度。固定了 $d$ 时不必另检验两侧位置相对顺序，$d\ge k$ 已保证不交。

### 少一侧下界时的另一条拼接法

若不用 $G_*\le M_x$，但保留
$$
                        P(x+d)\le(k-1)!\,G_*,                        \tag{9}
$$
可选行积最大的一行 $i$。有
$$
       (x+d+1)^k\le (k-1)!LQ\le L^k Q\le (LR_i)^k.
$$
同一相位下两个见证 $x\le x'$ 均兑现 $S$，则
$$
                   L\prod_{z\in S}U_z\mid x'-x.                      \tag{10}
$$
即使 $U_z$ 与 $L$ 共享素数也成立。对 $z=(i,j)$，两端的 $(x+i,L)=(x'+i,L)=g$。于是 $gU_z\mid x'-x$，而 $U_z$ 与 $L/g$ 互素，所以 $U_z\mid(x'-x)/L$。最后用各格两两互素。由此第 $i$ 行锁定了唯一可能的 $x$。若它同任一附加格共同兑现，也就实现了全表。加上两侧 $M<2G_*$ 即强制相等，碰撞反向自动满足 (9)。参见 [QuotaRow](../LeanSmallProblems/Erdos677/QuotaRow.lean)、[QuotaStrong](../LeanSmallProblems/Erdos677/QuotaStrong.lean)、[QuotaOriginal](../LeanSmallProblems/Erdos677/QuotaOriginal.lean)。其中 `QuotaOriginal.glue` 对指定的最大行即可，`criterion` 用所有行写成等价式。$k+1$ 在此只给上界。

大小法比较整体乘积的离散倍数，周期法比较两个见证相差的最小正步长。后者不需要每项随参数单调，前者不需要某个子集的周期超过带宽。这解释了两个证明为什么能解决同一个拼接问题，又为什么不能无条件互换。

### 一般格集的临界带

若格子都与 $L$ 互素，记 $B_S=L\prod_S U_{ij}$。只看 $L\mid x+l$ 和早段各格的 $U_{ij}\mid x+i$，长 $B_S$ 的任意整数带里均有且仅有一解。取任意有限格集族 $\mathcal F$，若 $r>|\mathcal F|$，且每个 $B_S$ 要么不超过 $B$，要么至少 $rB$，则在任意 $r$ 个首尾相接的长 $B$ 的带中，存在同一个带，恰好容纳全部 $B_S\le B$ 的格集。因为每个大周期至多封住一个带。见 [QuotaBand](../LeanSmallProblems/Erdos677/QuotaBand.lean) 和 [QuotaMask.threshold](../LeanSmallProblems/Erdos677/QuotaMask.lean)。[附文](erdos677-quota-model.md)给出固定 $d$ 后还能排掉所有额外高层的算术实现。

## 5　固定间距，省掉整张表

对 $d\ge k$ 取
$$
 H_i=\operatorname{lcm}[d+1-i,d+k-i]=M_{d-i}.
$$
按 [SpectrumMirror.forward](../LeanSmallProblems/Erdos677/SpectrumMirror.lean)，$x+i\mid M_{x+d}$ 等价于 $x+i\mid H_i$。这里复用的是共同平方推导的**一个方向**，无须同时指定另一端的镜像配对。

**窗口判据。** 给定任意起点条件 $T$，存在 $x\in T$ 使 $M_x=M_{x+d}$，当且仅当能从各窗口挑出正因子 $a_i\mid H_i$，令 $A=\prod a_i$，使每个位置分别有 $t_i\in T$ 满足
$$
 \begin{aligned}
          &a_i\mid t_i+i,\qquad A\le P(t_i)<2A,\\
          &\ell_{t_i} P(t_i+d)<2\ell_{t_i+d}P(t_i).                  \tag{11}
 \end{aligned}
$$
最后一条只比较两侧的大小，未要求相等。由 (1) 先得到所有 $t_i=x$ 且 $P(x)=A$。各整除商均为正，乘积为一，故 $a_i=x+i$。于是 $M_x\mid M_{x+d}$，而 (11) 要求 $M_{x+d}<2M_x$，故相等。反过来取 $a_i=x+i$。没有预设 $(a_i,a_j)=1$，也没有任何相位限制。见 [QuotaWindow.criterion](../LeanSmallProblems/Erdos677/QuotaWindow.lean)。

**固定总积的加强。** 还能把给定 $A$ 后的搜索再拆开。定义
$$
 \mathcal B_i(A)=\{a\ge 1: a\mid H_i,\ \exists t\in T,\ a\mid t+i,\quad
                 A\le P(t)<2A,\ M_{t+d}<2M_t\}.
$$
若 $A\mid\prod_i a_i$ 且每个 $a_i\in\mathcal B_i(A)$，拼接仍给出 $P(x)=A$，而 $\prod_i a_i\mid P(x)$ 自动把整除收紧为取等。反过来，给定 $P(x)=A$ 的碰撞可取 $a_i=x+i$。[QuotaChoice.saturate、fixed](../LeanSmallProblems/Erdos677/QuotaChoice.lean) 已核验。这一步每个位置只选**一个**因子。

若先把各位置的全部可能值分别取最小公倍数，再把它们相乘，可能混合不同起点的见证。[附文](erdos677-quota-model.md)第 8 节在同一个最短间距模型里给出严格反例。第 9 节进一步给出独立的真实窗口族，连 $A=P(t)$、$1<M_{t+d}/M_t<1+\epsilon$ 和同一低层相位都能保留。每行都能指定一个高层整数，它的全部真因子分别有见证，合并通过，但各行只选一个值必失败。后一个证明依赖素数定理，位于已排除的二倍带，两个构造没有合并。

## 6　闭合性与下一步

| 检验 | 已证明的结论 | 尚未证明 |
| --- | --- | --- |
| 固定 $d$ 的所有斜线商 | 精确决定差值的剩余类。附文说明最小代表可以很短 | 真实短起点必不存在 |
| (8) 的分组试验 | 一次联查一行足够。放松模型中少于一行的全部试验可同时通过 | 每个候选表至少有一行失败 |
| (11) 的窗口 | 固定 $k,d$ 时 $A$ 只需取 $\prod_i H_i$ 的因子，$P(t)<2A$ 给出有限上界 | 有限清单一定为空，或 $k,d$ 任意变化时有良基下降 |
| (3) 的两侧 | 任意 $k$ 的同侧起点由混合乘积强制统一 | 不交两侧不可能共享一个满足 (2) 的 $G$ |

现有拼接消除了“不同位置必须恰好选择同一起点”的要求，却没有消除共同乘积的整除。为避免回到逐格加条件，下一项直接检验如下问题。固定 $k,d,A$，让各位置先从 $\mathcal B_i(A)$ 各选一个值。记
$$
        J(A)=\max_{a_i\in\mathcal B_i(A)}
                  \gcd\!\left(A,\prod_i a_i\right)
$$
（有空集则置零，$A>0$）。$J(A)=A$ 精确等价于 (11) 在这个 $A$ 下有解。**单独定义 $J$ 没有带来排除。** 可先检验是否能利用 $H_i,H_{i+1}$ 只差首尾两项，证明一个位置为了覆盖某个素数的完整幂，必然放弃另一个没有替代来源的完整幂。要保留同一位置的联合取值，必须有独立证据保证至少一次冲突。若只证明某些窗口有多个不同选择，或各个素数单独可行，无法说明 $J(A)<A$。尚无这样的统一冲突证明。

## 7　核验与来源

新增 14 个 Lean 模块、70 条引理和定理。除上文链接外，[QuotaJump](../LeanSmallProblems/Erdos677/QuotaJump.lean) 核验附文的跨行下界。`lake build LeanSmallProblems.Erdos677.All` 通过。逐条检查 `#print axioms`，68 条只用 `propext`、`Classical.choice`、`Quot.sound`，两条仅用 `propext`，未使用原猜想或新增公理。用 `lmcp` 调用 Lean LSP MCP 的 `lean_diagnostic_messages` 对新增模块和汇总做完整诊断，均返回成功、非部分、未超时且无诊断项。退出清理有 `Event loop is closed`，已逐一核对请求、返回和声明清单。构造的完整渐近论证、抽象端点反例、附文两种合并反例的构造及第 6 节的研究方向均为纸笔部分。原题[第 64 行](../LeanSmallProblems/Erdos677.lean#L64)仍有 `sorry`。

检索了本仓库、Mathlib、formal-conjectures 的 677 题面与 open-math-agents 的相关局部证明。复用了上面注明的项目结果、[ShiftLevels.meet](../LeanSmallProblems/Erdos677/ShiftLevels.lean)、[Literature.consecutive](../LeanSmallProblems/Erdos677/Literature.lean) 和 Mathlib 的有限乘积、同余及中国剩余定理。`Literature` 文件中与文献显式界有关的条件输入没有用于这里的证明。光滑构造的文献与额外输入见附文。未做数值枚举，未作优先权判断。
