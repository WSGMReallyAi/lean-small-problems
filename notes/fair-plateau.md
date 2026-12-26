# 从整条帕累托前沿同时选出所有主人

[任意供给下的换包等式](fair-balance.md) · [联合需求](fair-domain.md) · [原问题的系数域](fair-affine.md) · [选点定理](../LeanSmallProblems/FairPlateauMain.lean) · [交叉限制](../LeanSmallProblems/FairPlateauCross.lean)

## 任意物品数的共同下限与强制等号

原问题的偏好不变。人数 $n>0$ 有限，物品数 $m\ge n$，每人预算 $K_i\ge1$，严格递增，不可比的包可以并列。每份目标包各有一个供所有人共用的删除集，删去的物品只影响比较。以下是**无解的必要条件**，也适用于 $m>n+2k$。

若无完整、全局 PO 且满足统一删除条件的分配，则存在 $n$ 行完整全局 PO 分配 $X^i$，其中第 $i$ 行的 $B_i=X^i_i$ 是失败包。记
$$
h_j=\min_r u_j(X^r_j),\quad S(Y)=\{j:u_j(Y_j)>h_j\},\quad S_i=S(X^i).
$$
每个 $h_j>u_j(\varnothing)$。每行有一个人 $a_i\notin S_i$，只要可行分配 $Y$ 满足所有下限 $h_j$ 并且 $S_i\subseteq S(Y)$，就有
$$
u_{a_i}(Y_{a_i})=h_{a_i},\qquad \mathrm{Free}(Y)=\varnothing.
$$
**所有人、所有行**的真子包 $A\subsetneq X^i_j$ 都有 $u_j(A)\le h_j$。因为若真子包仍严格超过下限，就可把剩下物品留空，违反上一条。这里允许 $S_i$ 内的人从实际效用降到任何仍超过下限的水平。$a_i$ 可以与 $i$ 不同，也不要求各行的 $a_i$ 互异。下限向量自身只记录各人的数值，取得这些最小值的原包不必两两不交。见 Plateau.all_owners、Lock.full、Lock.restrict。

更一般，若在每个人人非空的完整 PO 分配中都能依某种规则标记一位包至少两件的人，则能同时选出这样一组行，且每个人都在自己的行上获得标记。这个版本不涉及预算和公平性。

## 证明构造

* [有限标号](../LeanSmallProblems/FairScarfGrid.lean)。对 $0\le x_j\le M,\ \sum_jx_j\ge M$ 的整数点，用一个 $x_i>0$ 的坐标标号。存在各色的点 $x^i$ 和它们逐坐标的最大值 $v$，使 $x^i_j\le v_j<x^i_j+n$。先把各坐标的比较细化成全序，加入每色一个辅助点。辅助点在自己的坐标上最大，在其他坐标上小于真点。称点集占优，若任一候选点都在某坐标不小于该组全部点。用固定缺一色的占优面数关联对。没有全色单元时，每个占优的 $n$ 点单元有零或两个这样的面。除纯辅助面恰有一个扩张外，每个面有两个扩张，矛盾。含真点的面的两个扩张来自共享同一最大点的两个坐标，分别在保住其余坐标的条件下加入相应坐标最小的外点。全色占优单元没有辅助点，考察该辅助点颜色对应的轴点即知。故 $v$ 全正，$\sum_jv_j<M+n$，否则 $v-\mathbf1$ 可同时严格降低所有坐标。结合各行坐标之和的下界即得。
* [偏移与选择](../LeanSmallProblems/FairPlateauColour.lean)。取 $L=2n,M=nL2^m+1$，给每人每个包计成本 $x_j+L\cdot|\{A:u_j(A)>u_j(B)\}|$。在人人非空的可行分配中最小化最大成本 $b$，再按包含关系极小化恰好达到 $b$ 的人集，最后取 PO 改善。若改动后每人都不降效用或新成本严格低于 $b$，则原来达到 $b$ 的人中没有人能严格改善。否则极小性被破坏。于是不能出现空余。若 $x_i=0$，因 $b>L2^m$，任何非空包都让此人成本严格低于 $b$，他只能拿单件。标记必满足标号的边界条件。
* [共同下限](../LeanSmallProblems/FairPlateauLock.lean)。相邻各行的最优最大成本相差小于 $n$，因可以互抄分配。若任何包使某人严格超过 $h_j$，则相对取到最小值那行的包，秩成本至少下降 $2n$，足以抵消坐标和最优最大成本的两次变化。故在每行成本都严格低于该行最大成本。取达到最大成本的任一人为 $a_i$ 即得。标号中的全序细化仅处理辅助坐标，原效用同价及原来的 PO 比较均保持。

## 联合可行域里的紧约束

给定同一组 $h$，让所有人达标，指定 $T$ 必须严格过线，另留 $f$ 件空余。每一行都要求
$$
f<|(S_i\cup\{a_i\})\setminus T|.
$$
否则用空余给缺少的各人添一件就与强制等号冲突。对任意可行的达标分配 $Y$，有 $f\le |S_i\setminus S(Y)|$，等号迫使 $a_i$ 正好达标。因此 $L(S_i)=0$，在 $S_i\cup\{a_i\}$ 内、保留至少 $f$ 件时的最高严格人数 $H(f)$ 满足 $H(f)+f\le |S_i|$，在 $f=0$ 时取等号。见 [level 和 trade](../LeanSmallProblems/FairPlateauLevels.lean)。没有把独立取得的两个极值并入同一分配。

给 $T$ 分别指定任意严格过线的包，其余人可以自由选择第 $i,j$ 两行自己的包。只讨论所有选择拼成同一可行分配 $Y$ 的情形。用 $D$ 表示在 $T$ 外取第 $j$ 行的人。损失严格过线资格的人分别落在 $D\cap(S_i\setminus S_j)$ 和 $(D\cup T)^c\cap(S_j\setminus S_i)$。两边各容纳至少 $f$ 人，故
$$
2f\le |(S_i\triangle S_j)\setminus T|\le n-|T|.
$$
首式等号还要求两位强制等号者都恰好达标。见 [Lock.both、pair](../LeanSmallProblems/FairPlateauBoth.lean)。也可以只用第 $i$ 行，另一行取任意达标分配。每个退回另一行、失去严格资格的非起点，如果在第 $i$ 行有至少两件，就由原余量 $C$ 抵销其影响。见 [Lock.offsets](../LeanSmallProblems/FairPlateauCredit.lean)。

## 任意供给的必要界和代回系数

记 $c_{ij}=|X^i_j|,\ |B_i|=K_i+s_i$。给 $j\ne i$ 一份 $A\subseteq B_i$，满足 $u_j(A)>h_j$。令 $W=X^j,X=X^i$，按[上一阶段](fair-balance.md)从 $i$ 沿旧包到新包移动、不进入 $j$，得到可达集 $D$ 和阻挡集 $P_{ij}=B_i\cap W(D)$。若 $A$ 避开 $P_{ij}$，就能拼成只让 $D$ 内的人退回 $W$ 的分配。代入换包等式与上面的双向限制得
$$
2\bigl(|B_i|+|B_j|+c_{ij}+n+E(W,D^c\setminus\{j\})+E(X,D\setminus\{i\})\bigr)
\le 2(m+|A|+2)+|(S_i\triangle S_j)\setminus\{j\}|.
$$
其中 $E(X,U)$ 为组内总件数减人数。对实际需求 $|A|=s_i,\ u_j(A)>u_j(X^i_j)$，有
$$
n+2(K_i+K_j+s_j+c_{ij})\le 2m+3.
$$
因此 $m\le an+bk$ 且各预算为 $k$ 时，右方移项得 $2(s_j+c_{ij})\le (2a-1)n+2(b-2)k+3$。在 $(1,2)$ 处预算消去，得 $2(s_j+c_{ij})\le n+3$。这里的 $b$ 即旧文的 $c$。该式对能避开相应阻挡集的需求成立。见 [Lock.give、Board.direct、twice](../LeanSmallProblems/FairPlateauCross.lean)。

若改成不排除 $j$ 而仍不可达，则 $2(|B_i|+|B_j|+n)\le2(m+2)+|S_i\triangle S_j|$。所以 $2(m+2)<n+2(|B_i|+|B_j|)$ 时必可达，至少一件组内旧物品进入 $X_j$，故 $|P_{ij}|+n+|B_j|\le m+1$。见 [Lock.edge](../LeanSmallProblems/FairPlateauPath.lean)。

令 $J_i$ 为所有实际需求 $(j,A)$ 的 $A\cap P_{ij}$ 的并。若无实际需求避开相应阻挡集，则 $|J_i|>K_i$，否则删掉 $J_i$ 再补齐件数即可。特别地，设 $m\le n+k+d$，所有 $s_j\ge t\ge2$ 且 $n+2d+1<2(k+t)$。上述两条必要界共同给出
$$
 k<|J_i|\le(n-1)(d+1-t).
$$
见 [Board.cover、threshold](../LeanSmallProblems/FairPlateauCover.lean)。这组不等式只约束潜在反例，尚未排除全体可能的 $s_j$。

## 与已有工作的关系、复盘与核验

本轮按新要求沿用[前次的原题查重](fair-literature.md)，补查 alphaXiv 原文和 GitHub 源码。Exa 和 Liner 本次额度不足，未取用其结果。[Teh v1](https://arxiv.org/abs/2607.23367v1) 结尾仍提三人及以上普通 EF1 与 PO 的最小冲突件数。尚未定位到覆盖上述整组强制等号与交叉不等式的现成定理。未检出重合不能证明首创。

* [Petri 与 Voorneveld，Corollary 2.2](https://arxiv.org/abs/1807.10906v1) 给出一般的有限物品标号版本。[Ivanov，第 8 定理与第 10 定理](https://arxiv.org/abs/1902.00827) 给出全色单元和离散单纯形的近邻控制。[扩展版](https://arxiv.org/abs/2207.10832) 第 2 至 4 节讨论全序族和整数点。已知的全色单元定理足以处理这里的标号步骤。对真点按成本反向全序化，若所得颜色组缺少某个颜色，相应轴点在其余每一颜色坐标都小于该色代表的成本，违反占优。于是所有颜色齐备，再取 $v-\mathbf1$ 得本文整数距离界。
* GitHub 上 [dm-rare](https://github.com/sharmaeklavya2/dm-rare/blob/0141eacbe68b2002dba78ef520c25fb592b9d1f9/lean/FixedPoint/Scarf.lean) 和 [tengoku](https://github.com/competemath/tengoku/blob/0f45cd9345919f7c89eb6a30b39be891b9bfc7f2/Tengoku/LeanPool/LeanPool/Brouwer/Scarf.lean) 均有 IndexedLOrder 形式的 Scarf 证明，二者的相关代码很接近。对照了占优、全色和奇数计数的结论，未在本地编译其工程。本项目采用辅助点与关联对计数，代码独立编写。有限标号原理及其 Lean 形式化已有先例。
* [Raeisi v1，Theorem 1.5](https://arxiv.org/abs/2611.16970v1) 在底集足够大、每种颜色的边族分别满足高密度条件时给出彩虹匹配或公共小覆盖。取每位需求者为一色，残包为边。此处只知各色的并覆盖整层，允许一色占全部，其他色很稀，故不能直接应用密度条件。可复用的是同时追踪不交边与公共覆盖的分支。

上一阶段希望在共同下限控制每一行每一人的真子包，并加强原来的主人单点限制。这一步已完成，且强制等号适用于任意重组。尚未从中排除 $m\le n+2k$ 的全部行族。单看 $J_i$ 会重复计算不同需求者相同的阻挡，单个需求也不一定能交付。若同时交付给 $T$ 中多人，受阻集合会随 $T$ 增大而缩小，且 $2f\le n-|T|$ 对同一交付有效，优先考察这类联合交付。另一条独立的检验思路是对固定空余层先取最优再实施标号，需要解决留空层上取单件与补全后仍取单件的差别。直接在供给与预算之间取最坏比值仍依赖尚未确定的首次失败数。

Lean b50934c。272 个公平分配入口构建和联合导入通过，[102 项](../scripts/fair/CheckPlateau.lean)和 1049 项回归公理检查通过。Lean MCP 抽查 Scarf.grid、Plateau.all_owners、Lock.offsets、Board.direct、Board.threshold 仅用标准公理。未枚举，未作无关全仓构建。独立 AI 复核、人工核对和存档待进行。
