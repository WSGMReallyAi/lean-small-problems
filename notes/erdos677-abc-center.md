# Erdős 677 的两个临界值、有效 abc 与删点公式

2026-12-28。原题仍开放。固定整数 $k\ge3$，写
$$
 P(X)=\prod_{i=1}^k(X+i),\quad M_x=\operatorname{lcm}_{1\le i\le k}(x+i),
 \quad L=\operatorname{lcm}(1,\ldots,k).
$$
取 $m\ge n+k,\ n\ge0$。由 [Period](../LeanSmallProblems/Erdos677/Period.lean)，若 $M_m=M_n$，令 $f_x=P(x)/M_x,\ A=f_n/\gcd(f_m,f_n),\ B=f_m/\gcd(f_m,f_n)$，就有
$$
             A P(m)=B P(n),\qquad 0<A<B,\qquad AB\mid L.       \tag{1}
$$

**主要结论。** 接受下述有效整数 abc 界后，对每个 $k$，可以只用一个依赖于 $k$ 的有理指数，为所有 $0<A<B\le L$ 的 (1) 给出可计算的共同起点上界。这里不要求 $A,B$ 确为周期系数，也不需要 $AB\mid L$。方法是找一边多出来的两个分歧点。若改用移动二元式估计，可以处理不限制大小的系数，得到 $\log(m+1)\ll_k 1+\log B$。两种推导均含纸笔步骤。已验证的 Lean 定理及其输入见 §7。

这给出一条回到精确乘积的新证明路线。固定长度有效有限性另有[文献笔记 §4](erdos677-literature.md)所列 Wang 的条件性上界。这里不主张更小的数值界，也不主张有限性本身首创。任意长度的统一排除仍然缺失。

## 1. OpenAI 的定理与实际使用范围

复核 [openai/math 版本 0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15)。以下区分论文陈述、上游源码和本地核验。

* [整数 abc 的证明文件](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L21-L60) 中 OAI.NumberTheory.ABC.Effective.explicit_abc_bound 对 $a,b>0,\ a+b=c,\ \gcd(a,b)=1,\ \delta>0$ 给出
  $$
   c\le K_\delta\operatorname{rad}(abc)^{1+\delta},\qquad
   \operatorname{rad}(z)=\prod_{p\mid z}p\quad(z>0).                  \tag{2}
  $$
  根据[定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Statement.lean#L25-L42)，令 $\eta=\delta/(1+2\delta),\ w_0=2^{\lceil64000/\eta\rceil},\ d_0=2^{w_0^{50}}$，则 $K_\delta=3^{2^{d_0^3}}$。这是符号上可用的巨大乘子。无需使用上游最优乘子搜索。
* [比较器配置](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/EffectiveABC.json) 将题面映到上述证明文件，允许 propext、Classical.choice、Quot.sound。题面中的占位不代表实现文件的证明状态。实现依次用 Rational.log_radical_bound_of_nonvanishing、Line.nonvanishing、one_target 得到 log_radical_bound，再以 effective_abc_of_log_radical_bound 得 effective_abc，最后取 bound。根基用 [ABC.Basic](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Basic.lean) 的素因子乘积。
* 本地 [AbcInput.At](../LeanSmallProblems/Erdos677/AbcInput.lean) 只取 $\delta=1/r$ 的 (2)，$r$ 为正整数，乘子记作 $K$。在上游环境将 explicit_abc_bound 的增量取为 $1/(r:\mathbb R)$，由 $r>0$ 得正性，展开 radical 即得到所需实例。这里用 Mathlib 的 Nat.radical_eq_prod_primeFactors 得到 $c^r\le K^r\operatorname{rad}(abc)^{r+1}$。上游 Lean 4.34.1，本地 Lean 4.37.0-rc1。未替换工具链、导入上游或重新编译其依赖，亦未独立审计其完整公理闭包。上述外部定理在本项目中作为显式参数保留。
* [算术张量几何](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026)的共享指标结论需要放置张量与同时满足的范数及整除误差。直接用格子作坐标没有给出这些数据。实际可用的下游结果是 [The abc conjecture 的 Theorem B](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L171-L197)，见 §4。现有 [OpenAI 接口核对](erdos677-openai-audit.md)和[雅可比估计推导](erdos677-jacobian-bridge.md)记录了相关的 Lean 中间结果及依赖。仍未定位到直接给出移动二元式全部量词的对应 Lean 定理。
* 本次也通过 alphaXiv 查过 #677、abc、Belyi 映射与多项式平方因子。相邻题 #367、#935 研究连续乘积里的高次素因子部分。本地 OMA 的 #935 拆分引理不能直接提供下节的临界值证书。未将检索摘要作为证明或原创性依据。

## 2. 共同的机制是未匹配的临界值

**结构命题。** 设 $P\in\mathbb Z[X]$ 次数 $k\ge 2$，首项系数为正。对 $0<A<B$，写 $V$ 为 $P$ 所有有限临界值的集合，取
$$
   S=B V\setminus A V,\qquad
   T_*=\{z:P'(z)=0,\ B P(z)\in S\}.
$$
若 $T_*$ 至少含两个不同点，则在 (2) 下，$AP(m)=BP(n)$ 的非负整数解有可计算的高度上界。对一般 $P$ 只需用 $m\ll_{P,B} n+1$。当 $n$ 有界时先直接用多项式增长界。下文的明确常数和 Lean 连接针对连续乘积。

**为什么真实连续乘积满足它。** 由 Rolle 定理，$P'$ 的 $k-1$ 个根全是 $[-k,-1]$ 内的不同实根。$P(-3/2)<0<P(-5/2)$。连续函数在该闭区间的最小值 $v_-$ 与最大值 $v_+$ 都由内点取得，因为两个端点为零。于是
$$
            B v_-< A P(z)< B v_+\qquad(-k\le z\le-1).
$$
故 $Bv_-,Bv_+$ 都在 $S$ 中。这里没有要求其它临界值互不重合。[AbcExtrema.two、collision](../LeanSmallProblems/Erdos677/AbcExtrema.lean) 核验了符号、内点极值、导数为零及上述对整个区间的分离。用 Rolle 定理数出全部复临界点的步骤在此处为纸笔。此前[曲线证明](erdos677-gcd.md)用较精细的临界值分层控制奇点数。本次只需正负两个极值。

**平方因子的传递。** 集合 $S,T_*$ 都在有理数域的 Galois 作用下稳定。取本原整多项式 $D,H$，零点分别为这两集合，每个根取一次。可先计算 $P'$ 和 $cP(X)-Z$ 对 $X$ 的结式并取无重根部分，$c=A,B$，再从第二个结果约去两者的最大公因式得到 $D$。取 $P'$ 与 $D(BP)$ 的最大公因式的无重根部分得到 $H$。于是
$$
 \begin{split}
 F(X)&=D(AP(X))\text{ 无重根},\\
 H(Y)^2&\mid D(BP(Y)),\qquad \deg H\ge2.                         \tag{3}
 \end{split}
$$
第一行若有重根，则对应值属于 $A V$，与定义冲突。第二行在每个指定点的函数值和导数同时为零，再用 Gauss 引理即可在整系数环中取商。碰撞使 $H(n)^2\mid F(m)$。在充分高处 $|H(n)|\gg_{P,A,B}m^2$。这一步用的是整数等式，单独检查固定模数无法传递这样随高度增大的平方。

**边界反例。** 只有一个点时不能直接改成同一结论。例如 $P(X)=(X+1)(X+2)$ 与 $A=1,B=2$ 给出 $(2m+3)^2-2(2n+3)^2=-1$。用 $(1+\sqrt2)^{2j+1}$ 的两个系数，二者均为奇数且差趋于无穷，得到无穷多对非负整数解，甚至最终 $m\ge n+2$。真实 $k=2$ 的损耗两边都是一，这些系数并非原题周期。该例检验结构命题的边界。

### 2.1 哪些平方能沿整条曲线传递

这里有一个精确的反向定理，说明改变辅助式能省多少次数。令 $K$ 为域，$p,q,J\in K[X]$，$\deg p>0$，$J$ 无平方因子，$T$ 为域中任意有限点集。令 $H_T(Y)=\prod_{t\in T}(Y-t)$，$S_T=\{q(t):t\in T\}$。在曲线的坐标环 $K[X,Y]/(p(X)-q(Y))$ 中有
$$
 \boxed{\quad H_T(Y)^2\mid J(X)\quad\Longleftrightarrow\quad
 \bigl(\forall t\in T,\ q'(t)=0\bigr)\quad\text{且}\quad
 \prod_{z\in S_T}(p(X)-z)\mid J(X)\ \text{于 }K[X].\quad}          \tag{3a}
$$
因此 $J$ 的次数至少是 $|S_T|\deg p$。同一临界值的多个临界点只计算一次。每条被迫出现的 $p(X)-z$ 自身也必须无平方因子，故在代数闭域上 $z$ 不能是 $p$ 的临界值。反过来，这些条件成立时可以直接取乘积达到最低次数。

**证明。** 将整除写成
$$
    J(X)=H_T(Y)^2U(X,Y)+(p(X)-q(Y))V(X,Y).
$$
在 $Y=t$ 取值，再对 $Y$ 求导后取值，分别得到
$$
 J=(p-q(t))V_t,\qquad q'(t)V_t=(p-q(t))(\partial_Y V)_t.
$$
若 $q'(t)\ne0$，则 $(p-q(t))^2\mid J$，矛盾。不同值给出互素多项式，于是能相乘。反向令 $D(Z)=\prod_{z\in S_T}(Z-z)$。由临界点条件每个 $(Y-t)^2$ 都整除 $D(q(Y))$，且 $D(p(X))-D(q(Y))$ 被曲线方程整除。次数结论由乘积次数立即得到。[AbcFiber.classify、critical、degree](../LeanSmallProblems/Erdos677/AbcFiber.lean) 已在 Lean 核验此等价、单根处的必要性和次数下界。Lean 将坐标环中的整除直接定义成上面的多项式恒等式。

取 $p=AP,q=BP$。若 $T$ 含正峰和负谷两点，则至少需要 $2k$ 次。即使只选一个非空的 $T$，也至少需要 $k$ 次。对 §2 选取的整个 $T_*$，(3) 给出的 $F$ 已达到相应的最小次数。因此在这个表示中不能用绝对有界次数的 $J$ 统一覆盖全部长度。该限制只针对整条曲线上的恒等式。单个整数点的额外整除、依赖两坐标的辅助式或不同的映射均不在它的范围内。


## 3. 只用整数 abc，给全部周期共用一个指数

目标是把 (3) 的无重根多项式嵌进一个只涉及 $0,1,\infty$ 的映射。以下给出构造，避免假设普通 abc 自动给出可变系数的一致常数。

**先同时选定映射。** 对指定的 $k$，取有限集 $\mathcal S=\bigcup_{1\le c\le L}cV$。对一般多项式的单个系数对只需 $AV\cup BV$。构造非常数 $\beta\in\mathbb Q[X]$，使 $\beta(\mathcal S)$ 和 $\beta$ 的所有有限临界值都在 $\{0,1\}$ 中。这是经典多项式 Belyi 构造。每次将当前集合替换为它的像与新映射的有限临界值之并，链式法则保证已处理的临界值一起传递。

1. 若还有 $j$ 个非有理元素，以这些元素为根作首一多项式。集合的 Galois 稳定性保证系数有理。所有非有理元素送到零，有理元素仍有理，新产生的非有理临界值至多 $j-1$ 个。严格递降到有理集合。
2. 仿射变换把最小与最大值送到 $0,1$。单元素时直接送到零。若有内点 $a/(a+b)$，其中 $a,b$ 为正整数，取
   $$
      z\longmapsto \frac{(a+b)^{a+b}}{a^a b^b}z^a(1-z)^b .
   $$
   两端同时送到零，该内点送到一。导数的零点只能是端点或该内点，故加入临界值后集合大小仍严格减少。重复即得 $\beta$。必要时改用 $1-\beta$ 使首项为正。

对每个 $A$ 令 $f(X)=\beta(AP(X))$。若 $f'(x)=0$，则 $x$ 来自 $P$ 的临界点，或 $AP(x)$ 来自 $\beta$ 的临界点，两种情形都给 $f(x)\in\{0,1\}$。次数 $N=k\deg\beta$ 与具体周期无关。取正整数 $w$ 使 $U=w f$ 为整多项式。令 $R_0$ 为 $U(U-w)$ 的本原无重根部分。每个重数为 $e$ 的根对 $f'$ 恰贡献 $e-1$ 个零点，且已计入导数的全部根。于是
$$
             \deg R_0=2N-(N-1)=N+1 .
$$
由 (3) 和 $\beta(S)\subseteq\{0,1\}$，$F$ 的本原部分整除 $R_0$。取 $R_1$ 为 $R_0$ 乘以 $F$ 及 $U(U-w)$ 的正内容之积，则
$$
                 F\mid R_1,\qquad U(U-w)\mid R_1^{2N}.
$$
这同时处理了清分母产生的固定素因子。这里的大指数只用于控制素因子支撑，不进入高度次数。

**可计算的整数证书。** 对充分大的 $m,n$，取
$$
 u=U(m),\quad v=u-w>0,\quad R=|R_1(m)|,\quad H_0=|H(n)|.
$$
将证书中的函数取作 $t\mapsto |D(t)|$。有
$$
 0<R\le C m^{N+1},\quad m^N\le C u,\quad vu\mid R^{2N},\qquad
 H_0^2\mid |D(BP(n))|=|D(AP(m))|\mid R,\quad m^2\le C H_0.          \tag{4}
$$
这里 $m\le Bk(n+1)$，由 $(m+1)^k\le AP(m)=BP(n)\le B(n+k)^k$ 即得。[AbcTransfer.compare](../LeanSmallProblems/Erdos677/AbcTransfer.lean) 已核验这一点。系数界可显式选取。对 $J=\sum_{i=0}^e a_i X^i$，$a_e\ne0$，在 $x\ge1+2\sum_{i<e}|a_i|$ 时，$x^e/2\le|J(x)|\le\|J\|_1 x^e$。对 $U,R_1,H$ 取这些门槛和 $2w+1$ 的最大值 $T$。可取
$$
           C=\max(2,\|R_1\|_1,8(Bk)^2).
$$
确实 $n\ge1$ 时 $(Bk(n+1))^2\le4(Bk)^2 n^2\le8(Bk)^2 H_0$。在 $n<T$ 时已有 $m\le BkT$。一般 $P$ 用首项界在两侧替换比较常数和门槛。

**最后一幂。** 设 $v=ad,\ u=cd,\ w=bd$，其中 $d=\gcd(v,u)$。则 $a+b=c$，三数本原，$d\le w$。由 $H_0^2\mid R$ 可写 $R=H_0^2 q$，从而 $\operatorname{rad}(R)\le H_0q$。结合 (4) 得
$$
  m^N\le C w c,\qquad
  \operatorname{rad}(abc)\le w\operatorname{rad}(R)
                           \le C^2 w m^{N-1}.
$$
令 $K=K_{1/N}$，在 (2) 中取 $r=N$ 并升到 $N$ 次幂，就有
$$
 m^{N^2}\le(CwK)^N (C^2w)^{N+1}m^{(N-1)(N+1)}.
$$
两指数相差一。得到
$$
 \boxed{\quad m\le\max\bigl(BkT,\ (CwK)^N(C^2w)^{N+1}\bigr).\quad}       \tag{5}
$$
取有限个 $A,B$ 的最大值即可。这里 $N$ 可以共用，构造一个包含所有周期的集合会明显增大次数。也可单独为每对系数取映射以减小次数。[AbcBranch.bound](../LeanSmallProblems/Erdos677/AbcBranch.lean) 及 [AbcTransfer.product、interval、uniform](../LeanSmallProblems/Erdos677/AbcTransfer.lean) 核验从整数证书到 (5) 和固定长度共同界的过程。uniform 的接口允许各对系数分别选 $N$。具体多项式、相同 $N$ 的选取和证书存在性仍为纸笔。

## 4. 改用移动二元式，可以允许系数无界

现在固定 $k$，允许任意正整数 $A<B$。设 $s=\deg F=k|S|$，$2k\le s\le k(k-1)$。给 $F$ 齐次化再乘一次无穷远标记，次数为 $s+1$。在点 $[m:1]$ 对上述 Theorem B 取 $\eta=1/2$，当 $F(m)\ne0$ 时得到
$$
 (s-3/2)\log m\le \log\operatorname{rad}|F(m)|+O_k(1+\log B).       \tag{6}
$$
这里 $B^{-1}S$ 只可能是固定 $V$ 的有限种子集。若相应本原多项式为 $D_0$，则从 $B^{\deg D_0}D_0(Z/B)$ 取本原部分即可得到 $D$。故 $\log\|F\|_1=O_k(1+\log B)$。$H$ 也来自固定 $P'$ 的有限种无重根因子。可取统一的 $n$ 门槛，超过后 $|H(n)|\gg_k n^2$，$F(m)\ne0$，后者也可从 $P(n)$ 超过所有临界值看出。低于门槛时 $m\ll_k B$。

由 (3) 及 $n\gg_k m/B$（$n\ge1$），
$$
 \log\operatorname{rad}|F(m)|\le\log|F(m)|-\log |H(n)|
       \le (s-2)\log m+O_k(1+\log B).
$$
结合 (6) 有 $\log(m+1)\ll_k 1+\log B$。该结论只需对固定的有限组次数取最大常数。若 $k$ 随起点增加，不能把这些常数视为绝对常数。这里只采用移动二元式的论文陈述，未将 (6) 形式化。普通有效 abc 的 (5) 给可计算界，而这一输入的优势是对任意系数保留多项式依赖。

## 5. 两个直接在原矩阵上使用的整数 abc 估计

### 5.1 双倍中心与奇数长度

记 $x=2m+k+1,\ y=2n+k+1$。对任意 $g\mid\gcd(x,y)$ 写 $x=pg,y=qg$。由 [RayBudget](../LeanSmallProblems/Erdos677/RayBudget.lean) 有 $Ax^k<By^k$。约去这两个整数的最大公因数，得到 $a<c$ 和 $b=c-a>0$。配对首尾项后有
$$
 \frac{a^2}{c^2}\ge\left(1-\frac{(k-1)^2}{y^2}\right)^k,\qquad
 b y^2\le c k(k-1)^2 .
$$
第二式用 $1-a/c\le1-a^2/c^2$。又 $a\mid Ap^k,\ c\mid Bq^k$，故 $\operatorname{rad}(abc)\mid ABpqb$。用 $AB\le L,\ x\le4y$ 得
$$
   g^2\operatorname{rad}(abc)\le D_k c,\qquad
   D_k=4L k(k-1)^2,\quad c\le L(2m)^k.                               \tag{7}
$$
[AbcCenter](../LeanSmallProblems/Erdos677/AbcCenter.lean) 和 [AbcQuality.quality](../LeanSmallProblems/Erdos677/AbcQuality.lean) 证明到此均无外部输入。取 (2) 的 $\delta=1/r$ 得
$$
       g^{2(r+1)}\le K^r D_k^{r+1} L 2^k m^k.
$$
若 $k$ 为奇数，中心 $i=(k+1)/2$ 的格子因子 $U_{ii}$ 整除 $g=\gcd(x,y)$。由 [ContactDense.uniform](../LeanSmallProblems/Erdos677/ContactDense.lean) 得 $m\le C_k g^h$，$h=1+k(k-1)/2$。取 $r=kh$，约去 $m^k$ 即
$$
          m^k g^2\le C_k^{2k} K^r D_k^{r+1} L\,2^k .
$$
[AbcOdd.odd](../LeanSmallProblems/Erdos677/AbcOdd.lean) 已核验该条件结论，$C_k$ 仅已证明存在。偶数长度没有这个格子，且既有 budget_upper 给 $(ABg)^2\le L^2(B-A)$。这解释了为何要改用 §2 的临界点。两种方法都让根基少掉一个随高度增长的因子，来源不同。

### 5.2 跨割的无重数素因子

沿用[全表分解](erdos677-packets.md)。任意行集 $I$、列集 $J$，不要求等势。记 $U_{ij}=\gcd(m+i,n+j)/\gcd(m+i,n+j,L)$，
$$
 P_+=\prod_{I\times J^c}U_{ij},\quad P_-=\prod_{I^c\times J}U_{ij},\quad
 s_I=\prod_{i\in I}\gcd(m+i,L),\quad t_J=\prod_{j\in J}\gcd(n+j,L).
$$
任意非负整数 $e,f$，令
$$
 W=L P_+P_-,\quad u=A^f(s_I P_+)^e,\quad v=B^f(t_J P_-)^e .
$$
[AbcCut.ratio、joint](../LeanSmallProblems/Erdos677/AbcCut.lean) 证明，碰撞时
$$
   Z=\frac uv=(A/B)^f\left(\frac{\prod_{i\in I}(m+i)}{\prod_{j\in J}(n+j)}\right)^e .
$$
割内公共因子已经消去。只要 $m>n,\ u\ne v$，由 (2) 还有
$$
  \max(u,v)^r \gcd(u,v)\le K^r(\operatorname{rad}(W)|u-v|)^{r+1}.       \tag{8}
$$
后一式不要求碰撞，因 $u,v$ 的全部素因子都在 $W$ 中。将较小数、正差、较大数同除最大公因数后，根基至多为 $\operatorname{rad}(W)$ 乘以约化后的正差。与纯乘积代价相比，这里跨割的每个素数最多计一次。

**与原来的矩方法比较（纸笔）。** 设 $c=\max(u,v)/\gcd(u,v)$，$\rho=|u-v|/\max(u,v)=1-\exp(-|\log Z|)$。取对数得
$$
 \log(1/\rho)\le\log\operatorname{rad}(W)+
 \frac r{r+1}\log K+\frac{\log c}{r+1}.
$$
用 [割矩笔记 §5 的 (9)、(10)](erdos677-cut-moments.md)。在该处的高处范围 $H=\log m\ge C k\log^3 k/\log\log k$，$k$ 充分大，取 $|I|=|J|=t\in(0,k)$，$e=k/\gcd(k,t),\ f=t/\gcd(k,t)$。记 $j\ge1$ 为两侧调整权重的首个非零矩阶，$b_\partial=\log(P_+P_-)$，$R_\partial=\log\operatorname{rad}(P_+P_-)$。原结果保证 $Z\ne1$，且 $\rho\le|\log Z|$，$\log c\le e(b_\partial+B_0)$，$B_0\le 2\log((k-1)!L)$。所以
$$
 j(H-O(\log(2k)))\le R_\partial+\log L+
       \frac r{r+1}\log K+\frac{e(b_\partial+B_0)}{r+1}.             \tag{9}
$$
取 $k\to\infty$ 的假想碰撞序列。若 $e$ 有界且 $b_\partial=O(jH)$，先固定 $r$ 令 $k$ 增大，再让 $r$ 增大，得 $R_\partial\ge(1-o(1))jH$。去掉 $b_\partial=O(jH)$，从 $R_\partial\le b_\partial$ 移项仍得 $b_\partial\ge(1-o(1))jH$。只和原 (10) 的 $2/e$ 比，固定 $e>2$ 时后者的主系数提高到一。$e$ 无界时不能直接让 $r$ 增长而忽略 $\log K$。没有证明每个实际候选都有足够轻或素数过于重复的割。

## 6. 合成算术上同调的含环图删点公式

[第一册原文](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9487) 允许原图有环。对满足该文结构的对象，若删去 $S$ 留下森林，则对 $S$ 中每点做一次一元差分，欧拉示性数的混合差分等于归一化常数、各增量质量和余图匹配多项式的积。原文指出单环情形仍不能读出常数项。对应[森林公式的 Lean 文件](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/SlotStat/Agrees/Formulas.lean#L185-L191)要求 Agrees 和 IsAcyclic。没有确认完整含环段落在上游已形式化，也没有从整数表构造这些上同调数据。

**差分本身的精确局限（纸笔）。** 设 $G$ 为有限简单图，以各顶点宽度 $x_v$ 作变量，在多重仿射多项式空间上，取所有使 $G-S$ 成为森林的混合差分，允许任意基点和增量。共同核恰由下列单项式张成
$$
          \prod_{v\in T} x_v,\qquad G-T\text{ 含有环}.
$$
若诱导子图 $G-T$ 含环，每个允许的 $S$ 都含一个不在 $T$ 内的顶点，故差分消去该项。反过来，若 $G-T$ 是森林，在原点以单位增量沿 $T$ 取差分就读出该项的系数。此论证包含 $T$ 为空的情形。

对 $K_{k,k}$，核中恰为两边分别至少漏掉两个顶点的单项式的线性组合。例如
$$
          Q=\prod_{i=3}^k x_i\prod_{j=3}^k y_j
$$
在全一处取一，任意使左上角四环断开的混合差分都为零。[ForestRead.ambiguity、high](../LeanSmallProblems/Erdos677/ForestRead.lean) 对任意整值函数证明 $F$ 和 $F+Q$ 的上述差分相同。高处碰撞若存在，由 ContactDense.dense 给出完整支持图。此前[真实非碰撞构造](erdos677-symbols.md)也能给出这种图，因为 $Z_{ij}\mid U_{ij}$。这里没有构造两个上同调对象，结论只针对差分观测的信息量。叶子消去或能读出环项的其它额外数据不在这一否定结论内。第二册的张成证书还要求 Kummer 和 Selmer 输入，第三、四册未找到能直接给出此处所需整数高度界的定理，参见[此前核对](erdos677-openai-audit.md)。

## 7. 验证与下一步

新增 10 个 Lean 模块、54 条定理及引理。Lake 构建 [All](../LeanSmallProblems/Erdos677/All.lean) 成功。Lean MCP 的 lean_diagnostic_messages 对新增文件及汇总入口均完整返回空诊断，客户端退出时另有 Python 事件循环关闭提示。逐项执行 #print axioms，依赖均在 propext、Classical.choice、Quot.sound 内。原始 [erdos_677](../LeanSmallProblems/Erdos677.lean) 的第 64 行占位仍在，新证明没有使用它。没有枚举数值候选。

* **无外部假设**的本地结果有极值分离、(3a) 的充要条件、中心三元组及 (7)、割的原式恢复、四环不可见项。有效 abc 的有理指数转换、(5)、奇数中心高度界和 (8) 均在 Lean 中保留对应假设。(5) 还保留整数证书输入。
* **纸笔部分**包括临界点计数、(3)、Belyi 映射与多项式证书的构造、移动二元式应用、割的渐近推论和任意图的完整核刻画。全文未把外部声明在本库设为公理。
* **决策。** 仅为获得固定长度有限性，不优先移植完整 Belyi 或上同调库。(3a) 已排除在这种曲线恒等式中通过不断更换一元辅助式获得固定次数的路线。下一步值得检验的是，在真实整数解上，周期和完整行列积能否强制一元低次式出现不由曲线恒等式解释的大平方因子。可先看双倍中心的平方类或既有的[两个二次式读数](erdos677-moving-forms.md)，并要求平方因子的增长足以超过根基界中的损失。还需把所得高度界与独立的排除区间接合，或另建全高度矛盾。仅对固定长度不断压低截止值无法证明全称命题。
