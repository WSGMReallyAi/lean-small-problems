# Weighted Clifford correlations and compression in a spherical cap

Updated verification status. The [Lean development](chsh-closure.md) now covers Theorem 2, finite-dimensional physical realization by a recursive Clifford pair, the four-axis obstruction, the classification in arbitrary ambient dimension, and the local test on at most four axes. The construction below using Pauli matrices remains a separate proof.

This note proves a weighted inequality in three direction dimensions and gives a geometric converse in a closed cap. The first result is [formalized in Lean](../LeanSmallProblems/CHSH/SpinThree.lean). The converse below is a mathematical proof. See the [Chinese verification and literature notes](chsh-three.md) for scope and attribution.

## 1. The operator bound

Let $E$ be a three-dimensional real Euclidean space. Let $\Gamma$ be a real-linear family of symmetric operators on a real inner product space $H$ satisfying

$$
\Gamma(u)\Gamma(v)+\Gamma(v)\Gamma(u)=2\langle u,v\rangle I.
$$

This includes complex Hilbert spaces by taking the real part of the inner product. Fix a unit state vector $w$. Each label $j$ specifies a unit direction $n_j$, an owner $o(j)$ and a symmetric contraction $B_j$. Each $B_j$ commutes with every $\Gamma(u)$. Operators of distinct owners commute. There is no commutation assumption within an owner. Write

$$
t_j=\langle \Gamma(n_j)w,B_jw\rangle,\quad
M_i=\sum_{o(j)=i}\mu_j n_jn_j^\top,\quad
M=\sum_i M_i,\quad \tau_i=\operatorname{tr}M_i .
$$

**Theorem 1.** For finitely many labels with independent weights $\mu_j\ge0$,

$$
\sum_j\mu_j t_j^2 \le \max\left\{\|M\|_{\rm op},\ \sup_i\tau_i,\ \tfrac12\operatorname{tr}M\right\}. \tag{1}
$$

The empty sum is zero. The bound holds for arbitrary index sets if the right side on every finite subset is bounded by a common finite $h$. In that case the family on the left is summable and its sum is at most $h$. This last assertion follows by taking the supremum of finite subsums. It concerns discrete weights.

**Proof.** Normalize the right side to one, the zero case being immediate. Discard unused owners. Let $F(u)=\Gamma(u)w$, $U_i=\operatorname{span}\{B_jw:o(j)=i\}$ and $f_i=P_{U_i}F$. These spans are finite-dimensional. Cauchy–Schwarz gives $t_j^2\le\|f_{o(j)}n_j\|^2$. With the maps $f_i$ now fixed, it suffices to bound the linear functional

$$
D(X)=\sum_i\operatorname{tr}(f_i^*f_i X_i)
$$

by one on all tuples $X_i\succeq0$ with $\sum_i X_i\preceq I$, $\operatorname{tr}X_i\le1$ and $\sum_i\operatorname{tr}X_i\le2$. Here $f_i^*f_i$ denotes the Gram form on $E$.

### Reduction to one exceptional block

If $D(X)>1$, multiply every block by $(1+D(X))/(2D(X))$. The violation persists and the total trace becomes strictly less than two. Fix each new trace. Maximize $D$ at an extreme point of this compact convex slice. Write $X$ for the maximizer. The slack $S=I-\sum_i X_i$ satisfies $0\preceq S\preceq I$ and $\operatorname{tr}S>1$, so its rank is at least two.

If two owner blocks had rank at least two, choose a two-plane in the range of each and one in the range of $S$. The traceless symmetric perturbations on each plane have dimension two. Addition maps their direct sum of dimension six into the five-dimensional space of traceless symmetric operators on $E$. A nonzero element of its kernel perturbs the three blocks in both signs, preserving the sum and each trace. Sufficiently small steps preserve positivity because each block is positive definite on its range. At least one owner block changes, contradicting extremality. This is a special case of the rank bounds of [Chiribella, Corollaries 1–2](https://arxiv.org/abs/2311.10929). Related perturbations appear in [Oszmaniec et al., Lemma 7](https://arxiv.org/abs/1609.06139).

### The projection argument

Choose $k$ so that all other blocks have rank at most one. For $i\ne k$ write $X_i=\alpha_i u_i u_i^\top$ with $u_i$ unit and $\alpha_i\ge0$. Put $p_i=f_i u_i$, $L=\operatorname{span}\{p_i:i\ne k\}$ and $g=P_L F$.

The Clifford identity gives

$$
\langle\Gamma(u)x,\Gamma(v)y\rangle=\langle u,v\rangle\langle x,y\rangle \tag{2}
$$

when $x=y$. It also holds for $x\in U_i$, $y\in U_l$ with $i\ne l$. Indeed, for generators $B_jw,B_aw$ the commutation assumptions and symmetry make the left side invariant under interchanging $u,v$. Adding the two expressions proves (2). Bilinearity gives (2) on $L\times L$ and $U_k\times L$, since only one generator from each other owner enters $L$.

For an orthonormal basis $(e_a)$ of $E$, define

$$
d=\sum_a\Gamma(e_a)g(e_a),\qquad w'=w-d.
$$

For $x\in L$ or $x\in U_k$, (2) gives $\langle\Gamma(u)x,d\rangle=\langle x,g(u)\rangle$. In particular $\Gamma(u)w'\perp L$. Also (2) on $L\times L$ and the projection identity give

$$
\|d\|^2=\sum_a\|g(e_a)\|^2=\langle w,d\rangle,\qquad
\|w'\|^2+\operatorname{tr}(g^*g)=1 .
$$

For $i\ne k$, we have $\|p_i\|^2=\langle p_i,F(u_i)\rangle=\langle p_i,g(u_i)\rangle$, whence $\|p_i\|\le\|g(u_i)\|$. For the exceptional owner,

$$
f_k(u)=P_{U_k}\big(g(u)+\Gamma(u)w'\big),\qquad
\|f_k(u)\|^2\le\|g(u)\|^2+\|u\|^2\|w'\|^2 .
$$

Taking traces against the positive blocks yields

$$
D(X)\le\operatorname{tr}\Big(g^*g\sum_i X_i\Big)
   +\operatorname{tr}(X_k)\|w'\|^2\le1 ,
$$

a contradiction. Only the rank reduction used dimension three. The projection argument requires neither spectral conditioning nor completeness of the state space. $\square$

## 2. A geometric converse in any direction dimension

Call a real table $t$ a **branch** if there are a vector $r$ in the closed unit ball and at most one active owner $k$ such that

$$
t_j^2\le \langle n_j,r\rangle^2+
\mathbf 1_{\{o(j)=k\}}(1-\|r\|^2). \tag{3}
$$

For no active owner the indicator vanishes. Assume the directions can be signed so that $\langle n_j,z\rangle\ge1/\sqrt2$ for a common unit $z$. This implies pairwise nonnegative inner products by decomposing along $z$. All the tests below are invariant under the sign choices.

**Theorem 2.** In a real Hilbert direction space of any dimension, under the cap assumption, (3) is equivalent to the family of tests

$$
\sum_j\mu_j t_j^2\le\max\{\|M\|_{\rm op},\ \sup_i\tau_i\}
\quad\text{for all nonnegative, finitely supported weights.} \tag{4}
$$

In particular, the set of squared branch tables is convex. For three direction dimensions every quantum table passes (4), since $\operatorname{tr}M/2\le\langle z,Mz\rangle$ in (1).

**Proof.** Multiplying (3) by the weights and summing gives (4). For the converse start with finitely many labels and work in the span of their directions and $z$. Consider the compact convex set of nonnegative vectors $y$ satisfying

$$
y_j\le n_j^\top X n_j+\lambda_{o(j)},\qquad
X\succeq0,\quad \lambda_i\ge0,\quad \operatorname{tr}X+\sum_i\lambda_i\le1. \tag{5}
$$

Use only the owners present. Its support function for nonnegative weights is the right side of (4), by putting the full budget into a top eigenvector of $M$ or into a largest owner mass. The set is downward closed in the positive orthant, so any strict separator of a nonnegative point can have its negative coordinates set to zero. Thus (4) places $y_j=t_j^2$ in (5).

**Concentrating the owner terms.** Write $b=\sum_i\lambda_i$. If all $\lambda_i\le b/2$, add $bzz^\top$ to $X$ and erase all owner terms. Otherwise there is a unique $k$ with $\lambda_k>b/2$. Add $2(b-\lambda_k)zz^\top$ to $X$ and keep just $2\lambda_k-b$ at $k$. Each direction gains at least $b-\lambda_k$ in the second case. Both operations preserve the total budget and dominate the old right sides, including at equality.

**Replacing the matrix by one vector.** Denote the new matrix by $Y$. We claim there is $r$ with $\|r\|^2\le\operatorname{tr}Y$ and $\langle n_j,r\rangle\ge\|Y^{1/2}n_j\|$ for all $j$. By separation of the image of the ball minus the nonnegative orthant, it suffices to prove for all $a_j\ge0$ that

$$
\sum_j a_j\|Y^{1/2}n_j\|\le
\sqrt{\operatorname{tr}Y}\left\|\sum_j a_j n_j\right\| .
$$

Let $v_j$ be the normalized $Y^{1/2}n_j$, or zero if it vanishes. The left side is the Hilbert–Schmidt pairing of $Y^{1/2}$ with $\sum_j a_j v_j n_j^\top$. The squared Hilbert–Schmidt norm of the latter is

$$
\sum_{j,l} a_j a_l\langle v_j,v_l\rangle\langle n_j,n_l\rangle
\le \left\|\sum_j a_j n_j\right\|^2,
$$

by pairwise nonnegativity. This proves the claim and hence (3), since the remaining owner term is at most $1-\|r\|^2$.

For arbitrary label sets take the weakly compact unit ball times the compact space of owners with an extra point for no active owner. Individual owners are isolated and neighborhoods of the extra point contain all but finitely many owners. Each constraint is closed, using weak lower semicontinuity of $\|P_{n_j^\perp}r\|^2$ for active labels. Finite satisfiability now gives the result. $\square$

**Sharpness of the cap for squared tables.** Duplicate every direction for two owners. Each owner alone can receive ones on its own labels and zeros elsewhere, by taking $r=0$. Their midpoint in squared coordinates is $1/2$ everywhere. If this is a branch, one entire copy must be scalar, forcing the cap after normalizing $r$. Thus the cap is necessary for convexity of squared branch tables for all assignments. An ordinary mixture of correlations would instead give $t_j=1/2$. The two midpoint arguments have different conclusions.

## 3. Realization in three direction dimensions

In dimension three let $\Gamma(n)=n\cdot\sigma$ with the Pauli matrices. Take the unit vector given by vectorizing $\sqrt{\rho}$, where $\rho=(I+r\cdot\sigma)/2$. On the matrix space Alice acts by left multiplication and the active owner by right multiplication. Scalar owners can attain every value with absolute value at most $|\langle n,r\rangle|$. For an active label the maximum correlation over Hermitian contractions is $\|\sqrt{\rho}\,\Gamma(n)\sqrt{\rho}\|_1$, attained by its matrix sign. The Hermitian matrix inside has trace $\langle n,r\rangle$ and determinant $-(1-\|r\|^2)/4$. Its trace norm is therefore the square root of the right side of (3). Scaling each reply realizes every target, using zero when the maximum vanishes. Thus in the cap, (4) characterizes the correlations and yields a realization with at most one nonscalar receiver. No other statistics are prescribed.

For the complementary four-axis obstruction and the distinction between squared and ordinary mixtures see [the classification notes](chsh-volume.md) and [the cap notes](chsh-cap.md).
