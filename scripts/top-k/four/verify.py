"""Exact proof checker for R(4,2). See notes/top-k-four.md.
All simplex certificates use integers. Polynomial checks use SymPy over QQ.
"""
from itertools import combinations, permutations, combinations_with_replacement
from pathlib import Path
from collections import Counter
import gzip
import json

ROOT = Path(__file__).resolve().parent
BALLOTS = list(permutations(range(4), 2))
STATS = Counter()
FLOOR = 64343535
UNIT = 100000000


def require(condition, *context):
    if not condition:
        raise ValueError(context)


def scenarios(x):
    # Direct evaluation from the suffix definition. Bit i is set for a zero radius.
    radius = [int(not (x >> i & 1)) for i in range(4)]
    for b in BALLOTS:
        pos = [b.index(i) if i in b else 2 for i in range(4)]
        gain = [min(radius[j] for j in range(4) if i == j or pos[i] < pos[j])
                for i in range(4)]
        yield gain + [max(r - g for r, g in zip(radius, gain))]


def residual(X, j, tree):
    # The heavy triple X[j] contributes zero on the six restricted ballots.
    # Certify the other three rays there, conditionally on their total mass.
    S = X[j]
    Y = [t for i,t in enumerate(X) if i != j]
    ids = [i for i in range(4) if S>>i&1]
    M = [list(scenarios(t)) for t in Y]
    def visit(node,V,N):
        if isinstance(node,str):
            i = int(node[1:])
            require(node=='p'+str(i) and (Y[i]&S).bit_count()==2 and
                    all(3*v[i]>=2*N for v in V))
            return
        if len(node)==4:
            i,l,left,right=node
            require(0<=i<l<3)
            for q,child in ((i,left),(l,right)):
                W=[[2*t for t in v] for v in V]
                W[q]=[a+b for a,b in zip(V[i],V[l])]
                visit(child,W,2*N)
            return
        require(len(node)==9 and all(type(t) is int and t>=0 for t in node))
        P=[node[i:i+3] for i in range(0,9,3)]
        require(all(sum(p)>0 for p in P))
        for b,(u,w) in enumerate(BALLOTS):
            if u not in ids or w not in ids:
                continue
            A=[[UNIT*row[b][i]-FLOOR*row[b][4] for i in ids] for row in M]
            R=[[sum(x*y for x,y in zip(p,g)) for g in A] for p in P]
            for i,l in combinations_with_replacement(range(3),2):
                require(sum(x*y+z*w for x,y,z,w in zip(V[i],R[l],V[l],R[i]))<=0)
    visit(tree,[[int(i==l) for l in range(3)] for i in range(3)],1)


def check_tree(X, data, key, sorted_face):
    tree = data[key]
    done = set()
    # Vertices have a common denominator N initially 12, doubled at each bisection.
    M = [list(scenarios(x)) for x in X]
    coeff = [[[UNIT*t - FLOOR*inv for t in g] for *g, inv in rows] for rows in M]
    V = [[12*int(i == j) for j in range(4)] for i in range(4)]
    if sorted_face:
        V = [[0,0,12,0], [0,6,6,0], [4,4,4,0], [0,0,0,12] if X[-1] != 8 else [3]*4]

    def visit(node, V, N):
        if isinstance(node,str) and node.startswith('triple'):
            i=int(node[6:])
            require(X[i].bit_count()==3 and all(3*v[i]>=2*N for v in V))
            if i not in done:
                residual(X, i, data[key+'r'+str(i)])
                done.add(i)
            STATS['triple']+=1
            return
        if node == '*':
            require(sorted_face)
            for v in V:
                require(all(abs(1000000*t - N*c) <= 1000*N
                            for t,c in zip(v[:3], [318398,336445,345157])))
                require(4000*v[3] <= N)
            STATS['critical'] += 1
            return
        if node == 'pair':
            require(sorted_face and X[-1].bit_count() == 2 and all(3*v[3] >= 2*N for v in V))
            STATS['pair'] += 1
            return
        if len(node) == 4:
            i,j,l,r = node
            require(0 <= i < j < 4)
            for m,child in ((i,l),(j,r)):
                W = [[2*c for c in v] for v in V]
                W[m] = [x+y for x,y in zip(V[i], V[j])]
                visit(child, W, 2*N)
            return
        if len(node) == 1:
            node = node[0]
        require(len(node)==16 and all(type(t) is int and t >= 0 for t in node))
        P = [node[i:i+4] for i in range(0,16,4)]
        missing = [i for i in range(4) if sum(P[i])==0]
        # An unnormalized interpolant can vanish only on the nonsingleton face.
        # There the coverage-odds inequality suffices.
        require(all(max(V[i])==N and X[V[i].index(N)].bit_count()>=2 for i in missing))
        for b in range(12):
            A = [row[b] for row in coeff]
            S = [[sum(x*y for x,y in zip(p,g)) for g in A] for p in P]
            for i,j in combinations_with_replacement(range(4),2):
                value = sum(x*y+z*w for x,y,z,w in zip(V[i],S[j],V[j],S[i]))
                require(value <= 0, X,b,V,i,j,value)
        STATS['interpolated'] += 1
    visit(tree, V, 12)


def global_check():
    maps = [[sum(1<<p[i] for i in range(4) if x>>i&1) for x in range(16)]
            for p in permutations(range(4))]
    def canonical(X):
        return min(tuple(sorted(m[x] for x in X)) for m in maps)
    classes = Counter(canonical(X) for X in combinations(range(1,15),4))
    require(len(classes)==68 and sum(classes.values())==1001)
    with gzip.open(ROOT/'certificates.json.gz', 'rt') as f:
        data = json.load(f)
    for X in classes:
        if 0 < sum(x.bit_count()==1 for x in X)<3:
            check_tree(X, data, '-'.join(map(str,X)), False)
    for m in range(1,15):
        if m not in (1,2,4):
            check_tree((1,2,4,m), data, 's'+str(m), True)
    print('1001 supports, 68 orbits, certified leaves', dict(STATS))




def critical_check():
    import sympy as s
    Q = s.Rational
    a,b,d,L = s.symbols('a b d L')
    midpoint = (Q('.318398'), Q('.336445'), 0, Q('.64343536481541024'))
    radii = (Q('.001'), Q('.001'), Q('.00025'), Q('1e-17'))
    lo = midpoint[3]
    hi = lo + radii[3]
    center = {a:Q('.318397775801899614'), b:Q('.336445038059435769'), d:0}
    sol = {**center, L:lo}
    active = (2,5,6,8)

    def lower(f):
        # Taylor expansion with an absolute bound on all nonconstant terms.
        g = s.Poly(f, a,b,d,L, domain=s.QQ).shift_list(list(midpoint))
        return g.TC() - sum(abs(t)*s.prod(r**j for r,j in zip(radii,I))
                            for I,t in g.terms() if any(I))

    def game(m):
        X = (1,2,4,m)
        W = (a,b,1-a-b-d,d)
        R = sum((w*s.Matrix(list(scenarios(x))) for w,x in zip(W,X)), s.zeros(12,5))
        R[:,4] *= -1
        A = R.extract(active, range(5)).col_join(s.Matrix([[1,1,1,1,0]]))
        # Signed cofactors solve A*U = (0,0,0,0,det A).
        U = s.Matrix([(-1)**i*A.minor_submatrix(4,i).det(method='domain-ge')
                      for i in range(5)])
        det = s.expand(sum(U[:4]))
        require((A*U-s.Matrix([0,0,0,0,det])).applyfunc(s.expand) == s.zeros(5,1))
        for f in U[:4]:
            require(lower(-f)>0, 'weight',m,lower(-f))
        for i,f in enumerate(R*U):
            if i not in active:
                require(lower(f)>0,'inactive',m,i,lower(f))
        P = s.expand(L*det-U[4])
        require(lower(-P.diff(d))>0,'derivative',m,lower(-P.diff(d)))
        return A,P.subs(d,0)

    A,P = game(8)
    for m in (3,5,6,7,9,10,11,12,13,14):
        require(s.expand(game(m)[1]-P)==0)
    # Uniform negative definiteness on the rectangle at d=0.
    H = s.hessian(P,(a,b))
    mu = Q('0.1')
    require(lower(-H[0,0]-mu)>0)
    require(lower((H+mu*s.eye(2)).det())>0)
    require(lo>Q(FLOOR, UNIT) and P.subs(sol)>0)
    grad = [P.diff(t).subs(center) for t in (a,b)]
    for t in (lo,hi):
        require(all(abs(g.subs(L,t)) < Q('1e-14') for g in grad))
    require(P.subs(center).subs(L,hi)+Q('1e-28')/mu<0)
    require(all(abs(center[t]-x) < Q('0.000001') for t,x in zip((a,b),midpoint)))
    # At the maximizer the four active ballots yield equal candidate gains.
    # The transposed Cramer system gives a positive row mixture.
    A = A.subs(d,0)
    Y = s.Matrix([(-1)**i*A.minor_submatrix(i,4).det(method='domain-ge') for i in range(5)])
    require((A.T*Y-s.Matrix([0,0,0,0,A.det(method='domain-ge')])).applyfunc(s.expand)
            == s.zeros(5,1))
    for f in Y[:4]:
        require(lower(f)>0, 'row',lower(f))
    # Translate a to the repeated root. For a cubic with constant and linear
    # terms zero, only the constant term can affect the first variation of
    # the discriminant. Its derivative in b vanishes at the stationary point.
    require(s.degree(P,a)==3)
    require(lower(-s.Poly(P,a).LC())>0)
    resultant = s.discriminant(s.discriminant(P,a),b)
    roots = []
    for f,_ in s.factor_list(resultant)[1]:
        poly = s.Poly(f,L)
        if poly.count_roots(lo,hi):
            roots.append(poly)
    require(len(roots)==1 and roots[0].count_roots(lo,hi)==1)
    require(roots[0].is_irreducible)
    print('minimal polynomial in L:', roots[0])
    print('P =', P)
    print('D interval:',1+2*lo,1+2*hi)


if __name__ == '__main__':
    global_check()
    critical_check()
