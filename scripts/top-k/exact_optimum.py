"""Exact finite top-k constants. See notes/top-k-optimum.md for the proof.

Dependencies: sympy, z3-solver. Combinatorial cost grows very quickly.
Run only on authorized instances. Cache files store completed support pairs.
"""
import argparse
import json
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path

import sympy as sp
import z3

L = sp.Symbol("L")
ONE = sp.Integer(1)


def rays(n, k):
    # Monochrome level sets suffice for k <= 2.
    if k <= 2:
        return [x for x in product((0, 1), repeat=n) if min(x) != max(x)]
    basis = [sp.eye(n).row(i) for i in range(n)]
    diff = [a-b for a in basis for b in basis]
    planes = set()
    for row in basis + [a-b for a, b in combinations(diff, 2)]:
        if not any(row):
            continue
        r = tuple(row)
        planes.add(min(r, tuple(-x for x in r)))
    out = set()
    for sub in combinations(sorted(planes), n-1):
        null = sp.Matrix(sub).nullspace()
        if len(null) != 1:
            continue
        v = null[0]
        if max(v) <= 0:
            v = -v
        if min(v) == 0:
            out.add(tuple(map(int, v * sp.ilcm(*(a.q for a in v)))))
    return sorted(out)


def scores(b, x):
    n = len(x)
    pos = [b.index(i) if i in b else len(b) for i in range(n)]
    after = [[j for j in range(n) if j == i or pos[j] > pos[i]] for i in range(n)]
    Z = [min(x[j] for j in after[i]) for i in range(n)]
    I = max(x[i]-Z[i] for i in range(n))
    return [v - I * L for v in Z]


def supports(n, k, mode):
    # Smaller supports can be padded, then perturbed strictly positively.
    pool = rays(n, k)
    first = tuple(range(k))
    rest = (b for b in permutations(range(n), k) if b != first)
    for others in combinations(rest, n-1):
        B = (first,) + others
        actions = (combinations(pool, n) if mode == "random"
                   else product(*[[x for x in pool if x[i]] for i in range(n)]))
        for X in actions:
            yield B, X


def matrix(B, X, mode):
    n = len(B)
    if mode == "pure":
        return sp.Matrix(n, n, lambda i, j: scores(B[j], X[i])[i]), ()
    u = sp.symbols(f"u1:{n}")
    weights = (ONE,) + u
    rows = [[scores(b, x) for x in X] for b in B]
    return sp.Matrix(n, n, lambda i, j: sum(w*r[j][i] for w, r in zip(weights, rows))), u


def feasible(M, variables, l):
    # Strict feasibility at a rational L. Z3 uses exact real arithmetic.
    u = [z3.Real(str(v)) for v in variables]
    z = [z3.Real("z%d" % i) for i in range(M.cols)]
    def term(e):
        if e in variables:
            return u[variables.index(e)]
        if e.is_Rational:
            return z3.RealVal(str(e))
        if e.is_Mul:
            return z3.Product(*map(term, e.args))
        if e.is_Add:
            return z3.Sum(*map(term, e.args))
        raise ValueError(e)
    S = z3.SolverFor("QF_NRA")
    S.add(z[0] == 1)
    S.add([v > 0 for v in u+z])
    A = M.subs(L, l)
    for i in range(A.rows):
        S.add(z3.Sum([term(A[i, j])*z[j] for j in range(A.cols)]) > 0)
    answer = S.check()
    if answer == z3.unknown:
        raise RuntimeError(S.reason_unknown())
    return answer == z3.sat


def factors(exprs):
    out = set()
    for e in exprs:
        if not e.is_number:
            out.update(f for f, _ in sp.factor_list(e)[1])
    return out


def project(M, variables):
    # Only full-dimensional cells are needed because the cuts are strict.
    polys = set(variables)
    for k in range(1, M.rows+1):
        polys.update(factors(M.extract(i, j).det() for i in combinations(range(M.rows), k)
                             for j in combinations(range(M.cols), k)))
    for x in reversed(variables):
        q = [p for p in polys if p.has(x)]
        polys.difference_update(q)
        polys.update(factors(sp.Poly(p, x).LC() for p in q))
        polys.update(factors(sp.discriminant(p, x) for p in q))
        polys.update(factors(sp.resultant(p, r, x) for p, r in combinations(q, 2)))
    return polys


def endpoint(M, variables, floor):
    if not feasible(M, variables, floor):
        return floor
    factors1 = project(M, variables)
    roots = {r for f in factors1 for r in sp.real_roots(f, radicals=False) if r > floor}
    roots = [floor] + sorted(roots)
    lo, hi = 0, len(roots)-1
    if hi == 0:
        raise AssertionError("no endpoint")
    while lo < hi:
        m = (lo+hi)//2
        a, b = roots[m], roots[m+1]
        scale = 2
        while True:
            sample = (sp.floor(a*scale)+1)/scale
            if a < sample < b:
                break
            scale *= 2
        if feasible(M, variables, sample):
            lo = m+1
        else:
            hi = m
    return roots[lo]


def solve(n, k, mode, cache):
    if not 1 <= k <= n:
        raise ValueError("require 1 <= k <= n")
    if n == 1:
        return ONE
    # Global lower bounds from the two equal opposite camps.
    floor = sp.Rational(1, 2) if mode == "random" else ONE
    best = floor
    cache.mkdir(exist_ok=True, parents=True)
    for B, X in supports(n, k, mode):
        key = sha256(repr((n, k, mode, B, X)).encode()).hexdigest()
        path = cache / (key + ".json")
        if path.is_file():
            coeff, index = json.loads(path.read_text())
            r = sp.real_roots(sp.Poly.from_list(coeff, L), radicals=False)[index]
        else:
            r = endpoint(*matrix(B, X, mode), floor)
            p = sp.Poly(sp.minpoly(r, L), L)
            data = [list(map(int, p.all_coeffs())), sp.real_roots(p, radicals=False).index(r)]
            tmp = path.with_suffix(".tmp")
            tmp.write_text(json.dumps(data))
            tmp.replace(path)
        if r > best:
            best = r
            print("active", B, X, best, flush=True)
    return 1+2*best


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("mode", choices=["random", "pure"])
    ap.add_argument("--cache", type=Path, required=True)
    args = ap.parse_args()
    result = solve(args.n, args.k, args.mode, args.cache)
    print("D =", result, "approx.", result.evalf(16))
    print("minimal polynomial:", sp.minpoly(result))
