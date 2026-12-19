"""Integer certificates for ordered top-(n-2). See notes/top-k-path.md.

python3 Projection.py                  # standard library only
python3 Projection.py --generate       # needs scipy, regenerates missing nodes
"""
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, lcm
from fractions import Fraction
from pathlib import Path
from collections import Counter
import json
import sys


def require(b, msg):
    if not b:
        raise ValueError(msg)


@cache
def orders(m):
    return [p for k in range(m-2, m+1) for p in permutations(range(m), k)]


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def raw_vertices():
    # Homogeneous coordinates x2,x3,M,X. The slice is X=1.
    e = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    M, X = e[-2:]
    zero = (0,)*4
    x = [X, zero, *e[:2]]
    # Five facets, plus all equality planes that cross the interior.
    planes = set(e[:2] + [sub(M, X)] + [sub(a, M) for a in e[:2]])

    def switches(vs):
        for a, b in combinations(vs, 2):
            u = sub(a, b)
            # Test the apex and the four corners of the square base.
            vals = [u[3]] + [u[3]+u[2]+i*u[0]+j*u[1] for i, j in product(range(2), repeat=2)]
            if min(vals) < 0 < max(vals):
                s = gcd(*u) * (1 if next(t for t in u if t) > 0 else -1)
                planes.add(tuple(t//s for t in u))

    for p in orders(4):
        d = {zero} | {sub(x[a], x[b]) for a in p for b in range(4) if above(p, a, b)}
        d.update(sub(M, x[b]) for b in range(4) if b not in p)
        if 0 in p:
            d.add(sub(X, M))
            switches({M} | {x[b] for b in range(4) if above(p, 0, b)})
        switches(d)
    out = set()
    for rows in combinations(planes, 3):
        v = [(-1)**j * det([r[:j]+r[j+1:] for r in rows]) for j in range(4)]
        if v[-1]:
            scale = gcd(*v) * (1 if v[-1] > 0 else -1)
            v = tuple(t//scale for t in v)
            if admissible(v):
                out.add(v)
    return out


def admissible(v):
    return min(v) >= 0 and max(v[:2]) <= v[2] <= v[3] and v[3] > 0


def above(p, a, b):
    return a in p and (b not in p or p.index(a) < p.index(b))


# Stable IDs shared by the certificate rows. Zero cap is handled separately.
V = {1: (0,0,1,1), 3: (0,1,1,1), 4: (0,1,1,2), 6: (1,0,1,1),
     7: (1,0,1,2), 10: (1,1,1,1), 11: (1,1,1,2), 12: (1,1,2,2),
     13: (1,1,2,3), 15: (1,2,2,3), 16: (1,2,3,4), 18: (2,1,2,3), 19: (2,1,3,4)}
APEX = (0,0,0,1)


def score(p, v, num, den):
    x2, x3, M, X = v
    x = (X, 0, x2, x3)
    drops = [0] + [x[a]-x[b] for a in p for b in range(4) if above(p, a, b)]
    drops.extend(M-x[b] for b in range(4) if b not in p)
    z = X
    if 0 in p:
        drops.append(X-M)
        z = min([M] + [x[b] for b in range(4) if above(p, 0, b)])
    return den*z - num*max(drops)


@cache
def profile(v):
    # Keep z and D separately. The decomposition then works at every L.
    return tuple(score(p, v, a, b) for p in orders(4) for a, b in [(0,1), (-1,0)])


@cache
def splits(v):
    if v == APEX or v in V.values():
        return True
    for t in [APEX, *V.values()]:
        u = sub(v, t)
        if admissible(u) and sub(profile(v), profile(t)) == profile(u) and splits(u):
            return True
    return False


@cache
def attack(m, names, j, num=241, den=200):
    return [score(tuple(names.index(b) for b in p if b in names), V[j], num, den)
            for p in orders(m)]


@cache
def high(m, i):
    return [1000*int(i in p)-453 for p in orders(m)]


def path_rows(m):
    # ... A -> B -> C ~ D. At m=5 the extra name is prepended.
    b, c, d = m-3, m-2, m-1
    return [high(m, i) for i in range(m-1)] + [
        [454-1000*int(d in p) for p in orders(m)],
        [342-1000*int(above(p, c, d)) for p in orders(m)],
        [1000*int(c not in p and d not in p)-205 for p in orders(m)],
        [703+450*int(b not in p and d not in p)-1000*int(b in p) for p in orders(m)]]


def valid(rows, w):
    if len(w) != len(rows) or not all(type(a) is int and a >= 0 for a in w) or not any(w):
        return False
    nz = [([a*y for y in row]) for row, a in zip(rows, w) if a]
    return all(sum(col) <= 0 for col in zip(*nz, strict=True))


def find(rows):
    import numpy as np
    from scipy.optimize import linprog
    # Solver output is untrusted, even in generation mode.
    a = np.array(rows, dtype=float)
    scale = np.abs(a).max(axis=1)
    z = (a.T / scale)
    n = len(rows)
    r = linprog([0]*n+[1], A_ub=np.c_[z, -np.ones(len(z))], b_ub=np.zeros(len(z)),
                A_eq=[[1]*n+[0]], b_eq=[1], bounds=[(0,None)]*n+[(None,None)])
    require(r.success, r.message)
    if r.fun > 1e-8:
        return None
    weights = r.x[:-1]/scale
    weights /= weights.max()
    for k in (12, 100, 1000, 10000, 1000000, 100000000):
        q = [Fraction(float(w)).limit_denominator(k) for w in weights]
        t = lcm(*(v.denominator for v in q))
        w = [int(t*v) for v in q]
        if valid(rows, w):
            return w
    raise ValueError((weights, r.fun))


generate = sys.argv[1:] == ['--generate']
filename = Path(__file__).with_name('Projection.jsonl')
cert = dict(json.loads(s) for s in filename.read_text().splitlines()) if filename.exists() else {}
used = set()
counts = Counter()


def prove(tag, ids, rows, optional=False):
    key = tag + '/' + ','.join(map(str, ids))
    if key not in cert and generate:
        w = find(rows)
        if w is not None:
            with filename.open('a') as f:
                print(json.dumps([key, w], separators=(',', ':')), file=f)
            cert[key] = w
    if key not in cert and optional:
        return False
    require(key in cert and valid(rows, cert[key]), key)
    if tag == 'cap':
        require(any(cert[key][:-1]), 'need a strictly positive summand')
    counts[tag] += 1
    used.add(key)
    return True


def cycle(m, ids):
    rows = [high(m, i) for i in range(m)]
    # Project the first m edges onto consecutive blocks of four.
    # If necessary re-test the two smallest IDs, each omitting offset 3.
    for i, j in enumerate(ids):
        if i < m:
            names = tuple((i+t) % m for t in range(4))
        else:
            start = sorted(range(m), key=lambda u: ids[u])[i-m]
            names = tuple((start+t) % m for t in (0, 1, 2, 4))
        rows.append(attack(m, names, j, 6, 5) if m == 4 else attack(m, names, j))
    limit = 4 if m == 4 else 7
    if prove('cycle4' if m == 4 else 'five', ids, rows, optional=len(ids)<limit):
        return
    for j in V:
        if len(ids) >= m or j >= ids[0]:
            cycle(m, ids+[j])


def paths():
    require(V[10] == (1,1,1,1) and V[3] == (0,1,1,1) and V[4] == (0,1,1,2), V)
    for i, j in product(V, repeat=2):
        # j=10 is impossible at the cubic root, j=3,4 give a shortcut.
        if j in (3,4,10):
            continue
        rows = path_rows(4) + [attack(4, (0,1,2,3), i), attack(4, (1,2,3,0), j)]
        if prove('suffix', [i,j], rows, optional=True):
            continue
        prove('cap', [i,j], rows+[[1000*int(0 in p)-703 for p in orders(4)]])
        base = path_rows(5) + [attack(5, (1,2,3,4), i), attack(5, (2,3,4,1), j)]
        for k in V:
            prove('extend', [i,j,k], base+[attack(5, (0,1,2,3), k)])


if __name__ == '__main__':
    vertices = raw_vertices()
    require(APEX in vertices and set(V.values()) <= vertices, 'missing vertex')
    for v in vertices:
        require(splits(v), v)
    print(len(vertices), 'raw vertices covered by', len(V), 'templates and the apex')
    paths()
    for j in V:
        cycle(4, [j])
        cycle(5, [j])
    require(set(cert) == used, 'unused entries')
    print('verified', len(used), dict(counts))
