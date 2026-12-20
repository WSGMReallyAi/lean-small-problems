"""Alternating LP search. Row 0 denotes a block of interchangeable ordinary names.
Only run within the approved scope. An interrupted start is repeated.
"""
import argparse
import itertools as it
import json
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def arrays(d):
    names = range(d + 1)
    ballots = [b for k in range(1, d+2) for b in it.permutations(names, k) if 0 in b]
    radii = [x for x in it.product(range(3), repeat=d+1) if min(x) == 0 and max(x) > 0]
    z = np.empty((len(ballots), len(radii), d+1), dtype=int)
    x = np.array(radii)
    for i, b in enumerate(ballots):
        pos = [b.index(a) if a in b else len(b) for a in names]
        for a in names:
            z[i, :, a] = x[:, [a] + [j for j in names if pos[j] > pos[a]]].min(axis=1)
    return ballots, radii, np.concatenate((z, (x-z).max(axis=2, keepdims=True)), axis=2)


def improve(m):
    # Maximize the smallest gain, normalizing total inversion to one.
    n = len(m)
    res = linprog(np.r_[np.zeros(n), -1], np.c_[-m[:, :-1].T, np.ones(m.shape[1]-1)],
                  np.zeros(m.shape[1]-1), [np.r_[m[:, -1], 0]], [1.0], method="highs")
    if not res.success:
        raise RuntimeError(res.message)
    p = res.x[:-1]
    return p/p.sum(), -res.fun


def certificate(rows, x, a, u, z):
    def rational(p):
        return [(i, Q(float(v)).limit_denominator(10**7)) for i, v in enumerate(p) if v > 1e-9]
    w, y = rational(u), rational(z)
    score = [sum(r*s*int(a[i,j,k]) for i,r in w for j,s in y) for k in range(a.shape[2])]
    d = 1 + 2*min(score[:-1])/score[-1]
    return dict(ballots=[(rows[i], str(v)) for i,v in w], attacks=[(x[j], str(v)) for j,v in y],
                scores=list(map(str, score)), lower=str(d), value=float(d))


def run(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for d, starts in [(2, 25), (3, 55), (4, 120)]:
        b, x, a = arrays(d)
        path = folder / f"{d}.json"
        log = json.loads(path.read_text()) if path.exists() else dict(done=0, best=None)
        for j in range(log["done"], starts):
            rng = np.random.default_rng(17000*d+j)
            u = rng.dirichlet(np.full(len(b), [0.02, 0.2, 1][j % 3]))
            prev = -1
            for step in range(50):
                z, _ = improve(np.einsum("i,ijk->jk", u, a))
                u, val = improve(np.einsum("j,ijk->ik", z, a))
                if val <= prev+1e-10:
                    break
                prev = val
            cert = certificate(b, x, a, u, z)
            if not log["best"] or Q(cert["lower"]) > Q(log["best"]["lower"]):
                log["best"] = dict(start=j, **cert)
            log.update(done=j+1, special=d, rows=len(b), rays=len(x))
            tmp = path.with_suffix('.tmp')
            tmp.write_text(json.dumps(log, indent=2)+'\n')
            tmp.replace(path)
        print(d, log["best"]["value"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    run(parser.parse_args().cache)
