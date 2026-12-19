"""Exact weighted Gram reduction for one specified model (standard library only).

python scripts/rotation_unified.py < scripts/rotation_unified.json
Entries must be integers or rational strings. Group labels in output are 1-based.
A null KK dimension does not rule out other solutions.
"""
from fractions import Fraction as F
import json
import sys


def rational(x):
    if type(x) not in (int, str):
        raise ValueError("use integers or quoted rationals")
    return F(x)


def check_gram(G):
    """Positive semidefiniteness by exact successive Schur complements."""
    if any(len(row) != len(G) for row in G) or G != list(map(list, zip(*G))):
        raise ValueError("Gram matrix must be square and symmetric")
    H = G
    while H:
        pivot, tail = H[0][0], H[0][1:]
        if pivot < 0 or (not pivot and any(tail)):
            raise ValueError("Gram matrix is not positive semidefinite")
        H = [[a - x*y/pivot if pivot else a for a, y in zip(row[1:], tail)]
             for row, x in zip(H[1:], tail)]


def analyze(model):
    Q = [rational(x) for x in model["Q"]]
    G = [[rational(x) for x in row] for row in model["G"]]
    if not Q or len(G) != len(Q):
        raise ValueError("need one Gram row per charge")
    check_gram(G)
    w = [x*x for x in Q]
    K = [[x*y for x, y in zip(row, w)] for row in G]
    lam = max(sum(w), max(sum(map(abs, row)) for row in K))
    active = [i for i, x in enumerate(w) if x]
    if not active:
        return {"vacuum": True, "groups": [], "Lambda": "0"}

    groups = [active]
    while True:
        refined = []
        for group in groups:
            split = {}
            for i in group:
                key = tuple(sum(K[i][j] for j in block) for block in groups)
                split.setdefault(key, []).append(i)
            refined.extend(split.values())
        if len(refined) == len(groups):
            break
        groups = refined

    W = [sum(w[i] for i in group) for group in groups]
    C = [[sum(K[group[0]][j] for j in block) for block in groups] for group in groups]
    H = [[x/y for x, y in zip(row, W)] for row in C]
    check_gram(H)
    reduced = max(sum(W), max(sum(map(abs, row)) for row in C))
    if reduced > lam:
        raise ArithmeticError("compression bound")
    dim = None
    if len(H) == 1 and H[0][0] > 2:
        candidate = 2 + 2/(H[0][0]-2)
        if candidate.denominator == 1 and candidate >= 4:
            dim = int(candidate)
    return {"groups": [[i+1 for i in g] for g in groups],
            "group_charge_squared": list(map(str, W)),
            "group_gram": [list(map(str, row)) for row in H],
            "Lambda": str(lam), "group_Lambda": str(reduced),
            "single_profile_KK_dimension": dim}


if __name__ == "__main__":
    print(json.dumps(analyze(json.load(sys.stdin)), indent=2))
