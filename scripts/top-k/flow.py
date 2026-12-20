"""Exact checkable fixed-winner, fixed-zero certificates for ordered top-k.

The search uses SciPy/HiGHS. Verification uses only Python's standard library.
Input is one JSON instance with n, ballots, winner, zero. Add --verify to read
a previous output (including the instance) and check it without an LP solver.
"""

from fractions import Fraction as Q
import json
import sys


def validate(instance):
    n, votes = instance["n"], instance["ballots"]
    w, b = instance["winner"], instance["zero"]
    if type(n) is not int or n < 1 or not votes:
        raise ValueError("Need positive n and a nonempty voter list")
    k = len(votes[0])
    for row in votes:
        if len(row) != k or len(set(row)) != k:
            raise ValueError("Each ballot must have the same number of distinct names")
        if any(type(a) is not int or a not in range(n) for a in [w, b, *row]):
            raise ValueError("Use labels 0,...,n-1")
    return n, votes, w, b


def parent(n, vote):
    if not vote:
        return list(range(n))
    pred = [vote[-1]] * n
    pred[vote[0]] = vote[0]
    for a, b in zip(vote, vote[1:]):
        pred[b] = a
    return pred


def attack(n, votes, w, x):
    # Scan each ballot backwards. All unlisted names are incomparable.
    value = base = Q(0)
    for row in votes:
        omitted = set(range(n)).difference(row)
        suffix = min((x[a] for a in omitted), default=max(x))
        gain, drop = x[w], Q(0)
        for a in reversed(row):
            suffix = min(suffix, x[a])
            drop = max(drop, x[a] - suffix)
            if a == w:
                gain = suffix
        value += gain
        base += drop
    return value, base


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(result):
    n, votes, w, b = validate(result["instance"])
    x = list(map(Q, result["radii"]))
    require(len(x) == n and min(x) >= 0 and x[b] == 0, "Invalid attack")
    gain, drop = attack(n, votes, w, x)
    if result["distortion"] == "infinity":
        require(drop == 0 and gain > 0, "Invalid infinite witness")
        return
    L = Q(result["budget"])
    require(L >= 0 and Q(result["distortion"]) == 1 + 2 * L, "Invalid bound")
    require(gain == L * drop and (drop > 0 or L == 0), "Lower bound failed")
    total = [Q(0)] * n
    for vote, flows in zip(votes, result["flow"], strict=True):
        pred = parent(n, vote)
        local = [Q(0)] * n
        local[w] = Q(1)
        for a, amount in zip(range(n), flows, strict=True):
            t = Q(amount)
            require(t >= 0, "Negative flow")
            local[pred[a]] -= t
            local[a] += t
        require(sum(max(-z, 0) for z in local) <= L, "Ballot budget exceeded")
        total = [u + v for u, v in zip(total, local)]
    require(total == [len(votes) * (a == b) for a in range(n)], "Balance failed")


def solve(instance):
    n, votes, w, b = validate(instance)
    m = len(votes)
    parents = [parent(n, row) for row in votes]
    followers = [set() for _ in range(n)]
    for row in parents:
        for a, u in enumerate(row):
            followers[u].add(a)
    seen, todo = {w}, [w]
    while todo:
        for a in followers[todo.pop()]:
            if a not in seen:
                todo.append(a)
                seen.add(a)
    if b not in seen:
        result = dict(instance=instance, distortion="infinity",
                      radii=[int(a in seen) for a in range(n)])
        verify(result)
        return result

    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix

    size = m * n
    eq = lil_matrix((n, 2 * size + 1))
    ub = lil_matrix((size + m, 2 * size + 1))
    rhs = np.zeros(size + m)
    target = np.zeros(n)
    target[b] += m
    target[w] -= m
    for i, row in enumerate(parents):
        for a, u in enumerate(row):
            j = i * n + a
            if u != a:
                eq[a, j], eq[u, j] = 1, -1
                ub[j, j], ub[i*n+u, j] = -1, 1
            ub[j, size+j] = -1
            rhs[j] = int(a == w)
            ub[size+i, size+j] = 1
        ub[size+i, -1] = -1
    obj = np.zeros(2 * size + 1)
    obj[-1] = 1
    lp = linprog(obj, ub.tocsr(), rhs, eq.tocsr(), target, method="highs")
    if not lp.success:
        raise RuntimeError(lp.message)

    def rational(v):
        return Q(float(v)).limit_denominator(1_000_000)

    L = rational(lp.fun)
    z = lp.eqlin.marginals
    x = [max(Q(0), rational(t)) for t in z[b] - z] if L else [Q(0)] * n
    flow = [[str(rational(v)) for v in row] for row in lp.x[:size].reshape(m, n)]
    result = dict(instance=instance, budget=str(L), distortion=str(1 + 2 * L),
                  radii=list(map(str, x)), flow=flow)
    verify(result)
    return result


if __name__ == "__main__":
    data = json.load(sys.stdin)
    if sys.argv[1:] == ["--verify"]:
        verify(data)
        print("verified")
    elif not sys.argv[1:]:
        print(json.dumps(solve(data), indent=2))
    else:
        raise SystemExit("Usage: python flow.py [--verify]")
