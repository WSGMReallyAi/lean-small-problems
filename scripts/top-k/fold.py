"""Exact envelopes for top-k voting. Run with JSON on stdin, see notes/top-k-fold.md."""
from fractions import Fraction as Q
from heapq import heapify, heappop, heappush
import json
import sys


def data(n, rows):
    if type(n) is not int or n < 1 or not rows:
        raise ValueError("positive n and nonempty ballots required")
    for r in rows:
        if (len(r) != len(rows[0]) or len(set(r)) != len(r)
                or any(type(a) is not int or not 0 <= a < n for a in r)):
            raise ValueError("invalid ordered top-k ballots")


def envelope(rows, u, d):
    """Multi-source Dijkstra on reversed edges, using suffix nodes."""
    n = len(u)
    data(n, rows)
    if len(rows) != len(d) or min(d) < 0:
        raise ValueError("need one nonnegative length per ballot")
    pred = [[] for _ in u]
    for r, cost in zip(rows, d):
        if not r:
            continue
        base = len(pred)
        pred.extend([] for _ in r)
        for j, a in enumerate(r):
            node = base + j
            pred[node].append((a, cost))
            if j:
                pred[node].append((node - 1, 0))
                pred[a].append((node - 1, 0))
        for a in set(range(n)).difference(r):
            pred[a].append((base + len(r) - 1, 0))
    dist = list(u) + [None] * (len(pred) - n)
    queue = [(v, a) for a, v in enumerate(u)]
    heapify(queue)
    while queue:
        v, a = heappop(queue)
        if dist[a] != v:
            continue
        for b, cost in pred[a]:
            if dist[b] is None or dist[b] > v + cost:
                dist[b] = v + cost
                heappush(queue, (v + cost, b))
    return dist[:n]


def evaluate(rows, x):
    """Return all drops and the whole suffix table."""
    n = len(x)
    data(n, rows)
    d, z = [], []
    for r in rows:
        gain = list(x)
        v = min((x[a] for a in set(range(n)).difference(r)), default=None)
        for a in reversed(r):
            v = x[a] if v is None else min(x[a], v)
            gain[a] = v
        z.append(gain)
        d.append(max(a-b for a, b in zip(x, gain)))
    return d, z


def restore(rows, lo, u, d, z):
    """Greatest realization in a box, or None when exact data are inconsistent."""
    n = len(u)
    data(n, rows)
    if (len(lo) != n or len(d) != len(rows) or len(z) != len(rows)
            or any(len(t) != n for t in z)):
        raise ValueError("data dimensions")
    y = list(u)
    for r, v, t in zip(rows, d, z):
        absent = set(range(n)).difference(r)
        for a in absent:
            y[a] = min(y[a], t[a])
        later = min((t[a] for a in absent), default=None)
        for a in reversed(r):
            fixed = later is None or t[a] < later
            y[a] = min(y[a], t[a] if fixed else t[a] + v)
            later = t[a] if later is None else min(later, t[a])
    if all(a <= b for a, b in zip(lo, y)) and evaluate(rows, y) == (d, z):
        return y
    return None


def solve(req):
    rows, u = req["ballots"], list(map(Q, req["upper"]))
    d = list(map(Q, req["drops"]))
    if "gains" in req:
        lo = list(map(Q, req.get("lower", [0] * len(u))))
        z = [list(map(Q, t)) for t in req["gains"]]
        x = restore(rows, lo, u, d, z)
        if x is None:
            return {"feasible": False}
    else:
        if "lower" in req:
            raise ValueError("lower only used for exact restoration")
        x = envelope(rows, u, d)
    actual, table = evaluate(rows, x)
    return dict(radii=x, drops=actual, gains=table)


if __name__ == "__main__":
    print(json.dumps(solve(json.load(sys.stdin, parse_float=Q)), default=str))
