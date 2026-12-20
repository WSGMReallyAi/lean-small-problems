"""Choose a winner for ordered top-(n-2) reports using exact arithmetic.

Run with a JSON array of ballots on standard input. Candidate labels are
0,...,n-1. See notes/top-k-uniform.md and notes/top-k-quota.md (n >= 5) and notes/top-k-all.md (n = 3,4).
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
import json
import sys

from quota import certify, six, veto


def _ticket(ballots, ranks, pool: set[int], level: dict[int, int] | None = None) -> int:
    # Nine ordinary pairs and one priority pair implement Pack.rate.
    # Ranks tie only for the two omissions, so priority cannot change
    # any reported comparison. Equal levels keep opposite tie breaks.
    pairs = 1 if level is None else 10
    tokens = Counter()
    for vote in ballots:
        tokens[next(a for a in vote if a in pool)] += 2 * pairs
    for row in ranks:
        for j in range(pairs):
            for sign in (1, -1):
                label = max(tokens, key=lambda a: (
                    row[a], level[a] if level is not None and j == 9 else 0, sign * a))
                tokens[label] -= 1
                if not tokens[label]:
                    del tokens[label]
    return label


def _weighted(ballots, ranks, successor, comparisons):
    # Extend by the identity outside this set, as in Pack.level.
    pool = set(successor)
    cheap = {a for a in pool if 500 * comparisons(a, successor[a])[0] <= 71 * len(ballots)}
    targets = {successor[a] for a in cheap}
    level = {a: 0 if a in cheap else 1 if a in targets else 2 for a in pool}
    return _ticket(ballots, ranks, pool, level)


def _transfers(ballots, ranks, successor, comparisons, hits):
    """Simultaneous transfers at L=67/50. Extend the map by the identity."""
    size, n = len(ballots), len(hits)
    k = n - 2
    pool = set(successor)
    target = [successor.get(a, a) for a in range(n)]
    donor = [3 * comparisons(a, target[a])[0] < size - hits[a] for a in range(n)]
    cheap = {a for a in pool if 1000 * comparisons(a, target[a])[0] <= 156 * size}
    pred = {target[a]: a for a in cheap}
    if len(pred) != len(cheap):
        raise ValueError("expected successors on a simple cycle")

    def offer(b, w):
        if donor[w]:
            return 0
        if donor[b]:
            return 25
        bw, q = comparisons(b, w)
        if (b in pred and pred[b] != w and 1000*q > 99*size and
                30*size < 100*bw < 38*size and 100*comparisons(w, b)[0] > 44*size):
            return 11
        return 6 if b in cheap and target[b] == w else 0

    fees = []
    for row in ranks:
        a, b = (u for u in range(n) if row[u] == k)
        transfer = offer(a, b) - offer(b, a)
        fees.append({a: 100 + transfer, b: 100 - transfer})
    return fees


def _stride(ballots, ranks, successor, comparisons, hits):
    fees = _transfers(ballots, ranks, successor, comparisons, hits)
    return veto(ballots, ranks, set(successor), fees, 200)


def select(ballots: list[list[int]]) -> tuple[int, str]:
    """Return one winner, breaking ties by label and processing votes in order."""
    if not ballots or not ballots[0]:
        raise ValueError("Provide at least one ballot of positive length.")
    size = len(ballots)
    k = len(ballots[0])
    n = k + 2
    names = range(n)
    ranks = []
    hits = [0] * n
    for vote in ballots:
        if (len(vote) != k or any(type(a) is not int or a not in names for a in vote)
                or len(set(vote)) != k):
            raise ValueError(f"Each report needs {k} different labels from 0 to {n - 1}.")
        row = [k] * n
        for position, a in enumerate(vote):
            hits[a] += 1
            row[a] = position
        ranks.append(row)

    @cache
    def comparisons(a: int, b: int) -> tuple[int, int]:
        ahead = sum(row[a] < row[b] for row in ranks)
        omitted = sum(row[a] == row[b] == k for row in ranks)
        return ahead, omitted

    def covered(c: int, L: Q) -> bool:
        # Check Bridge.paid or Bridge.Protected using the observed comparisons.
        if (9 - 5 * L) * size <= (3 + L) * hits[c]:
            return True
        for b in names:
            if b == c:
                continue
            ahead, pair = comparisons(b, c)
            if ahead >= size - L * (size - hits[c]):
                continue
            reverse = size - ahead - pair
            if ((1 + L) * reverse + L * pair < size
                    or size - L * (size - ahead) > pair
                    or (2 - L) * size > hits[c] + pair):
                return False
        return True

    uniform = Q(67, 50)

    def cycle_rule(L: Q) -> int | None:
        # A necessary graph on the original profile. Every real internal
        # failure survives both the direct test and each three-name test.
        def f(count: int) -> Q:
            return size - L * (size - count)

        def safe(a: int, b: int) -> bool:
            h, q = comparisons(a, b)
            return (1 + L) * h + L * q >= size

        def possible(a: int, b: int) -> bool:
            if a == b or safe(a, b):
                return False
            ab = comparisons(a, b)[0]
            for c in names:
                if c in (a, b) or not safe(a, c):
                    continue
                ac = comparisons(a, c)[0]
                bc = comparisons(b, c)[0]
                if ab >= f(bc) and L * (ac - bc) >= (2 - L) * size - hits[a] - ab:
                    return False
            return True

        low = {a for a in names if 7 * hits[a] < 3 * size}
        pool = sorted(a for a in names if a not in low
                      and all(comparisons(a, b)[0] >= f(hits[b]) for b in low))
        if not pool:
            raise AssertionError("The initial pool cannot be empty.")
        # Keep one successor per vertex. Advance it only when the current
        # edge has been disproved. No search through possible cycles.
        pending = {a: iter(pool) for a in pool}
        successor = {}
        path = []
        pos = {}
        a = pool[0]
        while True:
            if a in pos:
                cycle = set(path[pos[a]:])
                if len(cycle) < 3:
                    raise AssertionError("The direct tests forbid short cycles.")
                if L == uniform:
                    current = {x: successor[x] for x in cycle}
                    w = _stride(ballots, ranks, current, comparisons, hits)
                else:
                    w = _ticket(ballots, ranks, cycle)
                    # Only this particular ticket winner can use this test.
                    if (3 + L) * hits[w] < (9 - 5 * L) * size:
                        if L != Q(4, 3) or any(2 * hits[x] <= size for x in cycle):
                            return None
                        if 5 * comparisons(w, successor[w])[0] + 9 * hits[w] < 6 * size:
                            current = {x: successor[x] for x in cycle}
                            w = six(ballots, ranks, current)
                            if w is None:
                                allocation = certify(ballots, ranks, current)
                                if "edge" not in allocation:
                                    return None
                                w = allocation["edge"][0]
                del successor[w]
                a = w
                path.clear()
                pos.clear()
            if a not in successor:
                b = next((b for b in pending[a] if possible(a, b)), None)
                if b is None:
                    return a
                successor[a] = b
            pos[a] = len(path)
            path.append(a)
            a = successor[a]

    if n >= 5:
        L = Q(4, 3)
        if not all(covered(c, L) for c in names):
            w = cycle_rule(L)
            if w is not None:
                return w, str(1 + 2 * L)
            L = max(L, max(min(Q(2 * size, 2 * size - t), Q(9 * size - 3 * t, 5 * size + t))
                           for t in hits))
            if L > uniform:
                w = cycle_rule(uniform)
                if w is None:
                    raise AssertionError("Weighted veto must eliminate a possible edge.")
                return w, str(1 + 2 * uniform)
        bound = str(1 + 2 * L)
        low = {a for a in names if 7 * hits[a] < 3 * size}
    elif n == 4:
        bound = "1 + 2*sqrt(2)"
        low = {a for a in names if 2 * hits[a] ** 2 < (size - hits[a]) ** 2}
    else:
        bound = "5"
        low = {a for a in names if 3 * hits[a] < size}

    def safe_score(a: int, b: int) -> bool:
        ahead, omitted = comparisons(a, b)
        if n == 3:
            return ahead + 2 * (ahead + omitted) >= size
        if n == 4:
            return 2 * (ahead + omitted) ** 2 >= (size - ahead) ** 2
        return ahead + L * (ahead + omitted) >= size

    def keep_against(a: int, b: int) -> bool:
        if n < 5:
            return safe_score(a, b)
        ahead, _ = comparisons(a, b)
        return ahead >= size - L * (size - hits[b])

    pool = {a for a in names if a not in low and all(keep_against(a, b) for b in low)}
    if not pool:
        raise AssertionError("The matching bound rules out an empty initial pool.")
    while True:
        c = min(pool, key=lambda a: (hits[a], a))
        if n >= 5 and (9 - 5 * L) * size <= (3 + L) * hits[c]:
            break
        if n < 5 and 2000 * hits[c] > 993 * size:
            break
        keep = {a for a in pool if a != c and keep_against(a, c)}
        if not keep:
            return c, bound
        pool = keep

    if len(pool) == 1:
        return next(iter(pool)), bound
    if len(pool) == 2:
        a, b = sorted(pool)
        return (a if safe_score(a, b) else b), bound

    return _ticket(ballots, ranks, pool), bound


def winner(ballots: list[list[int]]) -> int:
    return select(ballots)[0]


if __name__ == "__main__":
    a, upper = select(json.load(sys.stdin))
    if sys.argv[1:] == ["--bound"]:
        print(json.dumps(dict(winner=a, upper=upper)))
    elif not sys.argv[1:]:
        print(a)
    else:
        raise SystemExit("Usage: python winner.py [--bound]")
