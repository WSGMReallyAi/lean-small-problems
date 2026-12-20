"""Choose a winner for ordered top-(n-2) reports using exact arithmetic.

Run with a JSON array of ballots on standard input. Candidate labels are
0,...,n-1. See notes/top-k-bridge.md (n >= 5) and notes/top-k-all.md (n = 3,4).
"""

from collections import Counter
from fractions import Fraction as Q
import json
import sys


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

    if n >= 5:
        L = Q(4, 3)
        if not all(covered(c, L) for c in names):
            L = max(L, max(min(Q(2 * size, 2 * size - t), Q(9 * size - 3 * t, 5 * size + t))
                           for t in hits))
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

    # Each ballot lists at least one member of this pool. The two copies
    # reverse the order of the omitted names. Only these ranks can tie.
    tokens = Counter()
    for vote in ballots:
        tokens[next(a for a in vote if a in pool)] += 2
    for row in ranks:
        for sign in (1, -1):
            label = max(tokens, key=lambda a: (row[a], sign * a))
            tokens[label] -= 1
            if not tokens[label]:
                del tokens[label]
    return label, bound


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
