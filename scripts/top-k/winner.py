"""Choose a winner for ordered top-(n-2) reports using integer comparisons.

Run with a JSON array of ballots on standard input. Candidate labels are
0,...,n-1. See notes/top-k-all.md for the proof and the formalization scope.
"""

from collections import Counter
import json
import sys


def winner(ballots: list[list[int]]) -> int:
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

    def passes(x: int, y: int) -> bool:
        # x + L*y >= size, with x <= size and y >= 0.
        if n == 3:
            return x + 2 * y >= size
        if n == 4:
            return 2 * y * y >= (size - x) ** 2
        return 500 * x + 703 * y >= 500 * size

    def safe_score(a: int, b: int) -> bool:
        ahead = sum(row[a] < row[b] for row in ranks)
        omitted = sum(row[a] == row[b] == k for row in ranks)
        return passes(ahead, ahead + omitted)

    low = {a for a in names if not passes(hits[a], hits[a])}
    pool = {a for a in names if a not in low and all(safe_score(a, b) for b in low)}
    if not pool:
        raise AssertionError("The matching bound rules out an empty initial pool.")
    while True:
        c = min(pool, key=lambda a: (hits[a], a))
        if 2000 * hits[c] > 993 * size:
            break
        keep = {a for a in pool if a != c and safe_score(a, c)}
        if not keep:
            return c
        pool = keep

    if len(pool) == 1:
        return next(iter(pool))
    if len(pool) == 2:
        a, b = sorted(pool)
        return a if safe_score(a, b) else b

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
    return label


if __name__ == "__main__":
    print(winner(json.load(sys.stdin)))
