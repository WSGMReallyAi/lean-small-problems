"""Deterministic ordered top-k voting. Input {"n": ..., "ballots": [[...], ...]}.

Labels are 0,...,n-1. Only integer comparisons, including at the cubic root.
See notes/top-k-arbitrary.md for the bound and the noncomputable Lean rule.
"""
from collections import Counter
import json
import sys


def choose(n, ballots):
    if type(n) is not int or n < 1 or not ballots:
        raise ValueError("Need candidates and at least one voter")
    k, voters = len(ballots[0]), len(ballots)
    m = n - k
    for vote in ballots:
        if (len(vote) != k or any(type(a) is not int or not 0 <= a < n for a in vote)
                or len(set(vote)) != k):
            raise ValueError("Expected equal-length lists of distinct candidate labels")
    if n == 1:
        return 0
    if not k:
        return 0  # Arbitrary tie break. No finite distortion guarantee.
    if m <= 1:
        tickets = Counter(vote[0] for vote in ballots)
        for vote in ballots:
            order = {a: i for i, a in enumerate(vote)}
            last = max(tickets, key=lambda a: order.get(a, k))
            tickets[last] -= 1
            if not tickets[last]:
                del tickets[last]
        return last
    if m*m >= m*k + k*k:
        counts = Counter()
        for names in zip(*ballots):
            counts.update(names)
            ready = [a for a in counts if counts[a]*n >= voters*k]
            if ready:
                return min(ready)
        raise AssertionError("Insufficient coverage")

    def below(x, y):
        # Is the smallest admissible L strictly less than x/y?
        # x/y must exceed rho, and the slot inequality must be strict.
        if x <= y or x*x*(x-y) <= y**3:
            return False
        d = x*x - 2*y*y
        return y*d + (m-1)*y*y*(x-y) < n*(x-y)*d

    def low(t):
        return below(2*voters-t, voters)

    names = range(n)
    key = [0]*n
    counts = [0]*n
    ahead = [[0]*n for _ in names]
    seen = [set() for _ in ballots]

    def passes(a, c):
        # h_ac >= 1 - L*(1-t_c) on a low target.
        return not below(voters-ahead[a][c], voters-counts[c])

    for layer in zip(*ballots):
        for row, a in zip(seen, layer):
            row.add(a)
            for c in names:
                if c not in row:
                    ahead[a][c] += 1
        refs = {c for c in names if low(counts[c])}
        base = max(key) + 1
        key = [sum(passes(a, c) for c in refs if c != a)*(base+1)
               + (base if a in refs else key[a]) for a in names]
        for a in layer:
            counts[a] += 1
    refs = {c for c in names if low(counts[c])}
    pool = [a for a in names if a not in refs and all(passes(a, c) for c in refs)]
    return max(pool, key=key.__getitem__)


if __name__ == "__main__":
    print(json.dumps({"winner": choose(**json.load(sys.stdin))}))
