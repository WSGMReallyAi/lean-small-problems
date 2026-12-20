"""Check two local obstructions using exact arithmetic, without an LP solver."""

from collections import Counter
from fractions import Fraction as Q

from flow import attack, require
from winner import _weighted, select


def expand(rows):
    return [list(row) for row, count in rows for _ in range(count)]


def path():
    a, b, c, d, e = range(5)
    votes = expand([((a, d, e), 2), ((b, a, d), 5), ((b, d, e), 1),
                    ((c, b, a), 2), ((c, b, d), 7)])
    require(attack(5, votes, a, [1, 0, 1, 1, 1]) == (15, 11), "a -> b")
    require(attack(5, votes, b, [1, 1, 0, 1, 1]) == (11, 8), "b -> c")

    def coverage(w):
        return Q(sum(w in row for row in votes), len(votes))

    def cmp(w, z):
        return Q(sum(w in row and (z not in row or row.index(w) < row.index(z))
                     for row in votes), len(votes))

    t, L = Q(9, 17), Q(4, 3)
    require(coverage(a) == coverage(c) == t <= coverage(b), "coverage")
    f = 1 - L + L * t
    require(cmp(b, c) == Q(6, 17) < f <= Q(7, 17) == cmp(a, c), "no propagation")
    require(Q(15, 11) > L and Q(11, 8) > L, "strict failures")
    # All three coverages exceed 0.5236. Only a -> b has share <= 0.142.
    ranks = [[row.index(i) if i in row else 3 for i in range(5)] for row in votes]
    def counts(x, y):
        return sum(row[x] < row[y] for row in ranks), sum(row[x] == row[y] == 3 for row in ranks)
    require((counts(a, b)[0], counts(b, c)[0], counts(c, a)[0]) == (2, 6, 9), "levels")
    require(_weighted(votes, ranks, {a: b, b: c, c: a}, counts) == c, "weighted ticket")
    require(select(votes) == (c, "11/3"), "cycle bound")
    require(sum(row[0] == c for row in votes) == 9, "top share")
    require(attack(5, votes, c, [0, 0, 1, 0, 0]) == (8, 9), "exact cost 25/9")
    print("17 ballots: a -> b -> c, backward comparison fails. Rule:", select(votes))


def ticket():
    w, c, u, v, z = range(5)
    rows = [((w, c, u), 24), ((v, c, w), 15), ((u, c, w), 15),
            ((c, v, z), 32), ((u, v, z), 16)]
    votes = expand(rows)
    # One assigned ticket per copy. For a missed winner, the first copy
    # puts w last, the second puts the other missed candidate last.
    assigned = [(c, c), (u, u), (v, v), (w, u), (w, c)]
    demand, supply = Counter(), Counter()
    for (row, count), pair in zip(rows, assigned, strict=True):
        supply[row[0]] += 2 * count
        for j, tag in enumerate(pair):
            demand[tag] += count
            if w in row:
                require(tag not in row or row.index(tag) >= row.index(w), "listed comparison")
            else:
                require(tag not in row and (j == 1 or tag == w), "omitted comparison")
    require(demand == supply, "top tickets must balance")
    require(min(sum(a in row for row in votes) for a in (w, c, u, v)) == 54, "minimum")
    require(attack(5, votes, w, [2, 0, 1, 1, 1]) == (126, 94), "ticket attack")
    require(Q(126, 94) == Q(63, 47) > Q(4, 3), "boundary")
    require(select(votes) == (c, "11/3"), "ticket example winner")
    def ahead(b):
        return sum(c in row and (b not in row or row.index(c) < row.index(b))
                   for row in votes)
    require((ahead(w), ahead(u), ahead(v), ahead(z)) == (62, 71, 71, 86), "comparisons")
    require(sum(c not in row and w not in row for row in votes) == 16, "joint omissions")
    require(attack(5, votes, c, [0, 1, 1, 1, 1]) == (40, 78), "exact cost 79/39")
    print("102 ballots: matched w fails at 4/3. Rule:", select(votes))


if __name__ == "__main__":
    path()
    ticket()
