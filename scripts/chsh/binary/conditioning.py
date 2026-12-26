"""Exact sensitivity bounds for the two existing finite witnesses.

Only the standard library is needed. Each pivot is rational. No search
over templates is performed. Output is one summary per witness.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path

from tables import signed_step
from verify import check, pattern


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def independent(rows, width):
    """First independent rows, in the given order, for a matrix of full rank."""
    echelon = []
    basis = []
    for row in rows:
        v = list(map(F, row))
        for k, w in echelon:
            v = [a - v[k] * b for a, b in zip(v, w)]
        j = next((k for k, x in enumerate(v) if x), None)
        if j is not None:
            echelon.append((j, [x / v[j] for x in v]))
            basis.append(row)
        if len(basis) == width:
            return basis
    raise ValueError("missing pivot in tie matrix")


def inverse_norm(matrix):
    """Verify a square inverse and return its maximum absolute row sum."""
    n = len(matrix)
    unit = [[int(i == j) for j in range(n)] for i in range(n)]
    a = [list(map(F, row)) + u for row, u in zip(matrix, unit)]
    assert all(len(row) == 2 * n for row in a)
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        a[i], a[j] = a[j], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for j, row in enumerate(a):
            if j != i and row[i]:
                a[j] = [x - row[i] * y for x, y in zip(row, a[i])]
    inv = [row[n:] for row in a]
    assert [[dot(row, col) for col in zip(*matrix)] for row in inv] == unit
    return max(sum(map(abs, row)) for row in inv)


def row_data(n, seq):
    r, base, events, factor = pattern(seq)
    w = [x * factor for x in base]
    # This uses the same signed perturbation as tables.py, in local order.
    for j in range(len(r)):
        entries = sum(signed_step(events, j), [])
        assert min(map(abs, entries)) >= F(1, 16)
        assert sum(map(abs, entries)) == 2
    if len(r) < n:
        assert sum(map(abs, sum(signed_step(events, None), []))) / 2 <= F(15, 16)

    column = []
    ties = set()
    for point in product((1, -1), repeat=n):
        word = [point[abs(i) - 1] * (1 if i > 0 else -1) for i in r]
        scores = [[int(x == b or x == 0) for x, b in zip(e, word)] for e in events]
        values = [dot(w, row) for row in scores]
        top = max(values)
        column.append(top)
        for a, b in combinations([i for i, value in enumerate(values) if value == top], 2):
            ties.add(tuple(x - y for x, y in zip(scores[a], scores[b])))
    assert w[-1] > 0 and all(dot(v, w) == 0 for v in ties)
    basis = independent([v[:-1] for v in sorted(ties)], len(w) - 1)
    return sum(w), column, inverse_norm(basis)


def inspect(n):
    check(n)
    data = json.loads(Path(__file__).with_name(f"final{n}.json").read_text())
    scale = [lam for _, lam in data]
    totals, columns, tie_norms = zip(*(row_data(n, seq) for seq, _ in data))
    matrix = list(zip(*columns))
    assert len({dot(row, scale) for row in matrix}) == 1
    norm = inverse_norm(matrix)
    v, s, m = sum(totals), dot(totals, scale), min(scale)
    assert max(tie_norms) <= 2
    assert norm <= 8
    assert v + F(s, m) <= 32 * n * 2**n
    print(f"n={n} max_tie_inverse={max(tie_norms)} H_inverse={norm} V={v} S={s} min={m}")


if __name__ == "__main__":
    inspect(4)
    inspect(5)
