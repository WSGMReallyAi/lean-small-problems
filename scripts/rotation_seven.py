"""Exact seven-charge frames from the two examples in rotation-blowup.md.

Run with A or B. Each output row divided columnwise by the positive square
roots of norm_sq is a_i. Multiply by the exact first critical s for alpha_i.
Only rational arithmetic is needed to verify the frame.
"""

import argparse
import json
from fractions import Fraction as Q


def frame(case, delta, mix=None):
    if not 0 < delta <= Q(1, 2500):
        raise ValueError("delta must lie in (0, 1/2500]")
    if mix is None:
        mix = Q({"A": 0, "B": 1}[case])
    elif case is not None:
        raise ValueError("specify either the endpoint or --mix")
    if not 0 <= mix <= 1:
        raise ValueError("mix must lie in [0, 1]")
    w = [1, 1, 1, 4 + mix, 2, 2 - mix, 1]
    one = [1] * 7
    base = [0, 0, 0, 1, 1, 1, 1]
    g = [-1, 0, 1, -1, Q(-1, 3), Q(1, 3), 1]
    h = [b + delta * t for b, t in zip(base, g)]
    e = [-3, -3, -3, 1, 1, 1, 1]

    def inner(x, y):
        return sum(Q(m, 12) * a * b for m, a, b in zip(w, x, y))

    def subtract(x, y, c):
        return [a - c * b for a, b in zip(x, y)]

    assert len(set(h)) == 7 and inner(one, e) == 0
    assert inner(h, e) >= Q(9, 12) - delta * Q(18, 12)
    eta = 3 * delta / inner(h, e)
    assert eta <= Q(1, 500) and 12 * ((1 + eta)**3 - 1) < Q(1, 10)
    cols = []
    # A basis of the two weighted mean-zero blocks, followed by the graph map.
    for i, j in [(0, 2), (1, 2), (3, 6), (4, 6), (5, 6)]:
        v = [Q(0)] * 7
        v[i], v[j] = Q(1, w[i]), Q(-1, w[j])
        v = subtract(v, e, inner(h, v) / inner(h, e))
        for c in cols:
            v = subtract(v, c, inner(c, v) / inner(c, c))
        assert inner(one, v) == inner(h, v) == 0
        assert inner(v, v) > 0 and all(inner(v, c) == 0 for c in cols)
        cols.append(v)

    return dict(mix=str(mix), delta=str(delta), p=[str(Q(m, 12)) for m in w],
                h=list(map(str, h)), norm_sq=[str(inner(c, c)) for c in cols],
                rows=[list(map(str, row)) for row in zip(*cols)],
                operator_error_bound=str(eta))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="?", choices=["A", "B"])
    parser.add_argument("--mix", type=Q)
    parser.add_argument("--delta", type=Q, default=Q(1, 2500))
    args = parser.parse_args()
    if (args.mix is None) == (args.case is None):
        parser.error("specify either A, B or --mix with a rational number")
    print(json.dumps(frame(args.case, args.delta, args.mix), indent=2))
