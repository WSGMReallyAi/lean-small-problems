"""Certified roots of the two scalar equations in notes/rotation-wall.md.

Requires python-flint. All input parameters are rational. No parameter grid.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from flint import arb, ctx


def ball(z):
    z = Q(z)
    return arb(z.numerator) / z.denominator


def threshold(delta, sign, g, intercept, slope, halfwidth, bits=90):
    """Enclose one wall by eliminating u and bisecting the increasing equation."""
    if not (0 < halfwidth <= Q(1, 2) and 0 < delta <= min(Q(1, 2500), halfwidth / 1000)):
        raise ValueError("invalid width or mixing strength")
    if sign not in (-1, 1) or bits < 1:
        raise ValueError("sign or precision")
    if len(intercept) != len(slope) or len(g) != len(slope) + 4 or len(g) < 6:
        raise ValueError("inconsistent dimensions")
    if max(map(abs, g)) > 1 or min(g[1]-g[0], g[2]-g[1]) < Q(4, 5):
        raise ValueError("check the first three offsets or their ordering")
    if sum(intercept) != Q(9, 2) or sum(slope) != 1 or min(slope) < 0:
        raise ValueError("invalid tail totals")
    if any(c - halfwidth * d < 2 * halfwidth for c, d in zip(intercept, slope)):
        raise ValueError("tail weight below the theorem's bound")
    with ctx.workprec(3 * bits + 128):
        t = ball(delta)
        z = list(map(ball, g))
        h = [t * v for v in z[:3]] + [1 + t * v for v in z[3:]]
        c, d = list(map(ball, intercept)), list(map(ball, slope))

        def evaluate(x):
            q = (x*x + z[1]-z[0]).sqrt()
            r = (x*x + z[2]-z[0]).sqrt()
            s = [(v + t * (x*x-z[0])).sqrt() for v in h[3:]]
            b = [(v-h[1])*w/s[0] for v, w in zip(h[4:], s[1:])]
            odd = sign*t*t.sqrt()*((z[1]-z[0])*x + (z[2]-z[1])*r)/s[0]
            u = (sum(ci*bi for ci, bi in zip(c, b)) - ball(Q(9, 2))*(h[3]-h[1]) + odd) / (
                sum(di*bi for di, bi in zip(d, b)) + h[3]-h[1])
            f = (h[3]-h[0])*x + (h[3]-h[1])*q - (h[3]-h[2])*r
            f += sign*t.sqrt()*sum((ci-di*u)*(zi-z[3])*si
                                  for ci, di, zi, si in zip(c, d, z[4:], s[1:]))
            return f, u

        left, right = Q(0), Q(1)
        if not (evaluate(ball(left))[0] < 0 < evaluate(ball(right))[0]):
            raise ArithmeticError("endpoint signs unresolved")
        for _ in range(bits):
            mid = (left + right) / 2
            value = evaluate(ball(mid))[0]
            if value > 0:
                right = mid
            elif value < 0:
                left = mid
            else:
                # A zero at a dyadic midpoint is possible.
                l, r = (left + mid) / 2, (mid + right) / 2
                if not (evaluate(ball(l))[0] < 0 < evaluate(ball(r))[0]):
                    raise ArithmeticError("increase precision")
                left, right = l, r
        x = arb(ball((left+right)/2), ball((right-left)/2))
        return x, evaluate(x)[1]


def seven(delta):
    data = (list(map(Q, [-1, 0, 1, -1, '-1/3', '1/3', 1])),
            [Q(2), Q(3, 2), Q(1)], [Q(0), Q(1), Q(0)], Q(1, 2))
    with ctx.workprec(320):
        xl, low = threshold(delta, -1, *data)
        xh, high = threshold(delta, 1, *data)
        if not low < high:
            raise ArithmeticError("wall separation unresolved")
        print("delta =", delta)
        print("x_minus =", xl.str(23), "lambda_minus =", (low + ball('1/2')).str(23))
        print("x_plus  =", xh.str(23), "lambda_plus  =", (high + ball('1/2')).str(23))
        print("gap =", (high-low).str(21))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--delta", type=Q, default=Q(1, 2500))
    seven(ap.parse_args().delta)
