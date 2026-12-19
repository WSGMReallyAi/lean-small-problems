"""Fixed regression examples from notes/rotation-circuit.md and its chart cases."""
import sympy as sp
from rotation_penta import X, MON, Unsupported, classify, parse


def check(f, expected):
    g = sp.Poly(f, *X)
    h = parse({"cubic": [str(g.coeff_monomial(m)) for m in MON]})
    outcome = classify(h)
    print(outcome)
    if h != g.as_expr() or outcome[:2] != expected:
        raise ArithmeticError("unexpected classification")
    return outcome[2]


def verify():
    x, y, z, w = X
    f, g = sum(v**3 for v in X), sum(X)**3
    check(f - g, (True, 5))
    if "平分" not in check(f - g/16, (True, 5)):
        raise ArithmeticError("missing exact tie")
    check(f - g/25, (False, 5))
    check(f + g, (False, 5))
    check(x**3 + y**3 + 2*z**3 - 6*z*w**2 - (x+y+2*z)**3, (True, 3))
    check(2*(x**3 + z**3 - 3*x*y**2 - 3*z*w**2) - 8*(x+z)**3, (True, 1))
    # The fixed first chart vanishes on the transformed x coordinate.
    check((f - g/16).subs(x, x-y/2), (True, 5))
    try:
        classify(f)
    except Unsupported:
        print("Verified, including the unsupported branch")
        return
    raise ArithmeticError("an independent four-cube sum is outside the chart")


if __name__ == "__main__":
    verify()
