"""Certified three boundaries for one fixed seven-charge example.

Run with python-flint. The monotonicity and initial brackets are proved
in notes/rotation-windows.md. No parameter grid or estimated roots.
"""
from fractions import Fraction as Q
from flint import arb, ctx


def ball(x):
    x = Q(x)
    return arb(x.numerator) / x.denominator


def evaluate(u, branch):
    w, m = ball('4.5') + u, ball('4.5') - u
    b = ball(Q(1, 2500))
    j = b*b
    A, D = w*b/(1+b), w/(1+b)
    B, k = 1-j, 2*j/w
    p = 2*j + 2*B*A*A
    q = 4*B*B*A - w*k*k
    r = 8*B**3 - 2 + w*k**3
    v = w - A**3 - D**3/m**2
    disc = q*q - r*p
    if not disc > 0:
        raise ArithmeticError("stationary points not separated")
    if branch == 'pair':
        t, d = arb(0), (p/2).sqrt()
    elif branch in ('minimum', 'maximum'):
        t = (-q + (1 if branch == 'maximum' else -1)*disc.sqrt())/r
        d = arb(0)
    else:
        raise ValueError(branch)
    if not (0 in (-p - 2*q*t - r*t**2 + 2*d*d) and 0 in (4*t*d)):
        raise ArithmeticError("transverse gradient")
    value = v - 3*p*t - 3*q*t*t - r*t**3
    x = [-A-2*B*t, t+d, t-d, 1-k*t, -D/m]
    return value, x, w, m, t


def boundary(branch):
    lo, hi = Q(-1, 2), Q(1, 2)
    if not evaluate(ball(lo), branch)[0] > 0 > evaluate(ball(hi), branch)[0]:
        raise ArithmeticError("initial interval")
    while hi - lo > Q(1, 2**125):
        mid = (lo + hi)/2
        value = evaluate(ball(mid), branch)[0]
        if value > 0:
            lo = mid
        elif value < 0:
            hi = mid
        else:
            raise ArithmeticError("inconclusive sign")
    u = ball(lo).union(ball(hi))
    value, x, w, m, t = evaluate(u, branch)

    def moment(n):
        return (x[0]**n + x[1]**n + x[2]**n + w*x[3]**n + m*x[4]**n)/12

    z = moment(2)
    D = z.sqrt()*moment(-1)
    product = moment(-1)*moment(5)/(z*z)
    variance = moment(4)/(z*z)-1
    if not (0 in value and 0 in (w*x[3] + 2*ball(Q(1, 2500**2))*t
            + m*(1+ball(Q(1, 2500)))*x[4]) and 0 in moment(1) and 0 in moment(3)
            and D < 0 and abs(product) < ball('.25')
            and ball('.330') < variance < ball('.334')):
        raise ArithmeticError("node or fifth-order sign")
    print(branch)
    print("u", u.str(26), "t", t.str(15))
    print("D", D.str(15), "DM5", product.str(15), "variance", variance.str(15))
    return u


if __name__ == "__main__":
    with ctx.workprec(320):
        left = boundary('pair')
        middle = boundary('minimum')
        right = boundary('maximum')
        if not left < middle < right:
            raise ArithmeticError("ordering")
        print("gap", (middle-left).str(20))
        print("second window", (right-middle).str(20))
