"""Symbolic checks and analytical bounds for the fixed-area mass response."""
from mpmath import mp
import sympy as s


def check(label, expr):
    if s.cancel(expr) != 0:
        raise ArithmeticError(label)
    print(label, "OK")


def identities():
    r, P, k, a, y = s.symbols("r P k a y", positive=True)
    W, N, T = P**2 + a**2, k**2 + a**2, r**2 + a**2
    e = P*k - a**2
    f = (r-P)*(P*r-a**2)**2/((r-k)*T**2)
    check("radial norm", (P/W-r/T)**2/((r-P)*(r-k)) - f/W**2)
    A = (k-P)*e**2/N**2
    c = P**2*(k-P)-2*P*a**2
    g = a**4+(k-P)*(P**2*k-2*P*a**2)
    b0, b1, b2 = P**2-k*A, c-A*N, g-P**2*a**2-k*A*N
    check("partial fractions", f-A*(1/(r-k)-r/T)-b0/T-(b1*r+b2)/T**2)
    tail = (A*s.log(s.sqrt(T)/(r-k)) + b0*s.atan(a/r)/a
            + b1/(2*T) + b2*(s.atan(a/r)/a-r/T)/(2*a**2))
    check("primitive", s.diff(tail, r)+f)
    static = P**2*((k-P)/k**2*s.log(P/(P-k)) + 1/k)
    check("static", (A*s.log(P/(P-k))+b0/P+b1/(2*P**2)+b2/(3*P**3)).subs(a, 0)-static)
    check("angular integral", s.integrate(36*y**2*(1-y**2), (y, -1, 1))/7-s.Rational(48, 35))
    # Independent check from the static Gibbons-Maeda family at fixed area.
    z, p2, k2 = s.symbols("z p2 k2")
    rp, rm = P+z*p2, k+z*k2
    area = rp**2*(1-rm/rp)**(2*z/(1+z))
    charge = rp*rm/(1+z)
    mass = (rp+(1-z)/(1+z)*rm)/2
    def coeff(expr):
        return s.diff(expr, z).subs(z, 0)
    rules = s.solve([coeff(area), coeff(charge)], [p2, k2], dict=True)[0]
    diff = coeff(mass).subs(rules)+(P*k)**2*static/(2*P**4)
    check("fixed area static mass", diff.subs(k, P*(1-y)).expand(log=True))


def energy_bounds(M, a, e, digits=30):
    """Return bounds for E; e is the sum of squared charges. No parameter scan."""
    with mp.workdps(2*digits+30):
        M, a, e = mp.mpf(M), abs(mp.mpf(a)), mp.mpf(e)
        if not (M > 0 and e >= 0 and M*M > a*a + e):
            raise ValueError("需要非极端背景、非负电荷平方和和正质量")
        d = mp.sqrt(M*M-a*a-e)
        P = M+d
        k = (a*a+e)/P
        W, N = P*P+a*a, k*k+a*a
        if not N:
            E0 = 4/P**3
        else:
            A = (k-P)*e**2/N**2
            c = P**2*(k-P)-2*P*a**2
            g = a**4+(k-P)*(P**2*k-2*P*a**2)
            T = mp.atan(a/P)/a if a else 1/P
            U = (T-P/W)/(2*a**2) if a else 1/(3*P**3)
            E0 = 8/W**2 * (A*mp.log(mp.sqrt(W)/(2*d)) +
                (P**2-k*A)*T + (c-A*N)/(2*W) + (g-P**2*a**2-k*A*N)*U)
        E1 = E0 + 48*a**4/(35*P**7)
        with mp.workdps(digits):
            return +E0, +E1


if __name__ == "__main__":
    identities()
    with mp.workdps(30):
        lo, hi = energy_bounds(4, 3, 6)
        print("E", mp.nstr([lo, hi], 15))
        print("M2", mp.nstr([-26*hi/16, -26*lo/16], 15))
        print("Phi1/Q1 - Phi2/Q2 at order 2", mp.nstr([-2*hi, -2*lo], 15))
