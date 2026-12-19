"""Direct symbolic identities. No parameter scan or floating point tests."""
import sympy as sp
from rotation_ternary import det10, h, X


def check(expr, expected):
    if sp.cancel(expr - expected) != 0:
        raise ArithmeticError("symbolic identity failed")


def verify():
    x, y, z = X
    a, b, c, d = sp.symbols("a b c d")
    check(det10(x**3 + a*x*z**2 + b*z**3 - y**2*z), -3456*(4*a**3 + 27*b**2))
    check(h(h(x**3 - y**2*z)), 0)
    check(h(h(x*y*z + a*x**3 + b*y**3)), 16*(x*y*z + 9*a*x**3 + 9*b*y**3))
    check(h(z*(x*y + z**2)), 2*z*(x*y - 3*z**2))
    check(h(z*(x**2 + y*z)), -8*z**3)
    # Four Maxwell fields in centered coordinates. Group opposite signs in pairs.
    w, u, v, t = sp.symbols("w u v t", positive=True)
    det = det10(a*x**3 + b*y**3 + c*z**3 - d*(x+y+z)**3)
    scaled = det.subs({a: w**-2, b: u**-2, c: v**-2, d: t**-2})*(w*u*v*t)**8
    rhs = -4251528*((t+w)**2-(u+v)**2)*((t-w)**2-(u+v)**2)
    rhs *= ((t+w)**2-(u-v)**2)*((t-w)**2-(u-v)**2)
    check(scaled, rhs)
    print("Verified ternary normal forms and the weighted four-field identity")


if __name__ == "__main__":
    verify()
