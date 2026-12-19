"""Independent symbolic PDE check for the logarithmic kernel, b = i*a.

Only rational identities are tested. Branch choices and removable values
are discussed in notes/rotation-pole.md. No point sampling is involved.
"""

import sympy as sp

x, y, M, d, b, F = sp.symbols("x y M d b F")
P = M + d
K = M**2 - d**2 - b**2
q2 = M**2 - d**2 + b**2
z = x + M + b*y
H = 2*(x + d)*P + K + 2*b*d*y
D = (K - 2*b*x*y)**2 + 4*b**2*(1-y**2)*(x**2-d**2)
G = 4*(x+d)*(P**2-b**2)*z


def check(label, expr):
    if sp.expand(sp.together(expr).as_numer_denom()[0]) != 0:
        raise ArithmeticError(label)
    print(label, "OK")


# F = (2/w) log((H+w)/(H-w)), w^2 = D.
# Its two first derivatives determine every subsequent derivative.
def partial(expr, v):
    hv, dv = sp.diff(H, v), sp.diff(D, v)
    fv = -4*hv/G + (4*H/G-F)*dv/(2*D)
    return sp.diff(expr, v) + sp.diff(expr, F)*fv


def operator(expr):
    return (partial((x**2-d**2)*partial(expr, x), x)
            + partial((1-y**2)*partial(expr, y), y))


check("factorization", H**2-D-G)
check("closed kernel", operator(F) + 2/z**2)
check("commuting derivatives", partial(partial(F, x), M)-partial(partial(F, M), x))
# At fixed x,d,b the operator commutes with d/dM.
check("full charge source", -operator(1/z)/M + q2/(2*M)*sp.diff(-2/z**2, M)
      - 2*(x+M-b*y)/z**3)
check("horizon", D.subs(x, d)-(K-2*b*d*y)**2)
check("asymptotic charge", -1/M - q2*((K+2*d**2)/M-2*d)/(K**2-4*b**2*d**2)
      + 2*P/(P**2-b**2))
