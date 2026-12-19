"""Rigorous quadrature checks for the first mode and the quadratic response.
Run OPENBLAS_NUM_THREADS=1 python scripts/rotation_cubic.py
Requires python-flint 0.9.0, NumPy, SciPy and the two companion files.
See notes/rotation-cubic.md for conventions and polynomial degree bounds.
"""

from flint import arb, arb_mat, ctx
from pathlib import Path
from flint import fmpq as Q
from rotation_parity import build, lower, norm

ctx.prec = 256


class Jet:
    """First jet for divergence calculations."""

    def __init__(self, v, t=0, y=0):
        self.v, self.t, self.y = v, t, y

    def __add__(a, b):
        if isinstance(b, Jet):
            return Jet(a.v + b.v, a.t + b.t, a.y + b.y)
        return Jet(a.v + b, a.t, a.y)

    __radd__ = __add__

    def __neg__(a):
        return Jet(-a.v, -a.t, -a.y)

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return b + -a

    def __mul__(a, b):
        if isinstance(b, Jet):
            return Jet(a.v * b.v, a.v * b.t + a.t * b.v, a.v * b.y + a.y * b.v)
        return Jet(a.v * b, a.t * b, a.y * b)

    __rmul__ = __mul__

    def __pow__(a, b):
        z = b * a.v ** (b - 1)
        return Jet(a.v**b, z * a.t, z * a.y)

    def __truediv__(a, b):
        # A negative power of a Python int would silently return a float.
        if isinstance(b, int):
            b = arb(b)
        return a * (b ** (-1))


def grid(n, radial):
    out = []
    for i in range(n if radial else n // 2):
        x, w = arb.legendre_p_root(n, i, weight=True)
        out.append(((x + 1) / 2, w / 2) if radial else (x, 2 * w))
    return out


def jac(x, n, e, radial):
    se = abs(e)
    e = max(e, 0)

    def J(i, k):
        if i < k:
            return arb(0)
        if radial:
            return (2 * x - 1).jacobi_p(i - k, k, k + 1)
        return x.jacobi_p(i - k, e + k, e + k)

    for i in range(n):
        f = J(i, 0)
        if radial:
            d = (i + 2) * J(i, 1)
            dd = (i + 2) * (i + 3) * J(i, 2)
            yield x * f, f + x * d, 2 * d + x * dd
        else:
            d = (i + 2 * e + 1) * J(i, 1) / 2
            dd = (i + 2 * e + 1) * (i + 2 * e + 2) * J(i, 2) / 4
            S = 1 - x * x
            h = S**se
            dh = -2 * x * se * S ** (se - 1)
            ddh = -2 * se * S ** (se - 1) + 4 * x * x * se * (se - 1) * S ** (se - 2)
            yield h * f, h * d + dh * f, h * dd + 2 * dh * d + ddh * f


def field(coeff, n, m, e, odd, T, Y):
    X = [list(jac(t, n, 0, True)) for t, _ in T]
    Z = [list(jac(y, m, e, False))[odd::2] for y, _ in Y]
    A = [arb_mat([[p[k] for p in row] for row in X]) * coeff for k in range(3)]
    B = [arb_mat([[p[k] for p in row] for row in Z]).transpose() for k in range(3)]
    return [A[i] * B[j] for i, j in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]]


def readfield(F, i, j):
    v, a, b, c, d, e = [x[i, j] for x in F]
    return Jet(v, a, b), Jet(a, c, d), Jet(b, d, e)


def slope(t, y, s, u, ut, uy, f, ft, fy, g, gt, gy):
    """Derivative in the total charge at fixed h,J."""
    q = Jet(arb(1) / 2, 1)
    M = Jet(arb(1), arb(25) / 82)
    P = M + arb(11).sqrt() / 10
    j = (M * P) ** (-1) * 4 / 5
    C = M * 2 / P
    r = (q / P) ** 2
    d = (1 - (C - 1) * t) * (1 - t)
    S = 1 - y * y
    z = j * t * y
    V = 1 + z * z
    K = 1 + (j * t) ** 2
    D = K * K - (j * t) ** 2 * d * S
    W = j * t**3 * (C - r * t) / D
    Wy = -W * 2 * j * j * t * t * d * y / D
    Wt = (
        j
        * t
        * t
        * (
            3 * C
            - r * t * 4
            + (j * t) ** 2 * (1 + y * y) * (C - r * t * 2)
            - j**4 * y * y * t**4 * C
        )
        / D**2
    )
    den = V * D
    L = (
        K * ((1 - z * z) * fy + 2 * z * gy)
        + j * d * t * t * (2 * z * ft - (1 - z * z) * gt)
    ) / den
    Z = (K * K + (j * t) ** 2 * d * S) / den
    l = q * 2 / P * s * u
    return (
        d * ut**2
        + (V / D) * (d * t * t / S * (ft**2 + gt**2) + fy**2 + gy**2)
        - 2 * g * (Wt * fy - Wy * ft)
        + 2 * l * L
        + l * l * Z / 2
    ).t


def point(t0, y0, c, s, data):
    (
        (u, ut, uy),
        (f, ft, fy),
        (g, gt, gy),
        (x, xt, xy),
        (p, pt, py),
        (r, rt, ry),
        (w, wt, wy),
    ) = data
    t = Jet(t0, 1, 0)
    y = Jet(y0, 0, 1)
    j = c * 4 / 5
    d = (1 - t) * (1 - t * (2 * c - 1))
    S = 1 - y * y
    z = t * y * j
    V = 1 + z * z
    K = 1 + (t * j) ** 2
    D = K * K - (t * j) ** 2 * d * S
    W = t**3 * j * (2 * c - t * c * c / 4) / D
    Wy = -W * 2 * j * j * t * t * d * y / D
    Wt = (
        t
        * t
        * j
        * (
            6 * c
            - t * c * c
            + (t * j) ** 2 * (1 + y * y) * (2 * c - t * c * c / 2)
            - y * y * t**4 * j**4 * 2 * c
        )
        / D**2
    )
    At = z * 2 * c * j * S / V**2
    Ay = K * c * (1 - z * z) / V**2
    Bt = S * c * j * (1 - z * z) / V**2
    By = -z * 2 * c * K / V**2
    H = V / D
    Ht = H * d * t * t / S
    Hw = t * t * H * H / S
    Hwt = Hw * d * t * t / S
    l = u * s
    Ut = wt + p * Bt - r * At - g * ft
    Uy = wy + p * By - r * Ay - g * fy
    T = Hwt * Ut + 2 * x * Wy
    Y = Hw * Uy - 2 * x * Wt

    def div(a, b):
        return a.t + b.y

    def lap(a, b):
        return div(d * a, S * b / (t * t))

    def flux(a, b):
        return div(Ht * a, H * b)

    P = -flux(ft + l * At, fy + l * Ay)
    R = -flux(gt - l * Bt, gy - l * By)
    P2 = -flux(pt + l * ft + (l * l / 2 - x) * At, py + l * fy + (l * l / 2 - x) * Ay)
    R2 = -flux(rt - l * gt + (l * l / 2 - x) * Bt, ry - l * gy + (l * l / 2 - x) * By)
    W2 = -div(T, Y)
    F = -lap(ut, uy)
    X = -lap(xt, xy)
    (
        t,
        y,
        d,
        S,
        V,
        D,
        Wt,
        Wy,
        At,
        Ay,
        Bt,
        By,
        H,
        Ht,
        Hw,
        Hwt,
        l,
        Ut,
        Uy,
        T,
        Y,
        u,
        ut,
        uy,
        f,
        ft,
        fy,
        g,
        gt,
        gy,
        x,
        xt,
        xy,
        p,
        pt,
        py,
        r,
        rt,
        ry,
        wt,
        wy,
    ) = [
        a.v
        for a in (
            t,
            y,
            d,
            S,
            V,
            D,
            Wt,
            Wy,
            At,
            Ay,
            Bt,
            By,
            H,
            Ht,
            Hw,
            Hwt,
            l,
            Ut,
            Uy,
            T,
            Y,
            u,
            ut,
            uy,
            f,
            ft,
            fy,
            g,
            gt,
            gy,
            x,
            xt,
            xy,
            p,
            pt,
            py,
            r,
            rt,
            ry,
            wt,
            wy,
        )
    ]

    def J(a, b):
        return Wt * b - Wy * a

    def norm(a, b):
        return Ht * a * a + H * b * b

    def dot(a, b, c, d):
        return Ht * a * c + H * b * d

    def grad(a, b):
        return d * a * a + S * b * b / t**2

    def twist(a, b):
        return Hwt * a * a + Hw * b * b

    Z = Wt**2 / Hw + Wy**2 / Hwt
    vv = norm(At, Ay) + norm(Bt, By)
    A1 = dot(At, Ay, ft, fy) - dot(Bt, By, gt, gy)
    A2 = norm(ft, fy) + norm(gt, gy)
    C1 = dot(At, Ay, pt, py) + dot(Bt, By, rt, ry)
    F += s * (A1 + l * vv / 2)
    P += J(gt, gy)
    R -= J(ft, fy)
    X += (vv / 2 + 2 * Z) * x - C1 - 2 * J(Ut, Uy) - A2 / 2 - l * A1 - l * l * vv / 4
    P2 += J(rt, ry) + T * Bt + Y * By
    R2 -= J(pt, py) + T * At + Y * Ay
    L = D**3 * V**4

    def dual(a, b, c):
        return (t * a) ** 2 + S * D / V * (b * b + c * c)

    r1 = dual(F, P, R) * L**2
    r2 = (dual(X, P2, R2) + (S * D * W2 / (t * V)) ** 2) * L**2
    a = grad(ut, uy)
    h = (
        grad(xt, xy)
        + norm(pt, py)
        + norm(rt, ry)
        - 2 * x * C1
        + (vv / 2 + 2 * Z) * x * x
        - 2 * r * J(pt, py)
    )
    q = h + twist(Ut, Uy) - 4 * x * J(Ut, Uy)
    q += 2 * l * (dot(ft, fy, pt, py) - dot(gt, gy, rt, ry)) + l * l * C1
    q += (
        l * l * A2 / 2
        + l**3 * A1 / 3
        + l**4 * vv / 24
        - x * (A2 + 2 * l * A1 + l * l * vv / 2)
    )
    h += twist(Ut + g * ft, Uy + g * fy) - 4 * x * J(Ut + g * ft, Uy + g * fy)
    ds = slope(t, y, s, u, ut, uy, f, ft, fy, g, gt, gy)
    return r1, r2, a, A2 * D, q, (q * L) ** 2, h, (h * L) ** 2, ds, (ds * L) ** 2


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failure")


def gap(C):
    # The mass pairing uses exactly the even scalar coordinates with l < 32.
    data = build(0, 18, 22)
    force, mask = data[-2:]
    require(len(mask) == 32 * 16)
    for index, row in enumerate(mask):
        n, k = divmod(index, 16)
        force[row, 0] = C[n, k] * arb(norm(n, 2 * k, 0)).sqrt() if n < 30 else 0
    lower(data, Q(6265383, 10**6), True, mass_shift=Q(1, 4), check_negative=False)


def sup(C, i):
    # Jacobi endpoint and first derivative bounds with the exterior t and S.
    sums = [arb(0)] * 3
    for n in range(30):
        for k in range(23):
            l = 2 * k + int(i == 1)
            h = n + 1
            j = l + 1 if i == 1 else 1
            b = abs(C[n, k])
            sums[0] += b * h * j
            sums[1] += b * j * (h + Q((n + 2) * n * (n + 1), 2))
            sums[2] += (
                b
                * h
                * (
                    2 * j + Q((l + 3) * l * (l + 1), 4)
                    if i == 1
                    else 2 + Q(l * (l + 1), 2)
                )
            )
    for v, b in zip(sums, [(3, 6, 12), (5, 11, 22), (3, 8, 12)][i]):
        require(v < b)


def verify():
    n = 224
    T = grid(n, True)
    Y = grid(n, False)
    c = 1 / (1 + arb(11).sqrt() / 10)
    numbers = iter(
        map(int, Path(__file__).with_name("rotation_cubic.txt").read_text().split())
    )

    def coeff():
        return arb(next(numbers)) * arb(2) ** (-90)

    s = coeff()
    fields = []
    for i, (e, odd) in enumerate(
        [(0, 0), (1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (2, 1)]
    ):
        nr, m = (30, 46) if i < 3 else (16, 24)
        C = arb_mat([[coeff() for j in range(m // 2)] for k in range(nr)])
        if i == 0:
            gap(C)
        if i < 3:
            sup(C, i)
        if i in [2, 5]:
            # For g,r the basis is S times Legendre, not Jacobi(1,1).
            e = -1
        fields.append(field(C, nr, m, e, odd, T, Y))
    if next(numbers, None) is not None:
        raise ValueError
    totals = [arb(0)] * 10
    for i, (t, tw) in enumerate(T):
        for j, (y, yw) in enumerate(Y):
            val = point(t, y, c, s, [readfield(f, i, j) for f in fields])
            for k, z in enumerate(val):
                totals[k] += tw * yw * z
    require(abs(s - arb("6.26538086496284918")) < arb("1e-18"))
    r1, r2, E, A, q, q2, h, h2, ds, ds2 = totals
    require(r1 < arb("4e-17") ** 2 and r2 < arb("2e-7") ** 2)
    require(E > arb(".54") and E < arb(".55") and A < 3)
    require(q2 < 64 and h2 < 61**2 and ds2 < 46**2)
    # 1e-8 covers quadrature error for each of these rational functions.
    require(abs(q - arb("0.41872633")) < arb("1e-7"))
    require(abs(h - arb("1.68449")) < arb("1e-5"))
    require(abs(ds + arb("1.923626")) < arb("1e-5"))
    print("s", s)
    for i, v in enumerate(totals):
        print(
            [
                "residual",
                "response",
                "scalar energy",
                "EM bound",
                "quartic",
                "numerator norm",
                "parallel energy",
                "numerator norm",
                "charge slope",
                "numerator norm",
            ][i],
            (v.sqrt() if i in [0, 1, 5, 7, 9] else v).str(15),
        )
    print("Verified")


if __name__ == "__main__":
    verify()
