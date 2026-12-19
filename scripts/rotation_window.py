"""Interval certificate at one fixed subcritical block strength.
Requires the three earlier rotation certificates. See notes/rotation-window.md.
Run OPENBLAS_NUM_THREADS=1 python scripts/rotation_window.py.
"""
from flint import arb, arb_mat, ctx
from rotation_cubic import Jet, grid, field, readfield, require
from rotation_moments import coeffs

ctx.prec = 256


def densities(t0, y0, c, s, data):
    (u, _, _), (_, ft, fy), (_, gt, gy), (x, xt, xy), (_, pt, py), (r, rt, ry) = data
    tau = arb(518381) / 100000
    t = Jet(t0, 1, 0)
    y = Jet(y0, 0, 1)
    j = c * 4 / 5
    d = (1 - t) * (1 - (2 * c - 1) * t)
    S = 1 - y * y
    z = t * y * j
    V = 1 + z * z
    K = 1 + (t * j) ** 2
    D = K * K - (t * j) ** 2 * d * S
    W = (K - d) * t * t * j / D
    At = z * 2 * c * j * S / V**2
    Ay = K * c * (1 - z * z) / V**2
    Bt = S * c * j * (1 - z * z) / V**2
    By = -z * 2 * c * K / V**2
    Hy = V / D
    Ht = Hy * d * t * t / S
    l = u * s

    def flux(a, b):
        return (Ht * a).t + (Hy * b).y

    def J(a, b):
        return W.t * b.v - W.y * a.v

    def dot(a, b, g, h):
        return Ht.v * a.v * g.v + Hy.v * b.v * h.v

    k = tau * x
    P = -flux(pt + l * ft + (l*l/2+k)*At, py + l * fy + (l*l/2+k)*Ay) + J(rt, ry)
    R = -flux(rt - l * gt + (l*l/2-k)*Bt, ry - l * gy + (l*l/2-k)*By) - J(pt, py)
    aa, bb = dot(At, Ay, At, Ay), dot(Bt, By, Bt, By)
    ff, gg = dot(ft, fy, ft, fy), dot(gt, gy, gt, gy)
    af, bg = dot(At, Ay, ft, fy), dot(Bt, By, gt, gy)
    ap, br = dot(At, Ay, pt, py), dot(Bt, By, rt, ry)
    v = l.v
    src = (ff-gg)/2 + v*(af+bg) + v**2*(aa-bb)/4
    U = -(d*xt).t - (S*xy).y/t0**2 + tau*(ap-br+k.v*(aa+bb)/2+src)
    den = D.v**3 * V.v**4
    residual = (t0**2 * U**2 + S.v * D.v / V.v * (P**2+R**2)) * den**2
    raw = v**2*(ff+gg)/2 + v**3*(af-bg)/3 + v**4*(aa+bb)/24
    em = dot(pt, py, pt, py) + dot(rt, ry, rt, ry) - 2*r.v*J(pt, py)
    scalar = d.v*xt.v**2 + S.v*xy.v**2/t0**2
    mixed = 2*v*(dot(ft, fy, pt, py) - dot(gt, gy, rt, ry)) + v**2*(ap+br)
    val = raw + em + scalar + mixed + 2*k.v*(src+ap-br) + k.v**2*(aa+bb)/2
    return residual, val, (den*val)**2, scalar, em, (den*em)**2


def verify():
    tgrid, ygrid = grid(224, True), grid(224, False)
    base = coeffs("rotation_cubic.txt")
    extra = coeffs("rotation_window.txt")
    require(len(base) == 2839 and len(extra) == 1296)
    s = base[0]
    values = iter(base[1:2071] + extra)
    cols = []
    for i, (e, odd) in enumerate([(0, 0), (1, 1), (-1, 0), (0, 0), (1, 1), (-1, 0)]):
        n, m = (30, 46) if i < 3 else (24, 36)
        a = arb_mat([[next(values) for _ in range(m // 2)] for _ in range(n)])
        cols.append(field(a, n, m, e, odd, tgrid, ygrid))
    require(next(values, None) is None)
    c = 1 / (1 + arb(11).sqrt() / 10)
    totals = [arb(0)] * 6
    for i, (t, wt) in enumerate(tgrid):
        for k, (y, wy) in enumerate(ygrid):
            row = densities(t, y, c, s, [readfield(a, i, k) for a in cols])
            for j, value in enumerate(row):
                totals[j] += wt * wy * value
    for label, value in zip(("residual squared", "trial value", "numerator squared",
                             "scalar energy", "EM energy", "EM numerator squared"), totals):
        print(label, value.str(18))
    residual, val, norm, sc, em, en = totals
    require(residual < arb("1e-14"))
    require(abs(val) < arb("2e-7"))
    require(norm < 100**2 and en < 100**2)
    require(sc < arb(".55") and em < arb("3.9"))
    print("Verified")


if __name__ == "__main__":
    verify()
