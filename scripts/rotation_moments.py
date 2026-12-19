"""Two geometry coefficients for an isotropic family of Maxwell couplings.

Run OPENBLAS_NUM_THREADS=1 python scripts/rotation_moments.py
after rotation_parity.py and rotation_cubic.py. All three scripts must
be next to their data files. The degree and tail proofs are in
notes/rotation-moments.md. No search for parameters is involved.
"""

from pathlib import Path
from flint import arb, arb_mat, ctx
from rotation_cubic import Jet, grid, field, readfield, require

ctx.prec = 256


def densities(t0, y0, c, s, data):
    (u, _, _), (_, ft, fy), (_, gt, gy), (_, pt, py), (r, rt, ry) = data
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

    # The extra pair is orthogonal to the background and all critical pairs.
    P = -flux(pt + l * ft + l * l * At / 2, py + l * fy + l * l * Ay / 2) + J(rt, ry)
    R = -flux(rt - l * gt + l * l * Bt / 2, ry - l * gy + l * l * By / 2) - J(pt, py)
    L = D.v**3 * V.v**4
    residual = S.v * D.v / V.v * (P**2 + R**2) * L**2
    aa = dot(At, Ay, At, Ay)
    bb = dot(Bt, By, Bt, By)
    ff = dot(ft, fy, ft, fy)
    gg = dot(gt, gy, gt, gy)
    af = dot(At, Ay, ft, fy)
    bg = dot(Bt, By, gt, gy)
    v = l.v
    cubic = v * (ff - gg) + v * v * (af + bg) + v**3 * (aa - bb) / 6
    raw = v * v * (ff + gg) / 2 + v**3 * (af - bg) / 3 + v**4 * (aa + bb) / 24
    energy = dot(pt, py, pt, py) + dot(rt, ry, rt, ry) - 2 * r.v * J(pt, py)
    mixed = 2 * v * (dot(ft, fy, pt, py) - dot(gt, gy, rt, ry)) + v * v * (
        dot(At, Ay, pt, py) + dot(Bt, By, rt, ry)
    )
    eta = raw + energy + mixed
    source = u.v * (1 - 6 * z.v**2 + z.v**4) / V.v**3
    return (
        residual,
        cubic,
        eta,
        energy,
        (cubic * L) ** 2,
        (eta * L) ** 2,
        (energy * L) ** 2,
        source,
        (source * L) ** 2,
    )


def coeffs(filename):
    return [
        arb(int(x)) * arb(2) ** (-90)
        for x in Path(__file__).with_name(filename).read_text().split()
    ]


def verify():
    tgrid, ygrid = grid(224, True), grid(224, False)
    base = coeffs("rotation_cubic.txt")
    extra = coeffs("rotation_moments.txt")
    require(len(base) == 2839 and len(extra) == 384)
    s = base[0]
    values = iter(base[1:2071] + extra)
    cols = []
    for i, (e, odd) in enumerate([(0, 0), (1, 1), (-1, 0), (1, 1), (-1, 0)]):
        n, m = (30, 46) if i < 3 else (16, 24)
        a = arb_mat([[next(values) for _ in range(m // 2)] for _ in range(n)])
        cols.append(field(a, n, m, e, odd, tgrid, ygrid))
    require(next(values, None) is None)
    c = 1 / (1 + arb(11).sqrt() / 10)
    totals = [arb(0)] * 9
    for i, (t, wt) in enumerate(tgrid):
        for k, (y, wy) in enumerate(ygrid):
            row = densities(t, y, c, s, [readfield(a, i, k) for a in cols])
            for j, value in enumerate(row):
                totals[j] += wt * wy * value
    for label, value in zip(
        (
            "residual squared bound",
            "cubic",
            "extra quartic",
            "energy",
            "cubic numerator squared",
            "quartic numerator squared",
            "energy numerator squared",
            "signed charge pairing",
            "pairing numerator squared",
        ),
        totals,
    ):
        print(label, value.str(15))
    r, c3, eta, h, n1, n2, n3, ell, n4 = totals
    require(r < arb("2e-7") ** 2)
    require(abs(c3 + arb(".12425738")) < arb("1e-7"))
    require(abs(eta - arb(".48003927")) < arb("1e-7"))
    require(h > 0 and h < arb("1.5"))
    require(all(v < 100**2 for v in (n1, n2, n3, n4)))
    require(abs(ell + arb(".00899013")) < arb("1e-7"))
    print("Verified")


if __name__ == "__main__":
    verify()
