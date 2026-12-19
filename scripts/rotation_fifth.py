"""Uniform trial-field certificate at the quartic cancellation.
Use python-flint 0.9.0, NumPy and SciPy. See notes/rotation-fifth.md.
The polynomial variable is (tau-6.1245)/0.0015.
"""
from flint import arb_poly as Poly
from flint import arb, arb_mat, ctx
from rotation_cubic import Jet, grid, field, readfield, require
from rotation_moments import coeffs

ctx.prec = 256


def densities(t0, y0, c, s, data):
    (u, _, _), (_, ft, fy), (_, gt, gy), (x, xt, xy), (_, pt, py), (r, rt, ry) = data
    tau = Poly([arb(61245)/10000, arb(15)/10000])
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

    k = x * tau
    P = -flux(pt + l * ft + (l*l/2+k)*At, py + l * fy + (l*l/2+k)*Ay) + J(rt, ry)
    R = -flux(rt - l * gt + (l*l/2-k)*Bt, ry - l * gy + (l*l/2-k)*By) - J(pt, py)
    aa, bb = dot(At, Ay, At, Ay), dot(Bt, By, Bt, By)
    ff, gg = dot(ft, fy, ft, fy), dot(gt, gy, gt, gy)
    af, bg = dot(At, Ay, ft, fy), dot(Bt, By, gt, gy)
    ap, br = dot(At, Ay, pt, py), dot(Bt, By, rt, ry)
    v = l.v
    src = (ff-gg)/2 + v*(af+bg) + v**2*(aa-bb)/4
    U = -(d*xt).t - (S*xy).y*(1/t0**2) + tau*(ap-br+k.v*((aa+bb)/2)+src)
    den = D.v**3 * V.v**4
    residual = (t0**2 * U**2 + S.v * D.v / V.v * (P**2+R**2)) * den**2
    raw = v**2*(ff+gg)/2 + v**3*(af-bg)/3 + v**4*(aa+bb)/24
    em = dot(pt, py, pt, py) + dot(rt, ry, rt, ry) - 2*r.v*J(pt, py)
    scalar = d.v*xt.v**2 + (S.v/t0**2)*xy.v**2
    mixed = 2*v*(dot(ft, fy, pt, py) - dot(gt, gy, rt, ry)) + v**2*(ap+br)
    val = raw + em + scalar + mixed + 2*k.v*(src+ap-br) + k.v**2*((aa+bb)/2)
    def fifth(sign, aa, af, ff, ap, fp, pp):
        z, b = sign * v, sign * k.v
        return (aa * (z**5/120 + z**3/6*b + z/2*b*b)
                + 2*af*(z**4/24 + z*z/2*b + b*b*arb("0.5"))
                + (ff + 2*ap)*(z**3/6 + z*b) + 2*fp*(z*z/2 + b) + pp*z)

    w = fifth(1, aa, af, ff, ap, dot(ft, fy, pt, py), dot(pt, py, pt, py))
    w += fifth(-1, bb, bg, gg, br, dot(gt, gy, rt, ry), dot(rt, ry, rt, ry))
    grad = dot(pt, py, pt, py) + dot(rt, ry, rt, ry)
    return residual, val, (den*val)**2, scalar, D.v*grad, w, (den*w)**2


def polyfield(F, i, j):
    v, a, b, c, d, e = [Poly([row[k][i,j] for row in F]) for k in range(6)]
    return Jet(v,a,b), Jet(a,c,d), Jet(b,d,e)


def verify():
    tgrid, ygrid = grid(288, True), grid(288, False)
    base = coeffs("rotation_cubic.txt")
    extra = coeffs("rotation_fifth.txt")
    require(len(base) == 2839 and len(extra) == 6 * 1296)
    values = iter(base[1:2071] + extra)
    def block(n, m, e, odd):
        a = arb_mat([[next(values) for _ in range(m//2)] for _ in range(n)])
        return field(a, n, m, e, odd, tgrid, ygrid)

    kinds = [(0,0),(1,1),(-1,0)]
    kernel = [block(30,46,*v) for v in kinds]
    response = [[block(24,36,*v) for v in kinds] for _ in range(6)]
    columns = list(zip(*response))
    require(next(values, None) is None)
    c = 1 / (1 + arb(11).sqrt() / 10)
    totals = [Poly([]) for _ in range(7)]
    for i, (t, wt) in enumerate(tgrid):
        for k, (y, wy) in enumerate(ygrid):
            fields = [readfield(a, i, k) for a in kernel]
            fields += [polyfield(a, i, k) for a in columns]
            row = densities(t, y, c, base[0], fields)
            for j, value in enumerate(row):
                totals[j] += wt * wy * value
    residual, val, norm, sc, grad, w, nw = totals
    box = arb(0, 1)
    for label, value in [("residual squared", residual(box)),
                         ("B(6.123)", val(-1)), ("B(6.126)", val(1)),
                         ("B numerator squared", norm(box)),
                         ("scalar energy", sc(box)), ("D times EM gradient", grad(box)),
                         ("fifth center", w[0]), ("fifth radius", (w-w[0])(box)),
                         ("fifth numerator squared", nw(box))]:
        print(label, value.str(16))
    require(residual(box) < arb("4e-20"))
    require(val(-1) > arb("-1.245") and val(1) < arb("-1.272"))
    require(norm(box) < 10**6 and nw(box) < 2000**2)
    require(sc(box) < 36 and grad(box) < 144)
    require(w(box) > arb("-17.5") and w(box) < arb("-16.3"))
    print("Verified")


if __name__ == "__main__":
    verify()
