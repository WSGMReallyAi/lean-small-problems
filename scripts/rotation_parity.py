"""Interval certificates for the two reflection sectors and the charge functional.

Run OPENBLAS_NUM_THREADS=1 python scripts/rotation_parity.py
Requires python-flint 0.9.0, NumPy and SciPy. See notes/rotation-parity.md.
All polynomial and Jacobi arithmetic is over QQ or Arb balls. Floating
point linear algebra only proposes compression columns. The proof checks
the columns as supplied, without trusting any approximate eigenvalue.
"""

from flint import fmpq as Q, fmpq_mpoly_ctx as MC, arb, arb_mat, ctx
import numpy as np
from math import comb, factorial
import time

start = time.time()
ctx.prec = 288
C = MC.get(["t", "y", "c"])
t, y, c = C.gens()
a = Q(4, 5)
j = a * c
z = j * t * y
S = 1 - y**2
K = 1 + (j * t) ** 2
d = (1 - t) * (1 - (2 * c - 1) * t)
V = 1 + z * z
D = K * K - j * j * t * t * d * S
N = j * t**2 * (K - d)
P = V * D
B = j * j * t * t * d * S


def dt(p):
    return p.derivative(0)


def dy(p):
    return p.derivative(1)


def div(x, y):
    q, r = divmod(x, y)
    if r:
        raise ArithmeticError("non-polynomial quotient")
    return q


def op(i, p):
    """Trial coordinate and its polarized differential image, by output field.

    For index zero the test variable u is t*P*p. For indices 1 and 2
    the physical potential is P**2*v. The powers of s/2 are restored
    in lower(). In particular (V/D)*P is V**2.
    """
    if i == 0:
        u = t * P * p
        u0 = (
            -dt(d * dt(u)) - div(dy(S * dy(u)), t * t) + 2 * t * p * (K * K + B) * c * c
        )
        u1 = (
            -2
            * div(dt(t * p * j * d * t * t * 2 * z) + dy(t * p * K * (1 - z * z)), t)
            * c
        )
        u2 = (
            -2
            * div(-dt(t * p * j * d * t * t * (1 - z * z)) + dy(t * p * K * 2 * z), t)
            * c
        )
        return [(0, div(u, t), u0), (1, 0 * t, u1), (2, 0 * t, u2)]
    v = t * S * p
    vt = 2 * dt(P) * v + P * dt(v)
    vy = 2 * dy(P) * v + P * dy(v)
    val = -div(dt(V**2 * div(d * t * t * vt, S)) + dy(V**2 * vy), t)
    L = (
        2
        * c
        * (
            K * ((1 - z * z) * vy if i == 1 else 2 * z * vy)
            + j * d * t * t * (2 * z * vt if i == 1 else -(1 - z * z) * vt)
        )
    )
    A = V**2 * v
    R = div(
        dt(N) * (2 * dy(D) * A + D * dy(A)) - N * (dt(D) * dy(A) - dy(D) * dt(A)), t
    )
    return [
        (i, t * P**2 * p, val),
        (0, 0 * t, L),
        (3 - i, 0 * t, (-1 if i == 1 else 1) * R),
    ]


def rad(n, k):
    return Q(comb(k, n) * factorial(k + 1) * factorial(n), factorial(k + n + 2))


def ang(l, k, e):
    if k % 2 != l % 2:
        return Q(0)
    b = (k - l) // 2
    return Q(
        comb(k, l)
        * 2 ** (l + 2 * e + 1)
        * factorial(l + e)
        * factorial(2 * b)
        * factorial(b + l + e),
        factorial(2 * b + 2 * l + 2 * e + 1) * factorial(b),
    )


def norm(n, l, e):
    return Q(1, 2 * n + 2) * Q(
        2 ** (2 * e + 1) * factorial(l + e) ** 2,
        (2 * l + 2 * e + 1) * factorial(l) * factorial(l + 2 * e),
    )


def diag(n, l, e):
    if not e:
        return Q(49, 100) * n * (n + 2) + l * (l + 1) - Q(391, 10)
    return Q(13, 200) * n * (n + 2) + Q(13, 100) * l * (l + 3) - Q(1751, 1000)


cc = (100 - 10 * arb(11).sqrt()) / 89


def prepare(NT, NY):
    global rt, ay, powers
    rt = arb_mat([[rad(n, k) if k >= n else 0 for k in range(NT)] for n in range(NT)])
    ay = [
        arb_mat([[ang(l, k, e) if k >= l else 0 for l in range(NY)] for k in range(NY)])
        for e in (0, 1)
    ]
    powers = [cc**i for i in range(80)]


def project(p, e, parity=0):
    k, l, h = map(int, p.degrees())
    T = arb_mat(rt.nrows(), ay[e].nrows())
    if k >= T.nrows() or l >= T.ncols() or h >= len(powers):
        raise ArithmeticError("Jacobi projection would discard a coefficient")
    for (a, b, r), val in p.to_dict().items():
        a = int(a)
        b = int(b)
        if b % 2 != parity:
            raise ArithmeticError("reflection sector mismatch")
        T[a, b] += val * powers[int(r)]
    return rt * T * ay[e]


def poly(n, l, e):
    # P_n^(0,1)(2t-1) times P_l^(e,e)(y)
    f = sum(
        comb(n, i) * comb(n + 1, n - i) * (t - 1) ** (n - i) * t**i
        for i in range(n + 1)
    )
    g = (
        sum(
            comb(l + e, i) * comb(l + e, l - i) * (y - 1) ** (l - i) * (y + 1) ** i
            for i in range(l + 1)
        )
        / 2**l
    )
    return f * g


def build(odd, nr, ny):
    NT = nr + 14
    NY = ny + 10
    prepare(NT, NY)

    def group(i):
        return (odd + (i == 1)) % 2

    cols = [
        (i, n, l) for i in range(3) for n in range(nr) for l in range(group(i), ny, 2)
    ]
    ind = [
        (i, n, l) for i in range(3) for n in range(NT) for l in range(group(i), NY, 2)
    ]
    diaglist = [diag(n, l, int(i > 0)) for i, n, l in ind]
    if (
        not all(diaglist)
        or min(diag(NT, 0, 0), diag(0, NY, 0), diag(NT, 0, 1), diag(0, NY, 1)) <= 0
    ):
        raise ArithmeticError("signed inverse requires the entire nonpositive spectrum")
    bad = sum(v < 0 for v in diaglist)
    M = len(cols)
    print("building", odd, len(ind), M, bad, flush=True)
    W = arb_mat(len(ind), M)
    A = arb_mat(len(ind), M)
    L = arb_mat(len(ind), M)
    Z = arb_mat(len(ind), M)
    norms = [arb(norm(n, l, int(i > 0))).sqrt() for i, n, l in ind]
    for k, (i, n, l) in enumerate(cols):
        p = poly(n, l, int(i > 0))
        if i or l:
            p = p * t
        for j, v, h in op(i, p):
            e = int(j > 0)
            if v:
                U = project(v, e, group(j))
            if j == 0 and i == 0:
                u = 2 * t * p * (K * K + B) * c * c
                Z0 = project(u, 0, group(j))
                h = h - u
            T = project(h, e, group(j))
            for r, (ii, m, b) in enumerate(ind):
                if ii == j:
                    if v:
                        W[r, k] = U[m, b] / norms[r]
                    if i == 0 and j == 0:
                        Z[r, k] = Z0[m, b] / norms[r]
                    if (i == 0) != (j == 0):
                        L[r, k] = T[m, b] / norms[r]
                    else:
                        A[r, k] = T[m, b] / norms[r]
    print("projected in", round(time.time() - start, 2), "s", flush=True)
    force = arb_mat(len(ind), 1)
    mask = []
    if not odd:
        rho = (Q(181, 1000) - z * z) * Q(1000, 1181)
        polyforce = (
            (1 - 6 * z * z + z**4)
            * Q(1000, 1181) ** 3
            * sum(comb(k + 2, 2) * rho**k for k in range(9))
        )
        Phi = project(polyforce, 0)
        for r, (i, n, l) in enumerate(ind):
            if i == 0:
                force[r, 0] = Phi[n, l] / norms[r]
                mask.append(r)
    return W, A, L, Z, diaglist, bad, force, mask


def dense(A):
    return np.array([[float(v.mid()) for v in row] for row in A.tolist()])


def proposal(A, dim, negative=False):
    # Double precision selects columns only. Nothing is accepted on its sign.
    from scipy.linalg import eigh

    n = len(A)
    if negative:
        A = -A
    _, V = eigh((A + A.T) / 2, subset_by_index=[n - dim, n - 1])
    return arb_mat(V.tolist())


def verify_spd(M, label):
    # Gershgorin on the small compression, using Arb balls only.
    if M.nrows() != M.ncols() or not (M - M.transpose()).contains(
        arb_mat(M.nrows(), M.ncols())
    ):
        raise ArithmeticError("symmetry mismatch")
    gap = arb(1)
    for i in range(M.nrows()):
        s = sum(abs(M[i, j]) for j in range(M.ncols()) if j != i)
        if not (M[i, i] - s > 0):
            raise ArithmeticError((label, i, M[i, i], s))
        gap = gap.min(M[i, i] - s)
    print(
        label,
        M.nrows(),
        "directions, minimum certified margin",
        gap.lower().str(8),
        flush=True,
    )


def lower(data, s, charge=False, mass_shift=Q(1, 10**6), check_negative=True):
    W, A, L, Z, di, bad, h, mask = data
    H = A + L * (s / 2) + Z * (s / 2) ** 2
    if charge:
        # Subtract the requested scalar mass before applying the penalty.
        for r in mask:
            for k in range(W.ncols()):
                H[r, k] -= W[r, k] * mass_shift
    w, b = map(dense, (W, H))
    # J selects a subspace. Only M below certifies its sign.
    d0 = np.array(list(map(float, di)))
    J = w.T @ b
    if charge:
        J = np.pad(J, ((0, 1), (0, 1)))
        J[-1, -1] = -1 / 1000
        J[:-1, -1] = J[-1, :-1] = (w.T @ dense(h)).ravel()
        b = np.hstack([b, dense(h)])
    J -= b.T @ (b / d0[:, None])
    # The omitted coordinates have strictly positive comparison weights.
    R = proposal(J, bad)
    if charge:
        V = arb_mat(R.tolist()[:-1])
        tau = arb_mat([R.tolist()[-1]])
    else:
        V = R
    # W, H are now used at full interval precision.
    images = H * V
    M = (W * V).transpose() * images
    if charge:
        cross = (W * V).transpose() * (h * tau)
        M += cross + cross.transpose()
        images = images + h * tau
        M -= (tau.transpose() * tau) * Q(1, 1000)
    inverse = arb_mat(images)
    for i, den in enumerate(di):
        for k in range(bad):
            inverse[i, k] /= den
    M -= images.transpose() * inverse
    verify_spd(M, "charge" if charge else "lower")
    if charge and check_negative:
        C = proposal(w.T @ dense(A + L * (s / 2) + Z * (s / 2) ** 2), 1, negative=True)
        verify_spd(
            -((W * C).transpose() * ((A + L * (s / 2) + Z * (s / 2) ** 2) * C)),
            "negative trial",
        )


if __name__ == "__main__":
    upper = Q(6265383, 10**6)
    odd = build(1, 10, 10)
    lower(odd, upper)
    even = build(0, 26, 20)
    lower(even, Q(626537, 10**5))
    lower(even, upper, True)
    print("Verified", flush=True)
