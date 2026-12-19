"""Kerr–Newman scalar derivative at zero coupling, not a finite-coupling metric.

Inputs use the four-dimensional mass convention g_tt = -1 + 2*M/r + ...
Pass decimal strings for high precision. The coordinates are r and y = cos(theta).
If r is None the outer horizon is used. See notes/rotation-pole.md.
"""

from mpmath import mp


def scalar_response(M, a, charges, rows, r=None, y=0, digits=30):
    """Return the vector d sigma / d lambda at lambda = 0 for coupling lambda*rows."""
    with mp.workdps(2*digits + 25):
        M, a, y = map(mp.mpf, (M, a, y))
        q = list(map(mp.mpf, charges))
        alpha = [list(map(mp.mpf, row)) for row in rows]
        if not q or len(q) != len(alpha) or len({len(row) for row in alpha}) != 1:
            raise ValueError("每个电荷需要一行，矩阵的行长度必须相同")
        e = mp.fsum(u*u for u in q)
        if not (M > 0 and M*M > a*a + e and abs(y) <= 1):
            raise ValueError("需要正质量、非极端背景及 -1 ≤ y ≤ 1")
        d = mp.sqrt(M*M - a*a - e)
        P = M + d
        r = P if r is None else mp.mpf(r)
        if not r >= P:
            raise ValueError("半径必须在外视界或其外部")
        x = r - M
        K = 2*a*a + e
        z = r + mp.j*a*y
        H = 2*(x + d)*P + K + 2*mp.j*a*d*y
        D = (K - 2*mp.j*a*x*y)**2 - 4*a*a*(1-y*y)*(x*x-d*d)
        H1 = 1 + (x+d)/M
        D1 = 2*K - 4*mp.j*a*x*y
        G = 4*(x+d)*(P*P+a*a)*z
        if abs(D/H**2) < mp.power(10, -digits-8):
            J = -4*H1/H**2 + 4*D1/(3*H**3)
        else:
            w = mp.sqrt(D)
            # H-w = G/(H+w). Both H+w and H-w have positive real part.
            integral = 2/w*(mp.log(H+w)-mp.log(G/(H+w)))
            J = D1/(2*D)*(4*H/G-integral)-4*H1/G
        psi = mp.re(-1/(M*z) + e*J)
        result = [psi*mp.fsum(u*u*c for u, c in zip(q, column))
                  for column in zip(*alpha)]
        with mp.workdps(digits):
            return [+v for v in result]


if __name__ == "__main__":
    with mp.workdps(40):
        answer = scalar_response(4, 3, [1, -1, 2], [[1, 2], [0, -1], [1, 0]])
        expected = -mp.mpf(3)/68 - mp.log(mp.mpf(17)/5)/48
        assert abs(answer[0] - 5*expected) < mp.mpf("1e-29")
        assert abs(answer[1] - expected) < mp.mpf("1e-29")
        print("外视界赤道上的标量响应", mp.nstr(answer, 25))
