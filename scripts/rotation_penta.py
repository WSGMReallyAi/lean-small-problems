"""Certified pentahedral test for a rational quaternary cubic.

See notes/rotation-circuit.md. Input from stdin or one JSON file.
Supply "cubic": 20 rational coefficients (lexicographic monomial order),
or "rows" and "weights" as in rotation_ternary.py with four columns.
The test is conditional on the analytic and quartic hypotheses in the note.
No output for unsupported degeneracies is to be interpreted as noncoverage.
"""
import json
import sys
from fractions import Fraction
from functools import reduce
from itertools import combinations_with_replacement

import sympy as sp
from flint import acb, acb_poly, arb, ctx, fmpq

X = sp.symbols("x y z w")
T = sp.Symbol("T")
Q = tuple(combinations_with_replacement(range(4), 2))
C = tuple(combinations_with_replacement(range(4), 3))
MON = tuple(sp.prod(X[i] for i in c) for c in C)


class Unsupported(Exception):
    pass


def require(h, msg):
    if not h:
        raise Unsupported(msg)


def rat(q):
    if type(q) not in (int, str):
        raise ValueError("请用整数或分数字符串")
    return sp.Rational(Fraction(q))


def parse(data):
    if not isinstance(data, dict):
        raise ValueError("请输入 JSON 对象")
    if set(data) == {"cubic"} and len(data["cubic"]) == len(C):
        return sp.expand(sum(rat(a)*m for a, m in zip(data["cubic"], MON)))
    if not {"weights", "rows"} <= set(data) <= {"weights", "rows", "whiten"}:
        raise ValueError("需要 20 个系数，或权重与四维行向量")
    p = sp.Matrix(list(map(rat, data["weights"])))
    a = sp.Matrix([[rat(v) for v in row] for row in data["rows"]])
    if a.shape != (len(p), 4) or sum(p) != 1 or min(p) < 0:
        raise ValueError("检查行数、非负权与权重总和")
    if p.T*a != sp.zeros(1, 4):
        raise ValueError("不平衡")
    cov = a.T*sp.diag(*p)*a
    if not cov.det() or (cov != sp.eye(4) and data.get("whiten") is not True):
        raise ValueError("需要单位协方差，或明确设置 whiten=true 研究白化后的满秩模型")
    return sp.expand(sum(weight*t**3 for weight, t in zip(p, a*sp.Matrix(X))))


def linear_comb(mats, coeff):
    return sum((m*a for m, a in zip(mats, coeff)), sp.zeros(*mats[0].shape))


def regular_comb(mats, invariant, first=2):
    # A single chart followed, if needed, by a symbolic Cauchy bound.
    def comb(t):
        return linear_comb(mats, [1, t, t**2, t**3])

    m = comb(first)
    if invariant(m):
        return m
    poly = sp.Poly(invariant(comb(T)), T, domain=sp.QQ)
    require(not poly.is_zero, "找不到正规仿射图或分离元")
    return comb(2 + max([0] + [sp.ceiling(abs(a/poly.LC()))
                               for a in poly.all_coeffs()[1:]]))


def recover(f):
    """Recover a degree-five algebra, the four coordinate operators U and L."""
    # Quadratic differential operators annihilating f.
    A = sp.Matrix([[f.diff(X[i], X[j], v) for i, j in Q] for v in X])
    require(A.rank() == 4, "偏导秩不足四")
    K = sp.Matrix.hstack(*A.nullspace())
    # Multiplication of a quadratic by each coordinate.
    M = [sp.Matrix(20, 10, lambda i, j: int(C[i] == tuple(sorted((*Q[j], h)))))
         for h in range(4)]
    syz = sp.Matrix.hstack(*(m*K for m in M)).nullspace()
    require(bool(syz), "无线性协同关系")
    V = sp.Matrix.hstack(*(K*s for u in syz for s in sp.Matrix(4, 6, list(u)).T.columnspace()))
    require(V.rank() == 5, "二次关系空间不满足五项条件")
    V = sp.Matrix.hstack(*V.columnspace())
    J = sp.Matrix.hstack(*(m*V for m in M))
    require(J.rank() == 15, "三次商空间维数不为五")
    proj = sp.Matrix.hstack(*J.T.nullspace()).T
    # Coordinate vectors for free columns in the quotient.
    piv = V.T.rref()[1]
    incl = sp.eye(10)[:, [i for i in range(10) if i not in piv]]
    L = [proj*m*incl for m in M]
    W = regular_comb(L, lambda m: m.det(method="domain-ge")).inv()
    Y = [W*m for m in L]
    gen = regular_comb(Y, lambda m: m.charpoly().as_poly().discriminant(), first=3)
    powers = [gen**j for j in range(5)]
    require(all(m*gen == gen*m for m in Y), "乘法不交换")
    kernel = sp.Matrix([[sp.trace(t*m) for t in powers] for m in Y]).nullspace()
    require(len(kernel) == 1, "线性关系不唯一")
    R = linear_comb(powers, kernel[0])
    require(R.det() != 0, "线性关系有零系数")
    U = [m*R for m in Y]
    products = [U[i]*U[j]*U[k] for i, j, k in C]
    traces = sp.Matrix([[sp.trace(t*m) for t in powers] for m in products])
    rhs = sp.Matrix([f.diff(X[i], X[j], X[k])/6 for i, j, k in C])
    require(traces.rank() == 5, "立方列不独立")
    rows = list(traces.T.rref()[1])
    sol = traces[rows, :].inv()*rhs[rows, :]
    require(traces*sol == rhs, "原式与重建的二十个系数不一致")
    B = linear_comb(powers, sol)
    require(B.det() != 0, "存在零系数")
    # Express B^(-1) in the same monogenic algebra.
    inv = B.inv()
    coord = sp.Matrix.hstack(*(m.reshape(25, 1) for m in powers))
    idx = list(coord.T.rref()[1])
    b = coord[idx, :].inv()*inv.reshape(25, 1)[idx, :]
    require(linear_comb(powers, b) == inv, "逆元校验失败")
    return gen.charpoly(T).as_poly(), b, inv


def separation(inv):
    """Rational lower bound on every NONZERO signed sum of five square roots."""
    # Exponential moments of the sum, using the log derivative of cosh.
    a = [sp.Rational(1, sp.factorial(2*j)) for j in range(17)]
    logd = [sp.S.Zero]
    power = [sp.eye(5)]
    mean = [sp.S.One]
    for j in range(1, 17):
        power.append(power[-1]*inv)
        logd.append(j*a[j] - sum(logd[i]*a[j-i] for i in range(1, j)))
        mean.append(sum(logd[i]*sp.trace(power[i])*mean[j-i] for i in range(1, j+1))/j)
    sums = [32*sp.factorial(2*j)*mean[j] for j in range(17)]
    coeff = [sp.S.One]
    for j in range(1, 17):
        coeff.append(-sum(sums[i]*coeff[j-i] for i in range(1, j+1))/(2*j))
    while not coeff[-1]:
        coeff.pop()
    return 1/(1 + max([0] + [abs(t/coeff[-1]) for t in coeff[:-1]]))


def ball(t):
    return arb(fmpq(int(t.p), int(t.q)))


def classify(f):
    poly, b, inv = recover(f)
    real_count = poly.count_roots(-sp.oo, sp.oo)
    bound = separation(inv)
    digits = 128
    while digits <= 16384:
        with ctx.workprec(digits):
            try:
                roots = acb_poly([ball(t) for t in reversed(poly.all_coeffs())]).roots(
                    tol=arb(2)**(-digits//2), maxprec=digits*2)
            except ValueError:
                digits *= 2
                continue
            p = acb_poly([ball(t) for t in b])
            re = [p(z).real for z in roots if 0 in z.imag]
            pairs = [p(z) for z in roots if z.imag > 0]
            if len(re) != real_count or len(re)+2*len(pairs) != 5 or any(0 in v for v in re):
                digits *= 2
                continue
            if any(v < 0 for v in re) and any(v > 0 for v in re):
                return False, int(real_count), "实系数异号"
            sign = 1 if re[0] > 0 else -1
            weights = [(v*sign).sqrt() for v in re]
            # Sorting via interval min/max is safe even with repeated weights.
            for i in range(1, len(weights)):
                for j in range(i, 0, -1):
                    a, d = weights[j-1:j+1]
                    weights[j-1:j+1] = a.min(d), a.max(d)
            w = weights[0]
            rest = weights[1:] + [(2*(abs(z)+sign*z.real)).max(arb(0)).sqrt() for z in pairs]
            if len(rest) == 4:
                a, b1, c, d = rest
                off = abs(d-a-b1-c).min(abs(d+a-b1-c))
            elif len(rest) == 3:
                off = abs(2*reduce(arb.max, rest)-sum(rest))
            else:
                off = abs(rest[0]-rest[1])
            gap = off-w
            if gap < 0 or gap > 0:
                return bool(gap < 0), int(real_count), "严格跨越" if gap < 0 else "存在缺口"
            if abs(gap)**2 < ball(bound):
                return True, int(real_count), "恰好平分，普通实二重点"
        digits *= 2
    raise Unsupported("精度上限内未分离代数数")


if __name__ == "__main__":
    try:
        if len(sys.argv) == 2:
            with open(sys.argv[1], encoding="utf-8") as src:
                data = json.load(src)
        elif len(sys.argv) == 1:
            data = json.load(sys.stdin)
        else:
            raise ValueError("python scripts/rotation_penta.py [input.json]")
        f = parse(data)
        yes, r, why = classify(f)
        print("三次式", f)
        print("实项数", r, "共轭对数", (5-r)//2, why)
        if data.get("whiten") is True:
            print("判定适用于协方差归一化后的模型")
        print("在证明稿的适用条件下，" + ("可局部覆盖。" if yes else "存在受阻方向。"))
    except Unsupported as exc:
        print("本程序未判定。", exc)
        sys.exit(2)
    except (ValueError, TypeError, ZeroDivisionError) as exc:
        raise SystemExit(str(exc)) from exc
