"""Exact cubic classifier under the hypotheses of notes/rotation-window.md.

Read JSON from stdin or one file. Use integers or strings like "2/5".
Either supply {"cubic":[...]} in BASIS order, or
{"weights":[...], "rows":[[a,b,c], ...]} with centered rows of
unit covariance, i.e. couplings already divided by the exact critical s.
For a general centered frame, "whiten":true explicitly requests the model
obtained after covariance normalization. It changes the input couplings.
"""
import json
import sys
from fractions import Fraction

import sympy as sp

X = x, y, z = sp.symbols("x y z")
BASIS = (x**3, x**2*y, x**2*z, x*y**2, x*y*z, x*z**2, y**3, y**2*z, y*z**2, z**3)
QUADS = (x*x, x*y, x*z, y*y, y*z, z*z)


def rational(q):
    if type(q) not in (str, int):
        raise ValueError("请用整数或分数字符串，避免浮点误差")
    return sp.Rational(Fraction(q))


def matrix(forms, basis):
    return sp.Matrix([[f.coeff_monomial(m) for m in basis]
                      for f in (sp.Poly(g, *X) for g in forms)])


def h(f):
    return sp.expand(sp.hessian(f, X).det())


def det10(f):
    return matrix([v * f.diff(u) for u in X for v in X] + [h(f)], BASIS).det(method="domain-ge")


def classify(f):
    """Return the answer, reason and an exact scalar witness."""
    f = sp.expand(f)
    coeff = matrix([f.diff(u) for u in X], QUADS)
    ids = coeff.T.rref()[1]
    d = len(ids)
    if d == 0:
        return True, "三次项为零", d
    if d == 1:
        return False, "单个线性式的立方", d
    if d == 2:
        u, v = X[ids[0]], X[ids[1]]
        g = sp.Poly(f.subs(X[3 - sum(ids)], 0), u, v)
        a, b, c, e = (g.coeff_monomial(t) for t in (u**3, u*u*v, u*v*v, v**3))
        delta = b*b*c*c - 4*a*c**3 - 4*b**3*e - 27*a*a*e*e + 18*a*b*c*e
        return bool(delta >= 0), "二元判别式", delta
    delta = det10(f)
    if delta:
        return bool(delta > 0), "三元行列式", delta
    h1 = h(f)
    g = sp.Poly(f, *X, domain=sp.QQ).gcd(sp.Poly(h1, *X, domain=sp.QQ))
    if g.total_degree() == 3:
        return True, "三条复射影直线，允许共轭", 3
    if g.total_degree() == 1:
        q = sp.Poly(f, *X, domain=sp.QQ).exquo(g).as_expr()
        m = sp.hessian(q, X)
        definite = m[:2, :2].det() > 0 and m[0, 0] * m.det() > 0
        return not definite, "直线乘二次型，检查定号", q
    if g.total_degree() != 0:
        raise ArithmeticError("unexpected Hessian gcd")
    h2 = h(h1)
    return h2 != 0, "不可约奇异三次式，检查二次迭代 Hessian 行列式", h2


def read(data):
    if not isinstance(data, dict):
        raise ValueError("请输入 JSON 对象")
    if set(data) == {"cubic"} and len(data["cubic"]) == 10:
        return sum(rational(q)*m for q, m in zip(data["cubic"], BASIS))
    if not {"weights", "rows"} <= set(data) <= {"weights", "rows", "whiten"}:
        raise ValueError("需要十个三次系数，或权重和三维行向量")
    p = sp.Matrix(list(map(rational, data["weights"])))
    a = sp.Matrix([[rational(v) for v in row] for row in data["rows"]])
    if a.shape != (len(p), 3) or sum(p) != 1 or min(p) < 0:
        raise ValueError("检查行数、非负权与权重总和")
    if p.T*a != sp.zeros(1, 3):
        raise ValueError("未满足平衡条件")
    cov = a.T * sp.diag(*p) * a
    if cov.det() == 0:
        raise ValueError("协方差必须满秩")
    if cov != sp.eye(3) and data.get("whiten") is not True:
        raise ValueError("协方差非单位阵，如需研究归一化后的另一模型请设置 whiten=true")
    return sum(weight * t**3 for weight, t in zip(p, a*sp.Matrix(X)))


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("python scripts/rotation_ternary.py [input.json]")
    try:
        if len(sys.argv) == 2:
            with open(sys.argv[1], encoding="utf-8") as src:
                data = json.load(src)
        else:
            data = json.load(sys.stdin)
        form = sp.expand(read(data))
        yes, reason, certificate = classify(form)
        print("三次式", form)
        print(reason, certificate)
        if data.get("whiten") is True:
            print("结果适用于协方差归一化后的模型")
        print("在证明稿的首临界及四次项假设下，" +
              ("可局部覆盖全部小电荷。" if yes else "存在局部受阻的电荷方向。"))
    except (ValueError, TypeError, ZeroDivisionError) as exc:
        raise SystemExit(str(exc)) from exc
