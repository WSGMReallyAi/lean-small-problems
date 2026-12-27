"""Static work fractions from (h, charges, A or Gram), using rational arithmetic.

Example input (stdin or a JSON file):
{"h":40, "charges":[1,2], "gram":[[5,1],[1,5]], "order":10}

See notes/rotation-work.md for the proof of the two error bounds.
The calculation is a recurrence in charge variables only.
Use integers, decimal strings, or fractions "a/b". No third-party packages.
"""
import json
import sys
from fractions import Fraction as F
from math import isqrt


def gram_matrix(data, n):
    if ("A" in data) == ("gram" in data):
        raise ValueError("请提供 A 或 gram 其中一项")
    if "A" in data:
        a = [list(map(F, r)) for r in data["A"]]
        if len(a) != n or any(len(r) != len(a[0]) for r in a):
            raise ValueError("A 的行数须等于场数，列数须一致")
        return [[sum((u*v for u, v in zip(r, s)), F()) for s in a] for r in a]
    g = [list(map(F, r)) for r in data["gram"]]
    if len(g) != n or any(len(r) != n for r in g) or g != list(map(list, zip(*g))):
        raise ValueError("Gram 矩阵必须为与场数匹配的实对称方阵")
    # Exact Schur complements, allowing singular positive semidefinite matrices.
    a = [r[:] for r in g]
    for k in range(n):
        pivot = a[k][k]
        if pivot < 0 or (not pivot and any(a[k][k:])):
            raise ValueError("Gram 矩阵不是半正定的")
        if pivot:
            for i in range(k+1, n):
                for j in range(k+1, n):
                    a[i][j] -= a[i][k]*a[k][j]/pivot
    return g


def coefficients(p, C, N):
    """W_m stored as exponent -> coefficient times p^exponent. See (3)."""
    n = len(p)
    W = [{}, {tuple(int(i == j) for j in range(n)): pi
              for i, pi in enumerate(p) if pi}]
    yield p
    for m in range(2, N+1):
        current = {}
        for k in range(1, m//2+1):
            factor = F(-1 if k*2 == m else -2, 2*m)
            for x, u in W[k].items():
                cx = [sum(a*b for a, b in zip(row, x)) for row in C]
                for y, v in W[m-k].items():
                    z = tuple(a+b for a, b in zip(x, y))
                    current[z] = current.get(z, F()) + factor*u*v*sum(
                        a*b for a, b in zip(cx, y))
        W.append({z: value for z, value in current.items() if value})
        yield [sum((z[i]*v for z, v in W[m].items()), F()) for i in range(n)]


def weights(T, S, N, low):
    """Weights on coefficients of d(Tp)/T and the l1 truncation bound."""
    # For L >= 2 sqrt(S), the shifted binomial map lands in the proven sector.
    L = isqrt((4*S).numerator // (4*S).denominator)
    if L*L < 4*S:
        L += 1
    tau = 1/(8*S)
    rho = 1-(1+T/tau)**(-L)
    tail = 5*rho**N/(1-rho)
    r = 2*S*T
    if r < 1 and r**N/(1-r) <= tail:
        return "direct", [T**k for k in range(N)], r**N/(1-r)
    if tail >= low:
        return "sector", [], tail
    # Exact truncated composition with tau*((1-z)^(-1/L)-1), evaluated at rho.
    coef = [F(1)]
    for k in range(1, N):
        coef.append(coef[-1]*rho*(F(1, L)+k-1)/k)
    coef = [F(0)] + [tau*x for x in coef[1:]]
    power, w = [F(1)] + [F(0)]*(N-1), [F(1)]
    for k in range(1, N):
        power = [F()] * k + [sum((power[j]*coef[i-j] for j in range(k-1, i)), F())
                              for i in range(k, N)]
        w.append(sum(power))
    return "sector", w, tail


def exact_string(x):
    """Keep exact output even when a decimal exceeds Python's digit limit."""
    try:
        return str(x)
    except ValueError:
        return f"{x.numerator:#x}/{x.denominator:#x}"


def solve(data):
    allowed = {"charges", "h", "J", "order", "gram", "A"}
    if set(data)-allowed:
        raise ValueError("未识别输入项 " + str(set(data)-allowed))
    if F(data.get("J", 0)) != 0:
        raise ValueError("此算法仅适用于球对称静态分支，须 J=0")
    h = F(data["h"])
    q2 = [F(q)**2 for q in data["charges"]]
    if h <= 0 or not sum(q2):
        raise ValueError("须有 h>0 且至少一份非零电荷")
    N = data.get("order", 10)
    if type(N) is not int or N < 1:
        raise ValueError("order 必须为正整数")
    p = [q/sum(q2) for q in q2]
    G = gram_matrix(data, len(p))
    C = [[1+x for x in row] for row in G]
    proj = [sum(x*y for x, y in zip(row, p)) for row in C]
    if len({x for x, pi in zip(proj, p) if pi}) == 1:
        return {"method": "balanced", "certified": True, "lambda": list(map(exact_string, p)), "l1_bound": "0"}
    T = 2*sum(q2)/h**2
    S = max(C[i][i] for i in range(len(p)) if p[i])
    low = 1/(1+S*T/2)
    method, w, error = weights(T, S, N, low)
    if error >= low:
        return {"method": method, "order": N, "certified": False,
                "message": "该阶数不足以保证分母为正。请提高阶数。强场时理论界可能过于保守。"}
    approx = [F() for _ in p]
    for factor, vector in zip(w, coefficients(p, C, N)):
        approx = [a+factor*v for a, v in zip(approx, vector)]
    approx = [max(F(), a) for a in approx]
    normalized = [a/sum(approx) for a in approx]
    return {"method": method, "order": N, "certified": True,
            "lambda": list(map(exact_string, normalized)), "l1_bound": exact_string(2*error/low)}


if __name__ == "__main__":
    try:
        with open(sys.argv[1], encoding="utf-8") if len(sys.argv) > 1 else sys.stdin as src:
            print(json.dumps(solve(json.load(src, parse_float=F)), ensure_ascii=False, indent=2))
    except (KeyError, ValueError, TypeError, ZeroDivisionError, OSError) as exc:
        sys.exit("输入错误 " + str(exc))
