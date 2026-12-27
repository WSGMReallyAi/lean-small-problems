"""Certified outer bounds for rotating energy minimizers. See rotation-envelope.md.

Example:
  echo '{"h":10,"J":"1/100","charges":[1,2],"A":[[1],["-1/2"]],"step":"1/50","order":23}' | python scripts/rotation_envelope.py

Inputs are rational numbers, given as integers, decimals or fraction strings.
The program implements only the static comparison bound, not the general
finite optimization hierarchy. All sign and containment tests use fractions.
"""
from fractions import Fraction as F
import json
import sys
if __package__:
    from .rotation_work import coefficients, exact_string, gram_matrix
else:
    from rotation_work import coefficients, exact_string, gram_matrix


def static_value(q2, h, C, N):
    """Enclose m(0)/h by its degree-N direct expansion."""
    e = sum(q2)
    if not e:
        return F(), F()
    p = [q/e for q in q2]
    T = 2*e/h**2
    r = 2*T*max(C[i][i] for i, q in enumerate(q2) if q)
    if r >= 1:
        raise ValueError("直接级数界要求 2ST<1，超出时需要改用延拓或其他上下界")
    center = sum(T**k * sum(v)/k for k, v in enumerate(coefficients(p, C, N), 1))
    error = T*r**N/((N+1)*(1-r))
    return max(F(), center-error), min(T, center+error)


def read(q2, h, j, C, N, step):
    base, high = static_value(q2, h, C, N)
    upper = high + 4*j**2/h**4
    work = []
    for i, q in enumerate(q2):
        if q == 0:
            work.append((F(), F()))
            continue
        def lower_perturbed(t):
            z = q2[:]
            z[i] = q*(1+t)
            return static_value(z, h, C, N)[0]
        lo = (lower_perturbed(step)-upper)/step
        hi = (upper-lower_perturbed(-step))/step
        work.append((max(lo, -upper), min(hi, upper)))
    return (base, upper), work


def ratios(work):
    left, right = [sum(col) for col in zip(*work)]
    if left <= 0 <= right:
        return None
    ans = []
    for lo, hi in work:
        # Extremes of x/(x+y) on a rectangle avoiding a zero denominator.
        other_lo, other_hi = left - lo, right - hi
        corners = (lo/left, lo/(lo+other_hi), hi/(hi+other_lo), hi/right)
        ans.append((min(corners), max(corners)))
    return ans


def display(pair, digits=10):
    def fmt(i):
        a, b = divmod(abs(i), 10**digits)
        return ("-" if i < 0 else "") + str(a) + "." + str(b).zfill(digits)
    lo, hi = pair
    scale = 10**digits
    return {"outer": [fmt(lo*scale // 1), fmt(-((-hi*scale)//1))],
            "exact": [exact_string(lo), exact_string(hi)]}


def solve(data):
    if set(data) - {"h","J","A","gram","charges","order","step"}:
        raise ValueError("有未识别的输入项")
    h, j = F(data["h"]), F(data["J"])
    q2 = [F(x)**2 for x in data["charges"]]
    t, N = F(data["step"]), data["order"]
    if h <= 0 or not sum(q2) or not 0 < t <= 1 or type(N) is not int or N < 1:
        raise ValueError("要求 h>0，总电荷平方>0，0<step≤1，order 为正整数")
    G = gram_matrix(data,len(q2))
    C = [[1+x for x in row] for row in G]
    if any(C[i][k]<0 for i, x in enumerate(q2) if x for k,y in enumerate(q2) if y):
        raise ValueError("静态比较要求所有带电行两两内积不低于 -1")
    npc = all(G[i][i]<=3 for i in range(len(G))) and all(
        abs(G[i][k])<=1 and (1+abs(G[i][k]))**2 <= (3-G[i][i])*(3-G[k][k])
        for i in range(len(G)) for k in range(i))
    values, work = read(q2,h,j,C,N,t)
    ans = {"full_NPC_sufficient_condition": npc, "minimum_over_h": display(values),
           "twice_QPhi_over_h": [display(x) for x in work]}
    out = ratios(work)
    if out is None:
        ans["message"] = "总电功的区间含零，无法据此归一化"
    else:
        ans["lambda"] = [display(x) for x in out]
        ans["excludes_bare_fractions"] = any(not lo <= q/sum(q2) <= hi
                                             for q,(lo,hi) in zip(q2,out))
    return ans


if __name__ == "__main__":
    try:
        with open(sys.argv[1], encoding="utf-8") if len(sys.argv)>1 else sys.stdin as src:
            print(json.dumps(solve(json.load(src, parse_float=F)), ensure_ascii=False, indent=2))
    except (ValueError, KeyError, TypeError, OSError, ZeroDivisionError) as exc:
        sys.exit("输入错误 " + str(exc))
