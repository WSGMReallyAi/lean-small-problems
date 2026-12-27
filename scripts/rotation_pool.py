"""Ordinary-axis certificate and signed work enclosures. See notes/rotation-pool.md.

Read rational A or gram. Optional inputs h, J, charges, step give work bounds
for all global minimizers with |angular momentum| <= |J|. No branch selection.
"""
from fractions import Fraction as F
import json
import sys

if __package__:
    from .rotation_work import gram_matrix
    from .rotation_envelope import display
else:
    from rotation_work import gram_matrix
    from rotation_envelope import display


def axis(G):
    """Decide Bounds for some orientation, using forced relative signs."""
    n = len(G)
    excess = [max(F(), G[i][i]-3) for i in range(n)]
    b = max(excess) or F(1)
    if b > 2:
        return {"passed": False, "reason": "本判据要求 b ≤ 2"}
    u = [e/(4-b+e) if e else F(1) for e in excess]
    edges = [[] for _ in G]
    for i, row in enumerate(G):
        for j in range(i):
            v = row[j]
            if abs(v) >= 1:
                return {"passed": False, "reason": "非对角元绝对值须小于 1",
                        "pair": [j+1, i+1]}
            # Weak rows can take sufficiently small positive u for either orientation.
            for k in (i, j):
                if not excess[k]:
                    u[k] = min(u[k], (1-abs(v))/4)
            w = max(u[i], u[j])
            lo, hi = 4*w-1, 1-2*w
            same, opposite = lo <= v <= hi, lo <= -v <= hi
            if not same and not opposite:
                return {"passed": False, "reason": "两种相对取向均不可用",
                        "pair": [j+1, i+1]}
            if same != opposite:
                sign = 1 if same else -1
                edges[i].append((j, sign))
                edges[j].append((i, sign))
    signs = [0]*n
    for i in range(n):
        if signs[i]:
            continue
        signs[i] = 1
        stack = [i]
        while stack:
            j = stack.pop()
            for k, s in edges[j]:
                if not signs[k]:
                    signs[k] = s*signs[j]
                    stack.append(k)
                elif signs[k] != s*signs[j]:
                    return {"passed": False, "reason": "闭环相对取向不相容"}
    sigma = [(1-v)/v for v in u]
    tau = [50+4*w if G[i][i] < 3 else w for i, w in enumerate(sigma)]
    return {"passed": True, "b": str(b), "signs": signs,
            "u": list(map(str, u)), "tau": list(map(str, tau))}


def work(G, h, J, charges, t):
    if h <= 0 or not 0 < t <= 1 or len(charges) != len(G):
        raise ValueError("要求 h>0，0<step≤1，电荷列长度须与行数一致")
    a = [2*q*q/h**2 for q in charges]
    C = [[1+v for v in row] for row in G]
    if any(c < 0 for i, row in enumerate(C) for j, c in enumerate(row) if a[i] and a[j]):
        return {"message": "静态比较需要原始带电行内积不小于 -1"}
    k = [sum(c*x for c, x in zip(row, a)) for row in C]
    L = sum(x*y for x, y in zip(a, k))
    R = 4*J**2/h**4
    joint = t*L/4+R/t
    total = sum(x/(1+2*y) for x, y in zip(a, k) if x)-R
    static, boxes = [], []
    for i, (x, y) in enumerate(zip(a, k)):
        if not x:
            static.append((F(), F()))
            boxes.append((F(), F()))
            continue
        ell = sum(c*w*z for c, w, z in zip(C[i], a, k))
        lower = x*max(1/(1+y), 1-y/2)
        upper = x*min(1, 1-y/2+ell/3+y*y/6)
        static.append((lower, upper))
        error = t*C[i][i]*x*x/4+R/t
        boxes.append((max(lower-error, x/(1+y+C[i][i]*x)-R), upper+error))
    slo, shi = map(sum, zip(*static))
    blo, bhi = map(sum, zip(*boxes))
    dlo, dhi = max(total, slo-joint, blo), min(shi+joint, bhi)
    result = {"joint_l1_error": str(joint), "doubling_lower": str(total),
              "sum_work": display((dlo, dhi)), "twice_QPhi_over_h": list(map(display, boxes))}
    if dlo <= 0:
        result["message"] = "尚未证明总电功为正，未归一化"
        return result
    ratios = []
    for lo, hi in boxes:
        corners = (lo/dlo, lo/dhi, hi/dlo, hi/dhi)
        ratios.append((min(corners), max(corners)))
    result["lambda"] = list(map(display, ratios))
    result["excludes_bare_fractions"] = any(
        not lo <= x/sum(a) <= hi for x, (lo, hi) in zip(a, ratios))
    return result


def solve(data):
    if not isinstance(data, dict) or set(data)-{"A", "gram", "h", "J", "charges", "step"}:
        raise ValueError("请输入含 A 或 gram 的 JSON 对象，检查是否有多余输入项")
    n = len(data.get("A", data.get("gram", [])))
    if not n:
        raise ValueError("至少需要一个场")
    G = gram_matrix(data, n)
    result = {"axis_certificate": axis(G)}
    if set(data) & {"h", "J", "charges", "step"}:
        result["minimizers"] = work(G, F(data["h"]), F(data["J"]),
                                    list(map(F, data["charges"])), F(data.get("step", "1/20")))
    return result


if __name__ == "__main__":
    try:
        with open(sys.argv[1], encoding="utf-8") if len(sys.argv)>1 else sys.stdin as src:
            print(json.dumps(solve(json.load(src, parse_float=F)), ensure_ascii=False, indent=2))
    except (ValueError, KeyError, TypeError, OSError, ZeroDivisionError) as exc:
        sys.exit("输入错误 " + str(exc))
