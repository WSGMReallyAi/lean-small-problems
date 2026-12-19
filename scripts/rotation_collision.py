"""Two specified seven-charge examples, with a signed angular coordinate.

Use python-flint. For general rational input, check the hypotheses of §2.
An inconclusive interval raises an exception. There is no grid search.
"""
from fractions import Fraction as Q
from flint import ctx
from rotation_wall import ball


def node(g, delta=Q(1, 2500), sign=1, bits=96):
    """c=(2,3/2,1), d=(0,1,0), a=1/2. Solve K=0 for u before bisection."""
    if len(g) != 7 or not 0 < delta <= Q(1, 2500) or sign not in (-1, 1):
        raise ValueError("invalid input")
    if not (max(map(abs, g)) <= 1 and g[0] <= g[1] <= g[2] and g[0] < g[2]):
        raise ValueError("check range and ordering")
    with ctx.workprec(2*bits + 100):
        h = [ball(delta*x + int(i >= 3)) for i, x in enumerate(g)]
        e2 = h[2]-h[0]
        e, theta = e2.sqrt(), ball((g[1]-g[0])/(g[2]-g[0]))
        base = [ball(2), ball('1.5'), ball(1)]
        def tail(u):
            return [base[0], base[1]-u, base[2]]
        def offset(s, u):
            return sum(w*(hj-h[3])*sj for w, hj, sj in zip(tail(u), h[4:], s[1:]))/e
        s0 = [(hj-h[0]).sqrt() for hj in h[3:]]
        if not (abs(offset(s0, ball('-.5'))) < ball('.8')
                and abs(offset(s0, ball('.5'))) < ball('.8')):
            raise ArithmeticError("tail condition not certified")

        def evaluate(t):
            q, r = (t*t+theta).sqrt(), (t*t+1).sqrt()
            s = [(hj-h[0]+e2*t*t).sqrt() for hj in h[3:]]
            b = [(hj-h[1])*sj for hj, sj in zip(h[3:], s)]
            u = (sum(w*v for w, v in zip(base, b[1:])) - ball('4.5')*b[0]
                 + e**3*(theta*t+sign*(1-theta)*r))/(b[0]+b[2])
            f = (h[3]-h[0])*t + sign*((h[3]-h[1])*q-(h[3]-h[2])*r) + offset(s, u)
            return f, u, [e*t, sign*e*q, -sign*e*r, s[0]] + [-v for v in s[1:]]

        lo, hi = Q(-3, 2), Q(3, 2)
        if not evaluate(ball(lo))[0] < 0 < evaluate(ball(hi))[0]:
            raise ArithmeticError("endpoint check failed")
        while hi-lo > Q(1, 2**bits):
            mid = (lo+hi)/2
            val = evaluate(ball(mid))[0]
            if val > 0:
                hi = mid
            elif val < 0:
                lo = mid
            else:
                raise ArithmeticError("midpoint sign unresolved")
        t = ball(lo).union(ball(hi))
        f, u, y = evaluate(t)
        w = [ball(1)]*3 + [ball('4.5')+u] + tail(u)
        def mean(v):
            return sum(a*x for a, x in zip(w, v))/12
        z = mean([x*x for x in y])
        d = mean([1/x for x in y])*z.sqrt()
        m = mean([x**5 for x in y])/z**2/z.sqrt()
        q = mean([x**4 for x in y])/z**2-1
        if not (0 in f and 0 in mean(y) and 0 in mean([x**3 for x in y])
                and 0 in mean([x*v for x, v in zip(y, h)])
                and abs(u) < 20*ball(delta) and abs(m*d) < ball('.25')
                and ball('.330') < q < ball('.334') and t*d > 0):
            raise ArithmeticError("moment or sign check failed")
        return dict(u=u, t=t, q=q, D=d, DM5=d*m)


if __name__ == "__main__":
    def report(label, data):
        print(label)
        for name, x in data.items():
            print(name, x.str(20))
    adverse = node(list(map(Q, ['-1','.99','1','-.98','.90','.85','.80'])))
    if not adverse['t'] < 0:
        raise ArithmeticError("unexpected sign")
    report("distinct, upper", adverse)
    favorable = node(list(map(Q, ['-1','1','1','1','-1','-1','-1'])))
    if not favorable['t'] > 0:
        raise ArithmeticError("unexpected sign")
    report("coincident, favorable", favorable)
