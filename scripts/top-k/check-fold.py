"""Fixed exact tests for the reconstruction and the two local examples."""
from collections import Counter
from fractions import Fraction as Q
from fold import envelope, evaluate, restore

half = Q(1, 2)
rows = [[2, 1, 0, 3]] * 4 + [[2, 1, 3, 0], [0, 1, 3, 2]]
u = [1, 0, 1, 1, 1, 1]
x = [1, 0, half, half, 1, 1]
y = [1, 0, half, 1, 1, 1]
d, z = evaluate(rows, x)
assert d == [half]*5 + [1]
assert envelope(rows, u, d) == y
for v, cost in [(x, Q(19, 7)), (y, Q(27, 7))]:
    dv, zv = evaluate(rows, v)
    assert dv == d and max(r[0] for r in zv) == 1
    assert 1 + 2 * sum(r[0] for r in zv) / sum(d) == cost
    assert restore(rows, [0]*6, u, d, zv) == v
assert restore(rows, [0]*6, u, [0]*6, z) is None
assert envelope([[]], [2, 3], [0]) == [2, 3]
assert envelope([[0, 1, 2]], [1, 1, 0], [half]) == [half, half, 0]
assert envelope([[0, 1], [1, 2]], [1, 1, 0], [0, 0]) == [0, 0, 0]
assert restore([[0, 1, 2]], [0]*3, [1]*3, [1], [[0]*3]) == [1, 1, 0]
print("Same drops and M, different distortions: 19/7 and 27/7. Restoration OK.")


def check(names, target, delta, mass, x, receipt):
    """receipt[i] lists fractions of the whole population, by ticket label."""
    assert sum(mass.values()) == 1 and min(mass.values()) >= 0
    def ahead(r, a, b):
        return a in r and (b not in r or r.index(a) < r.index(b))
    h = {a: sum(p for r, p in mass.items() if ahead(r, a, target[a])) for a in names}
    low = {a for a in names if h[a] <= Q(1, 6)}
    middle = {target[a] for a in low} - low
    level = {a: 0 if a in low else 1 if a in middle else 2 for a in names}
    supply, used = Counter(), Counter()
    D = Z = U = B = t = M = 0
    for r, p in mass.items():
        assert len(r) == len(set(r)) == len(names)-2
        z = {a: min(x[b] for b in names if b == a or ahead(r, a, b)) for a in names}
        drop = max(x[a]-z[a] for a in names)
        D += p*drop
        Z += p*z['w']
        supply[r[0]] += p
        paid = receipt[r]
        assert sum(paid.values()) == p and min(paid.values()) >= 0
        used.update(paid)
        if 'w' in r:
            t += p
            M = max(M, z['w'])
            assert all(a == 'w' or ahead(r, 'w', a) for a in paid)
        else:
            U += p*drop
            b, = set(names)-set(r)-{'w'}
            sign = (level[b] > level['w']) - (level[b] < level['w'])
            available = (half+sign*delta)*p
            B += available
            assert set(paid) <= {'w', b} and paid.get(b, 0) <= available
    assert supply == used and x['w'] == 1 and x[target['w']] == 0
    assert Z > Q(4, 3)*D
    return t, h['w'], 1-M, U, D, Z, B, level


def donor(delta):
    names = 'wcefg'
    mass = dict(zip(['wce', 'cwe', 'fcw', 'efg'], [Q(a,65) for a in (10,26,3,26)]))
    pay = {'wce':{'c':10}, 'cwe':{'e':23,'f':3}, 'fcw':{'e':3}, 'efg':{'w':10,'c':16}}
    ans = check(names, dict(zip(names, 'cwwww')), delta, mass,
                {a:int(a!='c') for a in names},
                {r:{a:Q(t,65) for a,t in v.items()} for r,v in pay.items()})
    assert ans[:6] == (Q(3,5), Q(2,13), 0, Q(2,5), Q(3,5), Q(11,13))
    assert ans[7]['w'] == 0 and ans[7]['c'] == 1


def top(delta):
    e = (Q(3,26)-delta)/20
    t, q = half+e, Q(1,6)-2*e
    m = 1-t
    B = m/2-delta*q
    h = m-B
    r = m-q-2*B/3
    b, d = (half-delta)*q, r/2
    v = (t-h)/2
    mass = dict(wcbde=h-2*e, wcbdf=2*e, ecwgb=v, gcweb=v,
                bdegf=b, dbegf=d, cdegf=q, cbegf=r)
    pay = dict(wcbde={'c':h-2*e}, wcbdf={'c':2*e}, ecwgb={'g':v}, gcweb={'e':v},
               bdegf={'w':b/2,'c':b/2}, dbegf={'w':d/2,'c':d/2},
               cdegf={'w':q-b,'b':b}, cbegf={'w':d,'d':d})
    names = 'wcbdegf'
    ans = check(names, dict(zip(names, 'cwwwwwb')), delta, mass,
                dict(zip(names, [1,0]+[half]*5)), pay)
    assert ans[:7] == (t,h,half,B/3,(3-B)/6,(1+B)/2,B)
    assert ans[7] == dict(w=2,c=2,b=1,d=2,e=2,g=2,f=0)


donor(Q(3,26))
top(Q(1,20))
print("Exact ticket balances at delta=3/26 (donor) and 1/20 (top).")
