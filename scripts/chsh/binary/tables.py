"""Generate the rational n=4,5 witnesses of the binary-menu note.

Each row is an input. Within it, contexts are ordered by partner input,
and each list of [plus, minus] pairs runs through observer answers.
Only Python's standard library is needed.
"""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys

from verify import check, pattern


def signed_step(events, local):
    """Return the entries of U in the local symbol order."""
    p = [F(-1,16), F(-1,16), F(1,8)] if 0 in events[-1] else [F(0)]*len(events)
    if local is None:
        return [[x/2, x/2] for x in p]
    sig = [event[local] for event in events]
    if 0 in sig:
        return [[F(7,16), F(-1,2)], [F(-1,2), F(7,16)], [F(1,16), F(1,16)]]
    cap = (1-sum(x for s,x in zip(sig,p) if s < 0))/2
    step = []
    for s,x in zip(sig,p):
        r = (cap if s>0 else 1-cap)/sig.count(s)
        step.append([r, x-r] if s>0 else [x-r, r])
    return step


def assemble(n, out):
    check(n)
    cert = json.loads(Path(__file__).with_name(f'final{n}.json').read_text())
    z = 2**n
    c = 2*n + 4*z*(1+2*n)*(1+8*n)
    radius = F(1, 12*z*c*c)
    gap = F(0)
    cost = 0
    rows = []
    for seq, lam in cert:
        r, w, events, factor = pattern(seq)
        ids = [abs(i)-1 for i in r]
        q = [[[F(0), F(0)] for event in events] for _ in range(n)]
        for beta in product([1,-1],repeat=n):
            local = [beta[abs(i)-1]*(1 if i>0 else -1) for i in r]
            scores = [sum(v for v,s,b in zip(w,ev,local) if s==0 or s==b)
                      for ev in events]
            count = scores.count(max(scores))
            for a,val in enumerate(scores):
                if val == max(scores):
                    for j in range(n):
                        q[j][a][int(beta[j]<0)] += F(1,z*count)
        table = []
        for j in range(n):
            k = ids.index(j) if j in ids else None
            u = signed_step(events,k)
            if k is not None and r[k]<0:
                u = [pair[::-1] for pair in u]
            p = [[y+radius*x for x,y in zip(ua,qa)] for ua,qa in zip(u,q[j])]
            assert min(sum(p,[])) >= 0 and sum(sum(p,[])) == 1
            assert all(sum(v)==F(1,2) for v in zip(*p))
            if j:
                assert list(map(sum,p)) == list(map(sum,table[0]))
            dist = radius*sum(map(abs,sum(u,[])))/2
            if k is None:
                assert dist < radius
            else:
                assert dist == radius
                multiplier = lam*factor*w[k]
                cost += multiplier
                for a,ev in enumerate(events):
                    for b in range(2):
                        wins = ev[k]==0 or ev[k]*r[k]*(1-2*b)>0
                        assert (u[a][b]>0)==wins and u[a][b]!=0
                        if wins:
                            gap += multiplier*(p[a][b]-q[j][a][b])
            table.append(p)
        rows.append({'row':seq, 'P':table, 'Q':q})
    assert gap == radius*cost
    result={'partner_inputs':n, 'partner_sign_order':[1,-1], 'D':radius,
            'total_score_weight':cost, 'rows':rows}
    (out/f'table{n}.json').write_text(json.dumps(result,default=str)+'\n')
    print(f'n={n} exact TV={radius}; score gap / weight={gap/cost}')


if __name__=='__main__':
    target=Path(sys.argv[1] if len(sys.argv)>1 else '.')
    target.mkdir(parents=True,exist_ok=True)
    assemble(4,target)
    assemble(5,target)
