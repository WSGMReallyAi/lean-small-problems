# 数值核对 arXiv:2611.22795 Theorem 1.1：对奇的无平方因子 m < 80、素数 p < 260（p ∤ m），
# 直接计算 Φ_{mp} 的系数，检查最大间隙、长度为 φ(m) 的间隙位置与个数、端点系数。
# 只作 sanity check（外部计算），不是证明；证明见 LeanSmallProblems/CyclotomicGap.lean。
from functools import lru_cache
from math import gcd
def polydiv(a,b):  # exact division, integer coeffs, b monic-ish (leading ±1)
    a=a[:]; q=[0]*(len(a)-len(b)+1)
    for i in range(len(q)-1,-1,-1):
        c=a[i+len(b)-1]//b[-1]; q[i]=c
        for j,bj in enumerate(b): a[i+j]-=c*bj
    assert all(x==0 for x in a[:len(b)-1]); return q
@lru_cache(None)
def cyc(n):
    p=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0: p=polydiv(p,list(cyc(d)))
    return tuple(p)
def phi(n): return sum(1 for k in range(1,n+1) if gcd(k,n)==1)
def isprime(n): return n>1 and all(n%k for k in range(2,int(n**.5)+1))
def sqfree(n): return all(n%(k*k) for k in range(2,int(n**.5)+1))
bad=0; cnt=0
for m in range(3,80,2):
    if not sqfree(m): continue
    d=phi(m)
    for p in range(2,260):
        if not isprime(p) or m%p==0: continue
        F=cyc(m*p); D=d*(p-1); assert len(F)-1==D
        S=[k for k,c in enumerate(F) if c!=0]
        gaps=[(S[i],S[i+1]) for i in range(len(S)-1)]
        g=max(b-a for a,b in gaps)
        assert g<=d
        mx={(a,b) for a,b in gaps if b-a==d}
        Q=p//m
        exp={(j*m-d,j*m) for j in range(1,Q+1)}|{(D-j*m,D-j*m+d) for j in range(1,Q+1)}
        ok = mx==exp and len(mx)==2*Q and (g<d if p<m else g==d)
        for j in range(1,Q+1):
            ok &= F[j*m-d]==-1 and F[j*m]==1 and F[D-j*m]==1 and F[D-j*m+d]==-1
        cnt+=1
        if not ok: bad+=1; print("MISMATCH",m,p)
print("checked",cnt,"pairs (m odd squarefree <80, p<260), mismatches:",bad)
print("Phi_255 max gaps:",sorted({(a,b) for a,b in [(S[i],S[i+1]) for S in [[k for k,c in enumerate(cyc(255)) if c]] for i in range(len(S)-1)] if b-a==8}))
