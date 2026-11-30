# 外部探索（非 Lean 证明）：k=6 的四个比值情形。
# (1) 直接搜索 P(m) = rho * P(n)（rho = c(m)/c(n)），n <= N；
# (2) 搜索三次曲线 b*F(S) = a*F(T)（F(s)=(s+6)(s+10)(s+12)）在 0 <= T <= TMAX 的整点（不要求 S,T 形如 x^2+7x）。
import sys
from math import lcm, prod
from fractions import Fraction
N=int(sys.argv[1]); TMAX=int(sys.argv[2])
P=lambda x: prod(range(x+1,x+7))
c=lambda x: P(x)//lcm(*range(x+1,x+7))
cm={r:c(r) for r in range(60)}
def iroot6(v):
    m=int(round(v**(1/6)))
    while m**6>v: m-=1
    while (m+1)**6<=v: m+=1
    return m
hits=[]
for n in range(N+1):
    cn=cm[n%60]; Pn=P(n)
    for cmv in (12,24,60,120):
        if cmv<=cn: continue
        tgt=Pn*cmv//cn
        if (Pn*cmv)%cn: continue
        m0=iroot6(tgt)-3
        for m in range(max(m0-2,0),m0+3):
            if P(m)==tgt and cm[m%60]==cmv: hits.append((n,m,Fraction(cmv,cn)))
print("(m,n) coincidences with n<=%d:"%N, hits)
F=lambda s:(s+6)*(s+10)*(s+12)
for a,b in [(2,1),(5,2),(5,1),(10,1)]:
    pts=[]
    for T in range(0,TMAX+1):
        rhs=a*F(T)
        if rhs%b: continue
        rhs//=b
        s=int(round(rhs**(1/3)))-9
        lo=max(s-3,T)
        for S in range(lo,s+4):
            if F(S)==rhs: pts.append((S,T))
    print("curve %d/%d: integer points with 0<=T<=%d:"%(a,b,TMAX), pts)
