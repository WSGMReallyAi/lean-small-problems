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
def mobius(n):
    r, k = 1, 2
    while k * k <= n:
        if n % k == 0:
            n //= k
            if n % k == 0: return 0
            r = -r
        k += 1
    return -r if n > 1 else r
@lru_cache(None)
def cyc(n):
    # Φ_n = ∏_{d | n} (x^d - 1)^{μ(n/d)}：先乘所有 μ = 1 的因子，再逐个除以 μ = -1 的因子
    # （乘、除 x^d - 1 都是线性时间）
    divs = [d for d in range(1, n + 1) if n % d == 0]
    num = [1]
    for d in divs:
        if mobius(n // d) == 1:
            new = [0] * (len(num) + d)
            for i, c in enumerate(num):
                new[i + d] += c; new[i] -= c
            num = new
    for d in divs:
        if mobius(n // d) == -1:
            # num = (x^d - 1) q  ⇒  q_i = q_{i-d} - num_i（从低次往高次解）
            q = [0] * (len(num) - d)
            for i in range(len(q)):
                q[i] = (q[i - d] if i >= d else 0) - num[i]
            num = q
    if num[-1] < 0: num = [-c for c in num]  # n = 1 时符号
    return tuple(num)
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

# Corollary 1.2：m 为奇数但有平方因子，阈值换成 s = rad(m)
def rad(n):
    r, k = 1, 2
    while k * k <= n:
        if n % k == 0:
            r *= k
            while n % k == 0: n //= k
        k += 1
    return r * (n if n > 1 else 1)
bad2 = 0; cnt2 = 0
for m in range(9, 130, 2):
    if sqfree(m): continue
    d = phi(m); s = rad(m)
    for p in range(2, 200):
        if not isprime(p) or m % p == 0: continue
        F = cyc(m * p); D = d * (p - 1)
        S = [k for k, c in enumerate(F) if c != 0]
        gaps = [(S[i], S[i + 1]) for i in range(len(S) - 1)]
        g = max(b - a for a, b in gaps)
        Q = p // s
        mx = {(a, b) for a, b in gaps if b - a == d}
        exp = {(j*m-d, j*m) for j in range(1, Q+1)} | {(D-j*m, D-j*m+d) for j in range(1, Q+1)}
        ok = g <= d and ((g == d) == (p > s)) and mx == exp and len(mx) == 2 * Q
        for j in range(1, Q + 1):
            ok &= F[j*m-d] == -1 and F[j*m] == 1 and F[D-j*m] == 1 and F[D-j*m+d] == -1
        cnt2 += 1
        if not ok: bad2 += 1; print("MISMATCH (Cor 1.2)", m, p)
print("Cor 1.2: checked", cnt2, "pairs (m odd non-squarefree < 130, p < 200), mismatches:", bad2)

# §4 Theorem 4.1：m 为偶数，r = m 的不同奇素因子之积，h = m/(2r)，L = m/2
def gaps_of(F):
    S = [k for k, c in enumerate(F) if c != 0]
    return [(S[i], S[i + 1]) for i in range(len(S) - 1)]
bad3 = 0; cnt3 = 0
for m in range(2, 130, 2):
    d = phi(m); r = rad(m) // 2; h = m // (2 * r); L = m // 2
    for p in range(3, 200):
        if not isprime(p) or m % p == 0: continue
        F = cyc(m * p); D = d * (p - 1); G = gaps_of(F)
        g = max(b - a for a, b in G)
        gr = max(b - a for a, b in gaps_of(cyc(r * p)))
        ok = g == h * gr and g <= d and ((g == d) == (p > r))
        if r > 1:
            Q = p // r
            mx = {(a, b) for a, b in G if b - a == d}
            exp = {(j*L-d, j*L) for j in range(1, Q+1)} | {(D-j*L, D-j*L+d) for j in range(1, Q+1)}
            ok &= mx == exp and len(mx) == 2 * Q
            for j in range(1, Q + 1):
                ok &= (F[j*L-d] == (-1)**(j+1) and F[j*L] == (-1)**j
                       and F[D-j*L] == (-1)**j and F[D-j*L+d] == (-1)**(j+1))
        else:
            ok &= d == L and set(G) == {(k*h, (k+1)*h) for k in range(p - 1)}
            ok &= all(F[k*h] == (-1)**k for k in range(p))
        cnt3 += 1
        if not ok: bad3 += 1; print("MISMATCH (Thm 4.1)", m, p)
print("Thm 4.1: checked", cnt3, "pairs (m even < 130, p < 200), mismatches:", bad3)
F = cyc(30 * 17); print("m=30,p=17 max gaps:", sorted((a, b, F[a], F[b]) for a, b in gaps_of(F) if b - a == 8))
F = cyc(60 * 17); print("m=60,p=17 max gaps:", sorted((a, b, F[a], F[b]) for a, b in gaps_of(F) if b - a == 16))

# §5：块 G_i = U(x) P_i(x^p) mod (x^m - 1)，U = (1 - x^m)/Φ_m
def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r
def blocks(m, p):
    Phi = list(cyc(m)); d = len(Phi) - 1
    U = polydiv([1] + [0] * (m - 1) + [-1], Phi)  # (1 - x^m) / Φ_m
    G = []
    for i in range(d):
        Pxp = [0] * (p * i + 1)
        for j in range(i + 1): Pxp[p * j] = Phi[j]
        W = polymul(U, Pxp); g = [0] * m
        for k, c in enumerate(W): g[k % m] += c
        G.append(g)
    return d, G
def windows(g, ell):  # 起点 t（0 ≤ t < m），使 g[t], …, g[t+ell-1]（循环）全为零
    m = len(g)
    return {t for t in range(m) if all(g[(t + u) % m] == 0 for u in range(ell))}
bad5 = 0; cnt5 = 0
for m in range(3, 70):
    for p in range(2, 60):
        if not isprime(p) or m % p == 0: continue
        if m % 2 == 1 and not sqfree(m): continue
        d, G = blocks(m, p); F = cyc(m * p); D = d * (p - 1)
        ok = True
        # (5.1)
        for t in range(D + 1):
            for w in range(t, min(t + d - 1, D) + 1):
                ok &= F[t] == G[w // p][t % m] if w // p < d else True
        for i in range(d):
            ok &= not windows(G[i], d)
        if m % 2 == 1:
            exp = {0: {(m - d + 1) % m}, d - 1: {(m - d + 1 + d * p) % m}}
            for i in range(d):
                ok &= windows(G[i], d - 1) == exp.get(i, set())
        elif m > 2:
            r = rad(m) // 2; h = m // (2 * r); L = m // 2
            for i in range(d):
                W = windows(G[i], d - 1); e = set()
                if i < h: e |= {(m - d + 1) % m, (m - d + 1 + L) % m}
                if i >= d - h: e |= {(m - d + 1 + d * p) % m, (m - d + 1 + d * p + L) % m}
                ok &= W == e
        cnt5 += 1
        if not ok: bad5 += 1; print("MISMATCH (§5)", m, p)
print("§5: checked", cnt5, "pairs (m < 70, p < 60; odd m squarefree), mismatches:", bad5)
