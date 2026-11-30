# 外部探索脚本（非 Lean 证明）：在 k ≤ K、n ≤ N 内，利用 (m+1)…(m+k) ≤ (k-1)!·M(n,k) 的上界
# 枚举所有可能的 m，检查 M(m,k) = M(n,k) 是否发生。用法：python3 bounded_search.py K N
from math import lcm, factorial, prod
import sys
K=int(sys.argv[1]); N=int(sys.argv[2])
tot=0; bad=0
for k in range(1,K+1):
  for n in range(N+1):
    L=lcm(*range(n+1,n+k+1)); B=factorial(k-1)*L
    m=n+k
    while prod(range(m+1,m+k+1))<=B:
      tot+=1
      if lcm(*range(m+1,m+k+1))==L: bad+=1; print("COUNTER",k,n,m)
      m+=1
print(K,N,"iterations",tot,"bad",bad)
