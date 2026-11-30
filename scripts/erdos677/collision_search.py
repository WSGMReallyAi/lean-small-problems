# 外部探索脚本（非 Lean 证明）：对 k ≤ K、n,m ≤ N 枚举 M(n,k) 的碰撞。用法：python3 collision_search.py K N
# 搜索 M(m,k)=M(n,k), m>=n+k 的碰撞
from math import lcm, factorial
import sys
K=int(sys.argv[1]); N=int(sys.argv[2])
for k in range(1,K+1):
    d={}
    vals=[]
    for n in range(N+1):
        v=lcm(*range(n+1,n+k+1))
        if v in d:
            for n0 in d[v]:
                print("collision k=%d n=%d m=%d gap=%d"%(k,n0,n,n-n0))
            d[v].append(n)
        else: d[v]=[n]
print("done")
