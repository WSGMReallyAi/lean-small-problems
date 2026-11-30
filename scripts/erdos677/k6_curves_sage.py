# 外部探索（非 Lean 证明，需 SageMath / passagemath）：k=6 四个比值 a/b 的三次曲线 b·F(S) = a·F(T)
# （F(s)=(s+6)(s+10)(s+12)，S=m²+7m，T=n²+7n）的 Weierstrass 极小模型、导子、秩、挠群。
from sage.all__sagemath_schemes import *
from sage.all__sagemath_symbolics import *
R = PolynomialRing(QQ, 'S,T,Z'); S,T,Z = R.gens()
F = lambda s: (s+6*Z)*(s+10*Z)*(s+12*Z)
for (a,b) in [(2,1),(5,2),(5,1),(10,1)]:
    G = b*F(S) - a*F(T)
    phi = EllipticCurve_from_cubic(G, [-6,-6,1], morphism=True)
    E = phi.codomain()
    Em = E.minimal_model()
    print("ratio %d/%d:"%(a,b), Em.ainvs(), "conductor", Em.conductor(), "rank", Em.rank(), "torsion", Em.torsion_order())
