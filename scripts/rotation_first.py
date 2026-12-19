"""Exact sign of one fixed trial form in notes/rotation-first.md.

Run with Python 3 and SymPy. All polynomial arithmetic is over QQ.
The printed triples (a,b,c) stand for (a+b*sqrt(11))/c.
"""
from math import lcm
from sympy.polys import ring, QQ

_, x, y = ring("x,y", QQ)
a = QQ(4, 5)
S = 1-y**2
d = 1-2*x+QQ(89, 100)*x**2
K = 1+a*a*x*x
z = a*x*y
V = 1+z*z
D = K*K-a*a*x*x*d*S
W = a*x**3*(2-x/4)
r = QQ(4, 3)*x


def profile(coeff):
    """Coefficients in the order specified by the four angular rows."""
    def row(values):
        return sum(QQ(c, 1000)*r**i for i, c in enumerate(values))
    return r*(row(coeff[0]) + y**2*row(coeff[1]) +
              y**4*row(coeff[2]) + y**6*row(coeff[3]))


U = profile([[1000,2144,-18297,18327,-11016,6025,-1818],
             [-224,-5565,71277,-60009,16827], [1517,-872,-17159,2866], [-1345,4526]])
F = y*profile([[116,11208,21200,-57463,37726,-4805,-1975],
               [24,3474,-21499,18458,-5208], [-335,1464,639,159], [0,-328]])
G = profile([[2833,3967,1665,-14191,7322,3121,-2175],
             [641,-5897,16476,-8305,309], [-387,2195,-6000,1634], [0,670]])

u, f, g = V*D*U, D**2*S*F, D**2*S*G
fx, fy = f.diff(x).exquo(D), f.diff(y).exquo(D)
gx, gy = g.diff(x).exquo(D), g.diff(y).exquo(D)
grad = d*u.diff(x)**2+S*u.diff(y).exquo(x)**2
electric = V*D*(d*x*x*(fx**2+gx**2).exquo(S)+fy**2+gy**2)
twist = -2*S*D*G*((W.diff(x)*D-W*D.diff(x))*fy+W*D.diff(y)*fx)
mixed = 4*U*D*(K*((1-z*z)*fy+2*z*gy)+a*d*x*x*(2*z*fx-(1-z*z)*gx))
mass = 2*U*u*(K*K+a*a*x*x*d*S)


def integral(poly):
    """Moment in y followed by a primitive in x at X=(100-10√11)/89."""
    primitive = {}
    for (i, j), c in poly.items():
        if j % 2 == 0:
            primitive[i+1] = primitive.get(i+1, QQ(0)) + 2*c/((i+1)*(j+1))
    A = B = QQ(0)
    for i in reversed(range(max(primitive)+1)):
        A, B = (100*A-110*B)/89+primitive.get(i, QQ(0)), (100*B-10*A)/89
    return A, B


def triple(pair):
    A, B = pair
    n = lcm(int(A.denominator), int(B.denominator))
    return int(A*n), int(B*n), n


def positive(pair):
    a0, b0, _ = triple(pair)
    if b0 >= 0:
        return a0 > 0 or 11*b0*b0 > a0*a0
    return a0 > 0 and a0*a0 > 11*b0*b0


E = integral(grad)
B = integral(electric+twist+mixed+mass)
amp = QQ(627, 200)**2
neg = tuple(-e-amp*b for e, b in zip(E, B))
print("E", triple(E))
print("B", triple(B))
print("-H", triple(neg))
if not positive(E) or not positive(neg):
    raise ArithmeticError("The trial does not prove the stated strict upper bound.")
print("Verified E > 0 and H(627/100) < 0")
