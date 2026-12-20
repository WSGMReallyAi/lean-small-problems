"""Exact linear weights for common quartic and sextic responses.

Use SymPy integers/rationals for exact inputs. The output is a linear
combination of reference coefficients; no spacetime PDE is solved here.
"""
from sympy import Matrix, Rational, diag, simplify


def invariants(charges, rows):
    """Return (b, q, third star, third path) in notes/rotation-forest.md."""
    A = Matrix(rows)
    Q = Matrix(charges)
    if Q.cols != 1 or Q.rows != A.rows or A.cols == 0:
        raise ValueError("每个电荷对应一个耦合行，至少需要一个标量方向")
    e = Q.dot(Q)
    if e.is_zero:
        raise ValueError("总电荷平方必须大于零")
    p = Q.applyfunc(lambda x: x**2 / e)
    mu = A.T * p
    c = A * mu
    v = A.T * diag(*p) * c
    return (mu.dot(mu), p.dot(c.applyfunc(lambda x: x**2)),
            p.dot(c.applyfunc(lambda x: x**3)), v.dot(v))


def weights(charges, rows):
    """Use reference models in the order of section 9, with same e, h, J."""
    b, q, star, path = invariants(charges, rows)
    quartic = Matrix([[2*b**2-q, q-b**2]])
    sextic = Matrix([[b**3, b*q, star, path]]) * REFERENCE.inv()
    return quartic.applyfunc(simplify), sextic.applyfunc(simplify)


REFERENCE = Matrix([[1, 1, 1, 1], [1, 2, 4, 4], [1, 3, 5, 9], [1, 2, 4, 5]])


if __name__ == "__main__":
    from sympy import symbols
    b, q, t, v = symbols("b q t v")
    assert REFERENCE.det() == -2
    target = Matrix([[b**3, b*q, t, v]])
    assert (target * REFERENCE.inv() * REFERENCE - target).applyfunc(simplify).is_zero_matrix
    assert Matrix([[2*b**2-q, q-b**2]]) * Matrix([[1, 1], [1, 2]]) == Matrix([[b**2, q]])
    # Same rotating three-charge example as in the first- and second-order notes.
    Q = [1, -1, 2]
    A = [[1, 2], [0, -1], [1, 0]]
    w4, w6 = weights(Q, A)
    assert invariants(Q, A)[0] == Rational(26, 36)
    print("四阶基准权重", w4)
    print("六阶基准权重", w6)
