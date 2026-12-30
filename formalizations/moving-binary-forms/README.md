# Moving binary forms: fixed degree (Lean)

A standalone formal theorem derived from the **actual bounded-degree
arithmetic Jacobian estimate** of OpenAI Math. The derivation is fully
kernel-checked, including the arithmetic and geometric passage from the
Jacobian estimate to a uniform inequality for moving polynomials.

## Main theorem

`OAI.NumberTheory.Vojta.Geometry.uniform_moving_polynomial`,
in [MovingPolynomial.lean](MovingPolynomial.lean), proves:

For every **fixed positive integer** d and every real η>0 there is a real
constant C = C(d,η) such that, for every separable integer polynomial
f of degree d and every rational point M/N (in reduced form, N>0)
with f(M/N) ≠ 0, if B≥1 bounds the absolute values of **all** integer
coefficients, then

```
(d−1−η) log max(|M|,N)
  ≤ log rad |N^(d+1) f(M/N)| + C (1+log B).
```

The integer value `MovingPolynomialPoint.value` is constructed by a
finite sum; `value_cast` proves precisely the displayed identity.
The rational height is the logarithm of the maximum of the numerator
absolute value and denominator. Separability is the no-repeated-roots
assumption over ℚ. The constant is existential, not a computed or
optimized explicit constant. The degree is fixed before C is chosen:
this is **not** a bound with one constant for arbitrary varying degrees.

## Further verified interfaces

* `erdos677_boundedDegreeJacobianBound` in [JacobianStandalone.lean](JacobianStandalone.lean):
  assembles OpenAI's bound unconditionally from the upstream theorems.
* `uniform_moving_root`, `uniform_integral_root_data`: reusable
  uniform inequalities for arbitrary families of number fields and
  integral roots, with the precisely stated size/support hypotheses.
* `discr_bound_of_integral_generators`: quantitative field discriminant
  estimate from integral generators of small height.
* `uniform_moving_linear_cubic`: specialized moving cubic theorem, with
  three distinct rational linear factors.
* `uniform_integer_price`: one exponent e for all separable integer
  polynomials of degrees 3 or 4 at nonzero integer evaluations;
  |z|^(4d−5) ≤ H^e rad(|f(z)|)^4.
* `uniform_factor_price`: exactly the further specializations to three
  distinct linear factors and two distinct individually separable
  quadratic factors, using the product of their coefficient costs
  (1 + sum of absolute coefficients), discriminants, and cross
  resultant condition. Its e is uniform across both families.

The log→power conversion, root enumeration, finite-degree bound,
integrality, actual splitting fields, coefficient/point heights, prime
support and discriminant estimate are all proved, not declared as
additional assumptions. See `modules.txt` for the build order.
The underlying arithmetic Jacobian proof is upstream; this package
credits OpenAI Math and its upstream contributors. The new bridge is
a formalization of the moving-form consequence and makes no claim to
have solved an unrelated open problem such as Erdős #677.

## Reproduce independently

From this directory, using the pinned toolchain:

```bash
elan toolchain install leanprover/lean4:v4.34.1
bash verify.sh
# Optional explicit new build directory:
bash verify.sh /path/to/new-build
```

See the [common verification instructions](../openai-common/README.md).
This package does not depend on the separate ABC interface project,
nor on the parent repository’s research files. The verified upstream
and custom proof dependency graph contains no `sorryAx` or new
number-theory axioms. The standard kernel axiom whitelist is
`propext, Classical.choice, Quot.sound`.
