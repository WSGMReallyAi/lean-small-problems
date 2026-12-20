module
public import LeanSmallProblems.BlackHoles.RotationAxisBarrier

/-! # A second logarithm for a critical row -/
@[expose] public section
noncomputable section
namespace RotationTwistCritical

/-- U = u - xy removes one of the two mixed terms. -/
theorem shift (x y p q z a b u : ℝ) :
    (a + b) ^ 2 * u + 2 * u * (p ^ 2 + q ^ 2 + 2 * z ^ 2) +
    2 * (a * x * q - b * y * p + z * (x * p + y * q)) -
    y * (x * (a ^ 2 + 4 * p ^ 2 - 2 * q ^ 2 + 2 * z ^ 2) + 2 * z * q) -
    x * (y * (b ^ 2 + 4 * q ^ 2 - 2 * p ^ 2 + 2 * z ^ 2) - 2 * z * p) -
    2 * (p - x * a) * (q - y * b) =
    ((a + b) ^ 2 + 2 * (p ^ 2 + q ^ 2 + 2 * z ^ 2)) * (u - x * y) +
      4 * x * a * q + 4 * z * x * p - 2 * p * q := by ring

def normRow (x u : ℝ) := 1 + 4 * x ^ 2 + 4 * u ^ 2

def first (x u p q z a b : ℝ) :=
  8 * (x * (p - x * a) + u * (z - 2 * x * q - (a + b) * u))

def second (x u p q z a b : ℝ) :=
  8 * ((p - x * a) ^ 2 +
    x * (x * (a ^ 2 + 4 * p ^ 2 - 2 * q ^ 2 + 2 * z ^ 2) + 2 * z * q) +
    (z - 2 * x * q - (a + b) * u) ^ 2 +
    u * (((a + b) ^ 2 + 2 * (p ^ 2 + q ^ 2 + 2 * z ^ 2)) * u +
      4 * x * a * q + 4 * z * x * p - 2 * p * q))

def v₁ (x u p z : ℝ) := 2 * x * p + 2 * u * z
def v₂ (x u p q a : ℝ) := p - 2 * x * a - 2 * u * q
def v₃ (x u q z a b : ℝ) := -z + 2 * x * q + 2 * u * (a + b)

theorem gradient (x u p q z a b : ℝ) :
    first x u p q z a b =
      2 * (v₁ x u p z + 2 * x * v₂ x u p q a - 2 * u * v₃ x u q z a b) := by
  unfold first v₁ v₂ v₃
  ring

theorem laplace (x u p q z a b : ℝ) :
    second x u p q z a b =
    4 * (p ^ 2 + z ^ 2) * normRow x u +
    4 * (v₁ x u p z ^ 2 + v₂ x u p q a ^ 2 + v₃ x u q z a b ^ 2) := by
  unfold second normRow v₁ v₂ v₃
  ring

theorem area (x u l m n : ℝ) :
    (l + 2 * x * m - 2 * u * n) ^ 2 ≤ normRow x u * (l ^ 2 + m ^ 2 + n ^ 2) := by
  unfold normRow
  linarith [sq_nonneg (m - 2 * x * l), sq_nonneg (n + 2 * u * l),
    sq_nonneg (2 * x * n + 2 * u * m)]

theorem critical (x u p q z a b : ℝ) :
    4 * (p ^ 2 + z ^ 2) ≤ second x u p q z a b / normRow x u -
      (first x u p q z a b / normRow x u) ^ 2 := by
  have hn : 0 < normRow x u := by unfold normRow; positivity
  rw [laplace, gradient]
  field_simp
  linarith [area x u (v₁ x u p z) (v₂ x u p q a) (v₃ x u q z a b)]

/-- The polynomial identity remains valid with independent scaled slopes
X = x*a and T = u*(a+b), even at the boundary of the normalized jet space. -/
theorem extended (x u p q z X T : ℝ) :
    8 * ((p - X) ^ 2 + X ^ 2 + x ^ 2 * (4 * p ^ 2 - 2 * q ^ 2 + 2 * z ^ 2) +
      2 * x * z * q + (z - 2 * x * q - T) ^ 2 + T ^ 2 +
      2 * u ^ 2 * (p ^ 2 + q ^ 2 + 2 * z ^ 2) +
      u * (4 * X * q + 4 * z * x * p - 2 * p * q)) =
    4 * (p ^ 2 + z ^ 2) * normRow x u +
    4 * ((2 * x * p + 2 * u * z) ^ 2 + (p - 2 * X - 2 * u * q) ^ 2 +
      (-z + 2 * x * q + 2 * T) ^ 2) := by
  unfold normRow
  ring

end RotationTwistCritical
