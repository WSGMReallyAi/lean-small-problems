module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Pairing an arbitrary Maxwell block and testing its transverse energy -/
@[expose] public section
noncomputable section
namespace RotationSplitEnergy

/-- At the symmetric background, sums of squares and all old sources agree. -/
theorem pair (a x y : ℝ) :
    ((x + y) ^ 2 + (x - y) ^ 2) / 2 = x ^ 2 + y ^ 2 ∧
    (a * (x + y) ^ 2 - a * (x - y) ^ 2) / 2 = 2 * a * x * y := by
  constructor <;> ring

/-- One component, averaged over the two copies. The same formula applies
to the magnetic block with the opposite sign in the exponential. -/
theorem exact_cost (c b x d : ℝ) :
    ((c + b) * (x + d) ^ 2 + (c - b) * (x - d) ^ 2) / 2 - x ^ 2 =
    c * d ^ 2 + 2 * b * x * d + (c - 1) * x ^ 2 := by ring

theorem exact_min (c b x d : ℝ) (hc : 0 < c) (hb : c ^ 2 - b ^ 2 = 1) :
    c * d ^ 2 + 2 * b * x * d + (c - 1) * x ^ 2 =
    c * (d + b * x / c) ^ 2 + (1 / c - 1) * x ^ 2 := by
  field_simp
  linear_combination x ^ 2 * hb

theorem reciprocal (v l m : ℝ) :
    (1 + l * v + m * v ^ 2) * (1 - l * v + (l ^ 2 - m) * v ^ 2) =
    1 + v ^ 3 * (l ^ 3 - 2 * l * m + v * m * (l ^ 2 - m)) := by ring

/-- Components of E perpendicular to the oscillation and components of B
parallel to it can be varied. The remaining terms give the local obstruction. -/
def cost (l m u e f b c x y : ℝ) :=
  x ^ 2 + y ^ 2 - 2 * l * u * (f * x - b * y) +
    u ^ 2 * ((l ^ 2 - m) * (e ^ 2 + f ^ 2) + m * (b ^ 2 + c ^ 2))

def defect (l m e f b c : ℝ) :=
  l ^ 2 * (e ^ 2 - b ^ 2) + m * (b ^ 2 + c ^ 2 - (e ^ 2 + f ^ 2))

theorem projected (l m u e f b c x y : ℝ) :
    cost l m u e f b c x y = (x - l * u * f) ^ 2 + (y + l * u * b) ^ 2 +
      u ^ 2 * defect l m e f b c := by
  unfold cost defect
  ring

theorem direction_iff (l m e f b c : ℝ) :
    (∀ x y, 0 ≤ cost l m 1 e f b c x y) ↔ 0 ≤ defect l m e f b c := by
  constructor
  · intro h
    specialize h (l * f) (-l * b)
    rw [projected] at h
    linarith
  · intro h x y
    rw [projected]
    positivity

theorem electric {f b c : ℝ} (h : b ^ 2 + c ^ 2 < f ^ 2) :
    defect (-1) (1 / 2) 0 f b c < 0 := by
  unfold defect
  nlinarith [sq_nonneg b]

/-- Twice the defect on the first axis and on the two diagonal directions. -/
def axis (x y b c : ℝ) := x ^ 2 - y ^ 2 - b ^ 2 + c ^ 2
def diag (x y b c : ℝ) := 2 * (x * y - b * c)

theorem axes (x y b c : ℝ) :
    2 * defect (-1) (1/2) x y b c = axis x y b c ∧
    defect (-1) (1/2) (x+y) (x-y) (b+c) (b-c) = diag x y b c := by
  unfold defect axis diag
  constructor <;> ring

theorem invariant (x y b c : ℝ) :
    axis x y b c ^ 2 + diag x y b c ^ 2 =
    (x ^ 2 + y ^ 2 - b ^ 2 - c ^ 2) ^ 2 + 4 * (x * c - y * b) ^ 2 := by
  unfold axis diag
  ring

theorem nonnull {x y b c : ℝ}
    (h : x ^ 2 + y ^ 2 ≠ b ^ 2 + c ^ 2 ∨ x * c ≠ y * b) :
    axis x y b c < 0 ∨ -axis x y b c < 0 ∨
    diag x y b c < 0 ∨ -diag x y b c < 0 := by
  by_contra! hn
  have ha : axis x y b c = 0 := by linarith
  have hd : diag x y b c = 0 := by linarith
  have hi := invariant x y b c
  rw [ha, hd] at hi
  rcases h with h | h
  · have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    nlinarith [sq_nonneg (x * c - y * b)]
  · have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    nlinarith [sq_nonneg (x ^ 2 + y ^ 2 - (b ^ 2 + c ^ 2))]

theorem high_frequency {r e t : ℝ} (he : |e| ≤ t)
    (ht : t < -r / 2) : r / 2 + e < 0 := by
  linarith [le_abs_self e]

theorem strong {a b s : ℝ} (hb : b < 0) (hs : a / (-b) < s ^ 2) :
    a + s ^ 2 * b < 0 := by
  linarith [(div_lt_iff₀ (neg_pos.mpr hb)).mp hs]

end RotationSplitEnergy
