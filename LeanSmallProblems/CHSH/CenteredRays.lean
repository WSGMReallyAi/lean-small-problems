module
public import LeanSmallProblems.CHSH.CenteredTwo

/-! # Active and deterministic rays of the real two-dimensional construction -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
open Axis
namespace Tilt
variable {c : ℝ} (t : Tilt c)

def star (s w : ℝ) := pair ((s - t.b ^ 2) / (t.a * t.b) * √w) (√w)
def pos (p : ℝ) := pair (t.a * √p) (t.b * √p)
def neg (n : ℝ) := pair (t.b * √n) (-t.a * √n)
def up (p : ℝ) := pair (√p) 0
def down (q : ℝ) := pair 0 (√q)

theorem dot_star (s w : ℝ) : ⟪t.plus, t.star s w⟫ = s / t.b * √w := by
  have ha := t.apos
  have hb := t.bpos
  simp only [dot, plus, star, high, low]
  field_simp
  ring

theorem norm_star (s w : ℝ) (hw : 0 ≤ w) :
    (t.star s w true) ^ 2 + (t.star s w false) ^ 2 =
      (s ^ 2 / (1 - c) + (1 - s) ^ 2 / c) * w := by
  have ha := t.apos
  have hb := t.bpos
  simp only [star, high, low, mul_pow, Real.sq_sqrt hw]
  rw [← t.bb]
  simp only [← t.aa]
  field_simp
  linear_combination (t.b ^ 2 - s ^ 2) * w * t.unit

theorem value_star (s w : ℝ) (hw : 0 ≤ w) :
    t.value (t.star s w) = ray c s w := by
  have ha := t.apos
  have hb := t.bpos
  funext i
  cases i
  · exact t.norm_star s w hw
  · simp only [value, point, ray, dot_star, ← t.bb]
    rw [star, low]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hw]
  simp only [value, point, ray, dot_star]
  rw [star, high, ← t.bb]
  simp only [← t.aa]
  field_simp
  rw [Real.sq_sqrt hw]
  ring

theorem dot_pos (p : ℝ) : ⟪t.plus, t.pos p⟫ = √p := by
  simp only [dot, plus, pos, high, low]
  linear_combination √p * t.unit

theorem dot_neg (n : ℝ) : ⟪t.plus, t.neg n⟫ = 0 := by
  simp only [dot, plus, neg, high, low]
  ring

theorem mass_pos (p : ℝ) (hp : 0 ≤ p) : (t.value (t.pos p)) m = p := by
  simp only [value, point, pos, high, low, mul_pow, Real.sq_sqrt hp]
  linear_combination p * t.unit

theorem mass_neg (n : ℝ) (hn : 0 ≤ n) : (t.value (t.neg n)) m = n := by
  simp only [value, point, neg, high, low, mul_pow, Real.sq_sqrt hn, neg_sq]
  linear_combination n * t.unit

theorem four (p n f g : ℝ) (hp : 0 ≤ p) (hn : 0 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    t.value (t.pos p) + t.value (t.neg n) + t.value (up f) + t.value (down g) =
      corners p n f g := by
  have ha := t.apos
  have hb := t.bpos
  funext i
  cases i <;> simp only [Pi.add_apply, mass_pos t p hp, mass_neg t n hn]
  · simp only [value, point, up, down, high, low, Real.sq_sqrt hf, Real.sq_sqrt hg,
      corners]
    ring
  all_goals
    simp only [value, point, dot_neg, dot_pos, corners]
    simp only [up, down, high, low, pos, dot, plus, mul_zero, zero_mul, zero_div,
      add_zero, zero_add]
    field_simp
    ring_nf
    simp only [Real.sq_sqrt hp, Real.sq_sqrt hf, Real.sq_sqrt hg]

theorem zero : t.value 0 = 0 := by
  funext i
  cases i <;> simp [value, point]

end Tilt

end CHSH.Centered
