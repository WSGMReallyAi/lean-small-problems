module

public import LeanSmallProblems.Erdos677.PrimalSplit

/-! # 同一二次式产生两条有公共分母的平方方程 -/

@[expose] public section
namespace Erdos677.PrimalTwin
open PrimalPell PrimalTrace
variable {R : Type*} [CommRing R] {C d r D E j s w : R}

def rad (C r D : R) := 6 * (4 * C * r + 6 * D ^ 2)
def coord (D E s j : R) := D * s - 2 * E * j

theorem project (B D E z : R) :
    (6 * (D * (z ^ 2 + 1) - 2 * E * z)) ^ 2 -
      6 * (4 * B + 6 * D ^ 2) * (z ^ 2 - 1) ^ 2 = -24 * reciprocal B D E z := by
  unfold reciprocal
  ring

theorem axis
    (hb : 5 * C * (C * r * s ^ 2 + 6 * D * E * j * s - 2 * scale C r D E * j ^ 2) =
      -d * r * scale C r D E)
    (hw : s ^ 2 - 4 * j ^ 2 = w ^ 2 + 4 * r) :
    5 * C * ((6 * coord D E s j) ^ 2 - rad C r D * w ^ 2) =
      24 * r * (5 * C * (4 * C * r + 6 * D ^ 2) + d * scale C r D E) := by
  unfold coord rad scale at *
  linear_combination -24 * hb + 5 * C * (6 * (4 * C * r + 6 * D ^ 2)) * hw

theorem together
    (hb : 5 * C * (C * r * s ^ 2 + 6 * D * E * j * s - 2 * scale C r D E * j ^ 2) =
      -d * r * scale C r D E)
    (hw : s ^ 2 - 4 * j ^ 2 = w ^ 2 + 4 * r) :
    5 * C * ((6 * coord D E s j) ^ 2 - rad C r D * w ^ 2) =
      24 * r * (5 * C * (4 * C * r + 6 * D ^ 2) + d * scale C r D E) ∧
    5 * C * ((6 * coord E D s j) ^ 2 - rad C r E * w ^ 2) =
      24 * r * (5 * C * (4 * C * r + 6 * E ^ 2) + d * scale C r E D) := by
  exact ⟨axis hb hw,axis (by rw [show scale C r E D = scale C r D E by unfold scale; ring,
    show 6 * E * D = 6 * D * E by ring]; exact hb) hw⟩

theorem independent (D E s j : R) :
    E * coord D E s j - D * coord E D s j = 2 * (D ^ 2 - E ^ 2) * j := by
  unfold coord
  ring

theorem large_factor {a b m : ℤ} (hne : a ^ 2 - b ^ 2 ≠ 0)
    (hh : |a ^ 2 - b ^ 2| ≤ m) : |a| ≤ m ∧ |b| ≤ m := by
  rw [sq_sub_sq] at hne hh
  have hp := Int.one_le_abs (left_ne_zero_of_mul hne)
  have hq := Int.one_le_abs (right_ne_zero_of_mul hne)
  rw [abs_mul] at hh
  have hu := (le_mul_of_one_le_right (abs_nonneg _) hq).trans hh
  have hv := (le_mul_of_one_le_left (abs_nonneg _) hp).trans hh
  rw [abs_le] at hu hv ⊢
  rw [abs_le]
  omega

end Erdos677.PrimalTwin
