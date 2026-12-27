module
public import LeanSmallProblems.CHSH.CenteredAnswers

/-! # Recovery of the absolute normalization and the two sign totals from the forced angle -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open Axis
variable {J : Type*} [Fintype J] [DecidableEq J] {l : J}

namespace Demand
variable (d : Demand l)

def rest := ∑ k ∈ univ.erase l, d.edge.target.w k

theorem mass_eq : d.edge.target.w l + d.rest = d.edge.target.mass :=
  add_sum_erase _ _ (mem_univ _)

theorem coeff (f : ℝ → ℝ) :
    f d.r * d.edge.target.w l + f d.s * d.rest =
      ∑ j, f (d.edge.ratio j) * d.edge.target.w j := by
  rw [← add_sum_erase _ _ (mem_univ l), d.head, rest, mul_sum]
  congr 1
  exact sum_congr rfl fun k hk => by rw [d.tail k (mem_erase.mp hk).1]

theorem first : d.r * d.edge.target.w l + d.s * d.rest = d.edge.target.u := by
  rw [d.coeff (fun r => r), ← d.edge.total]
  exact sum_congr rfl fun j _ => (d.edge.center j).symm

theorem second : d.r ^ 2 * d.edge.target.w l + d.s ^ 2 * d.rest = d.edge.target.u :=
  (d.coeff (fun r => r ^ 2)).trans d.edge.energy

theorem sign : d.s ^ 2 / (1 - d.angle) * d.rest = d.edge.target.u := by
  have hp := sub_pos.mpr (show d.angle < 1 from d.lt)
  rw [div_mul_eq_mul_div, div_eq_iff hp.ne', angle]
  have hne := sub_ne_zero.mpr d.ne
  field_simp
  linear_combination d.s * (d.r * d.first - d.second)

theorem neg : (1 - d.s) ^ 2 / d.angle * d.rest = d.edge.target.mass - d.edge.target.u := by
  have hp : 0 < d.angle := d.pos
  rw [div_mul_eq_mul_div, div_eq_iff hp.ne', angle, ← d.mass_eq]
  have hne := sub_ne_zero.mpr d.ne
  field_simp
  linear_combination (1 - d.s) * (d.second - (d.r + 1) * d.first)

theorem norm : ray d.angle d.s d.rest m = d.edge.target.mass := by
  simp only [ray, point, add_mul, sign, neg]
  ring

omit [DecidableEq J] in
def vol (c : ℝ) (j : J) := if d.angle = c then d.edge.target.w j else 0

omit [DecidableEq J] in
theorem vol_nonneg (c : ℝ) (j : J) : 0 ≤ d.vol c j := by
  unfold vol
  split
  · exact d.edge.weights j
  exact le_rfl

omit [DecidableEq J] in
theorem need_ray (c : ℝ) (j : J) : d.need c j = ray c d.s (d.vol c j) := by
  unfold need vol
  split
  · rfl
  funext i
  cases i <;> simp [ray, point]

end Demand

end CHSH.Centered
