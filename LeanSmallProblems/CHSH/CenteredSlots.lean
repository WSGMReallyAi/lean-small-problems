module
public import LeanSmallProblems.CHSH.CenteredTotals

/-! # A finite normalized allocation indexed by the used angles and nonpivot letters -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open Axis
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {l : J}

abbrev Slot (d : I → Demand l) := ↥(angles d) × ↥(univ.erase l)

namespace Slot
variable {d : I → Demand l} (k : Slot d)

def theta : ℝ := k.1.val

def letter : J := k.2.val

theorem away : letter k ≠ l := (mem_erase.mp k.2.property).1

def tilt : Tilt (theta k) :=
  Tilt.make (angles_range d k.1.property).1 (angles_range d k.1.property).2

def ask (i : I) := (d i).need (theta k) (letter k)

theorem sum (d : I → Demand l) (f : ℝ → J → ℝ) :
    ∑ k : Slot d, f (theta k) (letter k) =
      ∑ c ∈ angles d, ∑ j ∈ univ.erase l, f c j := by
  rw [Fintype.sum_prod_type, ← sum_coe_sort (angles d)]
  exact sum_congr rfl fun c _ => sum_coe_sort _ (f c)

theorem dispatch (i : I) (f : ℝ → J → ℝ) (hz : ∀ c j, (d i).angle ≠ c → f c j = 0) :
    ∑ k : Slot d, f (theta k) (letter k) =
      ∑ j ∈ univ.erase l, f (d i).angle j := by
  rw [sum, sum_eq_single (d i).angle]
  · exact fun c _ h => sum_eq_zero fun j _ => hz c j (Ne.symm h)
  exact fun h => (h (mem_angles d i)).elim

theorem cost_sum (d : I → Demand l) :
    ∑ k : Slot d, cost (ask k) = totalCost d :=
  sum d (fun c j => cost (fun i => (d i).need c j))

theorem enough [Nonempty I] [Nontrivial J] (hd : totalCost d ≤ 1) :
    ∃ q : Slot d → Point, (∑ k, q k m) = 1 ∧ ∀ k, Covers (ask k) (q k) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j,hj⟩ := exists_ne l
  let a : Slot d := (⟨_,mem_angles d i⟩, ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩)
  let amt := fun k : Slot d => cost (ask k) + if a = k then 1 - totalCost d else 0
  refine ⟨fun k => reservoir (ask k) (amt k), ?_, fun k => reservoir_covers _ ?_⟩
  · change ∑ k, amt k = 1
    unfold amt
    rw [sum_add_distrib, Fintype.sum_ite_eq, cost_sum]
    ring
  exact le_add_of_nonneg_right (by split <;> first | exact sub_nonneg.mpr hd | exact le_rfl)

end Slot

end CHSH.Centered
