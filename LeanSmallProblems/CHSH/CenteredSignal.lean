module
public import LeanSmallProblems.CHSH.CenteredSlots

/-! # The named answer has the required subnormalized signed column -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open Axis
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {l : J}

namespace Slot
variable {d : I → Demand l} (k : Slot d)

def device := (tilt k).device l (letter k)

def signal (i : I) := (tilt k).star (d i).s ((d i).vol (theta k) (letter k))

def signed (i : I) := (device k).read (signal k i)

theorem signal_value (i : I) : (tilt k).value (signal k i) = ask k i :=
  ((tilt k).value_star _ _ ((d i).vol_nonneg _ _)).trans ((d i).need_ray _ _).symm

theorem mass (i : I) : (signed k i).mass = (ask k i) m := by
  rw [signed, Probe.mass, ← (tilt k).mass, signal_value]

theorem sign (i : I) :
    (signed k i).u = (d i).s ^ 2 / (1 - theta k) * (d i).vol (theta k) (letter k) := by
  rw [signed, device, Tilt.device, Pure.plus, signal, Tilt.dot_star, mul_pow, div_pow,
    Real.sq_sqrt ((d i).vol_nonneg _ _), (tilt k).bb]

theorem tail (i : I) {j : J} (hj : j ≠ l) :
    (signed k i).w j = (if letter k = j then (d i).vol (theta k) (letter k) else 0) ∧
    (signed k i).z j = (if letter k = j then (d i).s * (d i).vol (theta k) (letter k)
      else 0) := by
  have h := (tilt k).other l (letter k) (signal k i) j hj
  unfold signed device
  rw [h.1, h.2, signal, Tilt.dot_star]
  simp only [Tilt.star, low, Real.sq_sqrt ((d i).vol_nonneg _ _), true_and]
  split
  · have hb := (tilt k).bpos
    field_simp
    rw [Real.sq_sqrt ((d i).vol_nonneg _ _), mul_comm]
  rfl

def combined (d : I → Demand l) (i : I) := Column.whole fun k : Slot d => signed k i

theorem combined_mass (d : I → Demand l) (i : I) :
    (combined d i).mass = (d i).edge.target.mass := by
  change (∑ j, ∑ k : Slot d, (signed k i).w j) = _
  rw [sum_comm]
  change ∑ k : Slot d, (signed k i).mass = _
  simp_rw [mass, ask]
  rw [dispatch (d := d) i (fun c j => (d i).need c j m)]
  · simp only [Demand.need, ite_true, ← Finset.sum_apply]
    rw [ray_sum, ← (d i).norm]
    rfl
  intro c j h
  simp [Demand.need, h]

theorem combined_plus (d : I → Demand l) (i : I) :
    (combined d i).u = (d i).edge.target.u := by
  change ∑ k : Slot d, (signed k i).u = _
  simp_rw [sign]
  rw [dispatch (d := d) i (fun c j => (d i).s ^ 2 / (1 - c) * (d i).vol c j)]
  · simp only [Demand.vol, ite_true, ← mul_sum]
    exact (d i).sign
  exact fun c j h => by simp [Demand.vol, h]

theorem combined_tail (d : I → Demand l) (i : I) (j : J) (hj : j ≠ l) :
    (combined d i).w j = (d i).edge.target.w j ∧
    (combined d i).z j = (d i).edge.target.z j := by
  simp only [combined, Column.whole, (tail (d := d) _ i hj).1, (tail (d := d) _ i hj).2]
  rw [dispatch (d := d) i (fun c h => if h = j then (d i).vol c h else 0),
      dispatch (d := d) i (fun c h => if h = j then (d i).s * (d i).vol c h else 0)]
  · rw [(d i).edge.center j, (d i).tail _ hj]
    simp [Demand.vol, hj]
  all_goals intro c h hc; simp [Demand.vol, hc]

theorem exact_column (d : I → Demand l) (i : I) :
    combined d i = (d i).edge.target := by
  have hp := combined_plus d i
  have hm := combined_mass d i
  have hz := (Column.Valid.merge
    (fun k : Slot d => (device k).read_valid (signal k i))).2.1
  change ∑ j, (combined d i).z j = (combined d i).u at hz
  have hout := hz.trans (hp.trans (d i).edge.total.symm)
  unfold Column.mass at hm
  have extend (a b : J → ℝ) (ha : ∑ j, a j = ∑ j, b j)
      (hb : ∀ j, j ≠ l → a j = b j) : a = b := by
    have hsum : ∑ j ∈ univ.erase l, a j = ∑ j ∈ univ.erase l, b j :=
      sum_congr rfl fun j hj => hb j (mem_erase.mp hj).1
    rw [← add_sum_erase _ a (mem_univ l), ← add_sum_erase _ b (mem_univ l), hsum] at ha
    exact funext fun j => if h : j = l then h.symm ▸ add_right_cancel ha else hb j h
  exact Column.ext hp (extend _ _ hm fun j hj => (combined_tail d i j hj).1)
    (extend _ _ hout fun j hj => (combined_tail d i j hj).2)

end Slot

end CHSH.Centered
