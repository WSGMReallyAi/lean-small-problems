module
public import LeanSmallProblems.CHSH.CenteredAngle

/-! # The absolute resource bound, with the same state across all rows -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open Axis
variable {I J : Type*} [Fintype J] [Fintype I] {l : J} (d : I → Demand l)

def angles : Finset ℝ := univ.image fun i => (d i).angle

theorem mem_angles (i : I) : (d i).angle ∈ angles d :=
  mem_image_of_mem _ (mem_univ _)

theorem angles_range {c : ℝ} (hc : c ∈ angles d) : 0 < c ∧ c < 1 := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp hc
  exact ⟨(d i).pos, (d i).lt⟩

variable [DecidableEq J]

def totalCost : ℝ :=
  ∑ c ∈ angles d, ∑ j ∈ univ.erase l, cost fun i => (d i).need c j

def Allocation (q : ℝ → J → Point) : Prop :=
  (∑ c ∈ angles d, ∑ j ∈ univ.erase l, q c j m) ≤ 1 ∧
  ∀ c ∈ angles d, ∀ j, j ≠ l → Covers (fun i => (d i).need c j) (q c j)

theorem cost_allocation : totalCost d ≤ 1 ↔ ∃ q, Allocation d q := by
  constructor
  · intro ht
    let f := fun c j i => (d i).need c j
    exact ⟨fun c j => reservoir (f c j) (cost (f c j)), ht,
      fun c _ j _ => reservoir_covers _ le_rfl⟩
  rintro ⟨q,h,hq⟩
  exact le_trans (sum_le_sum fun c hc => sum_le_sum fun j hj =>
    (hq c hc j (mem_erase.mp hj).1).lower) h

namespace Strategy

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : X → Type*} [∀ x, Fintype (A x)] [CompleteSpace H] [Nontrivial J]
  (S : Strategy J H X A) {o : X}

/-- All the resources are cut out of a single vector by orthogonal spectral projections. -/
theorem allocation (hs : S.Symmetric) (ho : S.Calibrates o)
    (row : I → X) (hr : ∀ i, S.Fits o (row i) (d i)) :
    Allocation d (fun c j => S.B.piece l c j S.state) := by
  constructor
  · refine le_trans (b := ∑ c ∈ angles d, ‖S.B.slice l c S.state‖ ^ 2)
      (le_of_eq (sum_congr rfl fun c hc => ?_)) ((S.B.slice_sum _ _ _).trans_eq S.unit)
    exact S.B.sum_piece l (angles_range d hc).1 (angles_range d hc).2 S.state
  intro c hc j hj
  obtain ⟨h0,h1⟩ := angles_range d hc
  exact ⟨S.base_square hs ho h0 h1 hj,
    fun i => S.remainder_square hs ho (d i) (hr i) h0 h1 hj⟩

theorem necessary (hs : S.Symmetric) (ho : S.Calibrates o)
    (row : I → X) (hr : ∀ i, S.Fits o (row i) (d i)) :
    totalCost d ≤ 1 :=
  (cost_allocation d).mpr ⟨_, S.allocation d hs ho row hr⟩

end Strategy

end CHSH.Centered
