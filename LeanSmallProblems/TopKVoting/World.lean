module

public import LeanSmallProblems.TopKVoting.Decision
public import LeanSmallProblems.TopKVoting.Variable

/-! # An exact metric-table model for general contingent policies -/

@[expose] public section
noncomputable section

namespace TopKVoting.World
open Variable Decision

variable {V O : Type} {n N : ℕ}

abbrev Table (V : Type) (n : ℕ) := V → Fin n → ℝ

/-- This polyhedral condition makes no reference to the dimension of
the ambient space, the report lengths, or the number of voters. -/
def Valid (y : Table V n) :=
  (∀ i a, 0 ≤ y i a) ∧ ∀ i j a b, y i a ≤ y i b + y j b + y j a

def Geometric (y : Table V n) :=
  ∃ (Y : Type) (_ : PseudoMetricSpace Y) (v : V → Y) (u : Fin n → Y),
    placement v u = y

theorem necessary {y : Table V n} (h : Geometric y) : Valid y := by
  obtain ⟨Y,inst,v,u,rfl⟩ := h
  refine ⟨fun _ _ => dist_nonneg,fun i j a b => ?_⟩
  unfold placement
  linarith only [dist_triangle (v i) (v j) (u a),dist_triangle_right (v i) (v j) (u b)]

/-- A single shared sup-norm placement works even for infinitely many rows. -/
theorem embedding {y : Table V n} (h : Valid y) :
    ∃ u : Fin n → Fin n → ℝ, placement y u = y := by
  let u (a b : Fin n) := if a = b then 0 else ⨅ j : V, y j b + y j a
  refine ⟨u,?_⟩
  funext i a
  change dist (y i) (u a) = y i a
  have : Nonempty V := ⟨i⟩
  have eq : u a a = 0 := by simp [u]
  apply le_antisymm
  · apply (dist_pi_le_iff (h.1 i a)).mpr
    intro b
    rw [Real.dist_eq]
    by_cases he : a = b
    · subst b
      rw [eq,sub_zero,abs_of_nonneg (h.1 i a)]
    have upper : u a b ≤ y i b + y i a := by
      rw [show u a b = _ from ite_eq_right he]
      exact ciInf_le ⟨0,by rintro _ ⟨j,rfl⟩; exact add_nonneg (h.1 _ _) (h.1 _ _)⟩ i
    have lower : y i b - y i a ≤ u a b := by
      rw [show u a b = _ from ite_eq_right he]
      exact le_ciInf fun j => by linarith only [h.2 i j b a]
    rw [abs_le]
    constructor <;> linarith
  · simpa [Real.dist_eq,eq,abs_of_nonneg (h.1 i a)] using dist_le_pi_dist (y i) (u a) a

theorem table_iff (y : Table V n) : Geometric y ↔ Valid y := by
  refine ⟨necessary,fun h => ?_⟩
  obtain ⟨u,hu⟩ := embedding h
  exact ⟨Fin n → ℝ,inferInstance,y,u,hu⟩

/-- A plan is fixed in advance. Its dependence on the table can only be
through the signals allowed by the protocol, as specified by the caller.
All plans are tested on the same table. No positivity of the optimum is needed. -/
theorem universal (legal : Table V n → Prop) (plan : Fin N → Table V n → O)
    (cost : Table V n → O → ℝ) (opt : Table V n → ℝ) (D : ℝ) :
    (¬ ∃ p ∈ simplex (Fin N), ∀ y, Geometric y → legal y →
      ∑ i, p i * cost y (plan i y) ≤ D * opt y) ↔
    ∃ t : Finset {y : Table V n // Valid y ∧ legal y}, t.card ≤ N ∧
      ∃ z : {y : Table V n // Valid y ∧ legal y} → ℝ, (∀ y ∈ t, 0 ≤ z y) ∧
        ∀ i, 0 < ∑ y ∈ t, z y * (cost y.val (plan i y.val) - D * opt y.val) := by
  let S := {y : Table V n // Valid y ∧ legal y}
  rw [← plans (fun i (y : S) => plan i y.val) (fun y => cost y.val) (fun y => opt y.val) D]
  apply not_congr
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,fun y => h y.val ((table_iff _).mpr y.property.1) y.property.2⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,fun y hy hl => h ⟨y,necessary hy,hl⟩⟩

end TopKVoting.World
