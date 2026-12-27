module

public import LeanSmallProblems.TopKVoting.SparsePotential

/-! # Which zero charges depend only on the two assignment marginals?

Remove voters reporting the zero. In the remaining incidence graph a
component must not touch both sides of that zero on the removed reports.
This is also a criterion for real, unbounded additive representations.
-/

@[expose] public section
noncomputable section
namespace TopKVoting.SparseSeparation
open SparseBlock SparsePotential

variable (B : Block) (s : B.A)

/-- Reachability from a strict successor along reports omitting the label. -/
inductive Reach : B.A → Prop
  | here {i a} : 0 < B.key i a → B.key i a < B.key i s → Reach a
  | step {i a b} : Reach a → B.key i s = 0 → 0 < B.key i a → 0 < B.key i b → Reach b

def Clean := ∀ i a, 0 < B.key i s → B.key i s ≤ B.key i a → ¬Reach B s a

def Difference (X : B.A → ℝ) (Z : B.V → ℝ) :=
  ∀ i a, 0 < B.key i a → X a - Z i = if B.key i a < B.key i s then 1 else 0

variable {B s} {X : B.A → ℝ} {Z : B.V → ℝ}

lemma forces (h : Difference B s X Z) {a} (ha : Reach B s a) : X a = X s + 1 := by
  induction ha with
  | @here i a hi hj =>
    have he := h i a hi
    have ht := h i s (hi.trans hj)
    rw [ite_eq_left hj] at he
    rw [ite_eq_right (lt_irrefl _)] at ht
    linarith only [ht,he]
  | @step i a b _ hs ha hb ih =>
    have he := h i a ha
    have ht := h i b hb
    rw [hs,ite_eq_right (Nat.not_lt_zero _)] at he ht
    linarith only [he,ht,ih]

theorem necessary (h : Difference B s X Z) : Clean B s := by
  intro i a hs ha hr
  have he := h i a (hs.trans_le ha)
  have ht := h i s hs
  rw [ite_eq_right (not_lt.mpr ha)] at he
  rw [ite_eq_right (lt_irrefl _)] at ht
  linarith only [he,ht,forces h hr]

open scoped Classical in
def mark (B : Block) (s a : B.A) : ℝ := if Reach B s a then 1 else 0

open scoped Classical in
def side (B : Block) (s : B.A) (i : B.V) : ℝ :=
  if B.key i s = 0 ∧ ∃ a, 0 < B.key i a ∧ Reach B s a then 1 else 0

theorem sufficient (h : Clean B s) : Difference B s (mark B s) (side B s) := by
  classical
  intro i a ha
  by_cases hs : B.key i s = 0
  · have he : (∃ b, 0 < B.key i b ∧ Reach B s b) ↔ Reach B s a :=
      ⟨fun ⟨_,hb,hr⟩ => .step hr hs hb ha,fun hr => ⟨a,ha,hr⟩⟩
    simp [mark,side,hs,he]
  have he : side B s i = 0 := by simp [side,hs]
  rw [he,sub_zero]
  by_cases hj : B.key i a < B.key i s
  · simp [mark,hj,Reach.here ha hj]
  simp [mark,hj,h i a (Nat.pos_of_ne_zero hs) (le_of_not_gt hj)]

theorem clean_iff : Clean B s ↔ ∃ X Z, Difference B s X Z :=
  ⟨fun h => ⟨_,_,sufficient h⟩,fun ⟨_,_,h⟩ => necessary h⟩

/-- All simultaneous potentials may be chosen binary. -/
def canonical (h : ∀ s, Clean B s) : Potentials B where
  x := mark B
  z := side B
  x0 s a := by unfold mark; split <;> norm_num
  x1 s a := by unfold mark; split <;> norm_num
  z0 s i := by unfold side; split <;> norm_num
  z1 s i := by unfold side; split <;> norm_num
  edge s := sufficient (h s)

theorem simultaneous : Nonempty (Potentials B) ↔ ∀ s, Clean B s :=
  ⟨fun ⟨H⟩ s => necessary (X := H.x s) (Z := H.z s) (H.edge s),
    fun h => ⟨canonical h⟩⟩

end TopKVoting.SparseSeparation
