module

public import LeanSmallProblems.FairFeeCredit

/-! Net individual charges with no cap imposed on any agent or item. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype G]

open Classical in
noncomputable def value (k : ℕ) (w : G → ℕ) (A : Set G) :=
  if A.ncard = k + 1 ∧ A ⊆ marked w then extra w A - 1 else credit w A

lemma paid_value (h : A.Nonempty) (l : r ≤ value k w A) : Pay w r A := by
  apply (pay_iff h).mpr
  unfold value at l
  split at l
  · have y := (ncard_pos (by toFinite_tac)).mpr h
    unfold credit cost
    split <;> omega
  exact l

lemma value_marked (l : r ≤ value k w A) (e : A.ncard = k + 1)
    (c : A ⊆ marked w) : r < extra w A := by
  have g := (ncard_pos (by toFinite_tac)).mp (show 0 < A.ncard by omega)
  obtain ⟨z,g⟩ := g
  have b : 0 < w z := c g
  have := item (w := w) g
  unfold value at l
  rw [ite_eq_left (And.intro e c)] at l
  omega

lemma value_size (h : 0 < k) (w : G → ℕ) (A : Set G) :
    A.ncard - 1 ≤ value k w A := by
  unfold value
  split
  · rename_i t
    have y := charge (w := w) (r := k) (fun _ g ↦ t.2 g) t.1 h (fun n ↦ (lt_irrefl _ n).elim)
    rw [t.1]; omega
  exact credit_size w A

lemma value_hot (h : 0 < k) (t : a ∈ A) (v : r ≤ w a) : r ≤ value k w A := by
  unfold value
  split
  · rename_i b
    have := charge (w := w) (r := r) (fun _ g ↦ b.2 g) b.1 h (fun _ ↦ ⟨a,t,v⟩)
    omega
  exact credit_hot t v

/-- Only simultaneously attainable packages are tested. -/
def Joint (u : I → Set G → R) (k : ℕ) (p : I → ℕ) (w : G → ℕ) :=
  ∀ X, Feasible X → (∀ j, Pays (u j) k (X j)) → ∀ j, p j ≤ value k w (X j)

lemma Tags.joint (c : Tags u p w k) (h : 0 < k) : Joint u k p w := by
  intro X _ g j
  by_cases b : (X j).ncard ≤ p j
  · obtain ⟨a,t,v⟩ := c j _ (g j) b
    exact value_hot h t v
  exact le_trans (by omega) (value_size h w _)

end FairMany.Fee
