module

public import LeanSmallProblems.FairFeeMixed

/-! The largest allowable personal charge for a particular assigned bundle. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype G]

/-- For a marked package of size at least two, equality would not give a singleton.
Reserve one price unit in this case only. -/
noncomputable def credit (w : G → ℕ) (A : Set G) :=
  cost w A - if A.ncard = 1 ∨ extra w A = 0 then 1 else 2

lemma pay_iff (n : A.Nonempty) : Pay w r A ↔ r ≤ credit w A := by
  have pos := (ncard_pos (by toFinite_tac)).mpr n
  unfold credit
  split
  · rename_i c
    constructor
    · intro y; have := y.1; omega
    intro h
    have : 0 < cost w A := by unfold cost; omega
    refine ⟨by omega,fun e ↦ ⟨e,fun z b t ↦ ?_⟩⟩
    rcases c with c|c
    · obtain ⟨q,o⟩ := ncard_eq_one.mp c
      rw [o] at t
      rw [o,mem_singleton_iff.mp t]
    have := item (w := w) t
    change 0 < w z at b
    omega
  rename_i c
  push Not at c
  have g : 2 ≤ cost w A := by unfold cost; omega
  constructor
  · rintro ⟨b,h⟩
    by_contra! d
    have t := h (by omega)
    have no : Disjoint A (marked w) := by
      rw [disjoint_left]
      intro z e s
      exact c.1 (by rw [t.single z s e,ncard_singleton])
    have l := plain no
    unfold cost at l
    omega
  intro h
  exact ⟨by omega,fun e ↦ (by omega)⟩

lemma credit_hot (t : a ∈ A) (b : r ≤ w a) : r ≤ credit w A := by
  have l := item (w := w) t
  have h := (ncard_pos (by toFinite_tac)).mpr (show A.Nonempty from ⟨_,t⟩)
  unfold credit cost
  split <;> omega

lemma credit_size (w : G → ℕ) (A : Set G) : A.ncard - 1 ≤ credit w A := by
  unfold credit cost
  split <;> omega

end FairMany.Fee
