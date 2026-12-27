module

public import LeanSmallProblems.FairFeeBlank

/-! A request in the unassigned supply at a least-cost failure. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable {bill : I → ℕ} {tax : G → ℕ}

variable [Fintype I] [Fintype G]

theorem Desk.probe (w : Desk u F bill tax {q} W) (x : Row u F X bill tax k i)
    (r : Rule u F bill tax k) (a : Nat.card G + ∑ z, tax z = Nat.card I + ∑ j, bill j + k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ ∃ Z, Desk u F bill tax ∅ Z) :
    ∃ Y, Blank u F W X Y bill tax {q} ∧ ∃ l A, A ⊆ Free Y ∧ Scale.Claim u X k l i A := by
  classical
  by_cases e : i = q
  · subst i
    let Y j := if j = q then ∅ else X j
    have o (j) (d : j ≠ q) : Y j = X j := by simp [Y,d]
    have sub (j) : Y j ⊆ X j := by
      by_cases d : j = q
      · simp [Y,d]
      rw [o j d]
    have f : X q ⊆ Free Y := by
      intro z h j p
      have d := x.part.1 (sub j p) h
      simp [Y,d] at p
    have stock : Disjoint (Free Y) (marked tax) := by
      rw [disjoint_left]
      intro z t v
      obtain ⟨j,g⟩ := x.part.2 z
      exact t j (by rw [o j (x.single v g).1]; exact g)
    obtain ⟨A,t,s⟩ := exists_subset_card_eq (show bill q + 1 ≤ (X q).ncard by rw [x.size]; omega)
    obtain ⟨l,g⟩ := Space.strict x.fail x.size t s
    exact ⟨Y,⟨fun _ _ _ h g ↦ x.part.1 (sub _ h) (sub _ g),by simp [Y],
      fun j d ↦ Or.inr (o j d),fun j d ↦ by rw [o j d]; exact x.normal j d,
      fun j d ↦ by rw [o j d]; exact x.pay j,stock⟩,l,A,t.trans f,g⟩
  have t : q ∈ Path W X i ∅ := by
    by_contra d
    obtain ⟨Y,y,_⟩ := splice x w.good w.pay (notMem_empty i)
      (fun j g ↦ w.fit _ (fun h ↦ d (mem_singleton_iff.mp h ▸ g)))
      (fun _ h ↦ False.elim h)
    exact n ⟨Y,y.finish⟩
  obtain ⟨Y,y,l,h⟩ := splice x w.good w.pay (T := {q}) e
    (fun j g ↦ w.fit _ (disjoint_left.mp (path_cut e) g))
    (by rintro j (rfl : j = q); exact Hot.contact t e)
  have := y.gate x h a r m e t
  have := ncard_sdiff_add_ncard_of_subset
    (gate_sub (W := W) (X := X) (i := i) (T := {q}))
  have := x.size
  obtain ⟨A,d,s⟩ := exists_subset_card_eq
    (show bill i + 1 ≤ (X i \ Gate W X i {q}).ncard by omega)
  obtain ⟨j,g⟩ := Space.strict x.fail x.size (d.trans sdiff_subset) s
  exact ⟨Y,y,j,A,d.trans l,g⟩

end FairMany.Fee
