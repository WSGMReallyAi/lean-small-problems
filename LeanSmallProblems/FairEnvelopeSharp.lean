module

public import LeanSmallProblems.FairEnvelopeHit

/-! Exact budgets and exact deletion families for arbitrary finite
populations in the common-envelope model. -/
@[expose] public section
namespace FairMany.Envelope
open Set
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {E F : Set G → Prop} {k r : ℕ}

omit [Finite I] [Finite G] in
lemma witnessed.gains (m : ∀ i, Monotone (u i)) (w : witnessed E u) :
    Envelope.gains (fun _ ↦ E) u := by
  intro i _ _ A B d h
  obtain ⟨W,p,f,q⟩ := w i A B d h
  exact ⟨W,p,f,q.trans_le (m i subset_union_right)⟩

/-- The complete (k+1)-uniform family on any 2k+1 active goods has
no transversal of size k. All other goods may be ignored. -/
theorem obstruction (big : 2 * k < Nat.card G) :
    ∃ S : Set (Set G), S.Nonempty ∧ overlap S ∧ (∀ A ∈ S, A.ncard = k + 1) ∧
      ¬ ∃ D, D.ncard ≤ k ∧ hits D S := by
  obtain ⟨U,_,c⟩ := exists_subset_card_eq (show 2 * k + 1 ≤ (univ : Set G).ncard by
    rw [ncard_univ]; omega)
  let S : Set (Set G) := {A | A ⊆ U ∧ A.ncard = k + 1}
  refine ⟨S,exists_subset_card_eq (show k + 1 ≤ U.ncard by omega),?_,fun _ a ↦ a.2,?_⟩
  · rintro A ⟨p,e⟩ B ⟨q,f⟩ dis
    have b := ncard_le_ncard (union_subset p q)
    rw [ncard_union_eq dis] at b
    omega
  rintro ⟨D,s,h⟩
  have t := ncard_le_ncard_sdiff_add_ncard U D
  obtain ⟨A,p,e⟩ := exists_subset_card_eq (show k + 1 ≤ (U \ D).ncard by omega)
  exact h A ⟨p.trans sdiff_subset,e⟩ (disjoint_left.mpr fun _ a ↦ (p a).2)

/-- Universal over the common-envelope model with gains of at most r
goods. The very same threshold applies to the smaller witnessed class. -/
theorem sharp (I G : Type*) [Finite I] [Nontrivial I] [Finite G] (hk : 0 < k) :
    (r ≤ k ∨ Nat.card G ≤ 2 * k) ↔
    ∀ u : I → Set G → ℕ, (∀ i, Monotone (u i)) → cores u →
      gains (fun _ D ↦ D.ncard ≤ r) u →
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  constructor
  · intro c u m h gain
    rcases c with le|sz
    · apply uniform m h hk
      intro i j ne A B dis b
      obtain ⟨D,s,q,f⟩ := gain i j ne A B dis b
      exact ⟨D,s,q.trans le,f⟩
    exact half m h hk sz
  intro yes
  by_contra! fail
  obtain ⟨S,ne,inter,amount,no⟩ := obstruction fail.2
  have w : witnessed (fun D ↦ D.ncard ≤ r) (fun _ : I ↦ levels S) :=
    levels_witness inter (fun A a ↦ by rw [amount A a]; exact fail.1)
  obtain ⟨Y,y,p,h⟩ := yes _ (fun _ ↦ levels_mono S) (identical _)
    (w.gains (fun _ ↦ levels_mono S))
  exact no (must_hit (F := fun D ↦ D.ncard ≤ k) ne inter y.1 p h)

theorem sharp_witness (I G : Type*) [Finite I] [Nontrivial I] [Finite G] (hk : 0 < k) :
    (r ≤ k ∨ Nat.card G ≤ 2 * k) ↔
    ∀ u : I → Set G → ℕ, (∀ i, Monotone (u i)) → cores u →
      witnessed (fun D ↦ D.ncard ≤ r) u →
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  refine ⟨fun b u m h w ↦ (sharp I G hk).mp b u m h (w.gains m),?_⟩
  intro yes
  by_contra! fail
  obtain ⟨S,ne,inter,amount,no⟩ := obstruction fail.2
  obtain ⟨Y,y,p,h⟩ := yes _ (fun _ ↦ levels_mono S) (identical _)
    (levels_witness inter (fun A a ↦ by rw [amount A a]; exact fail.1))
  exact no (must_hit (F := fun D ↦ D.ncard ≤ k) ne inter y.1 p h)

/-- With no bound on complementarity a common downward-closed deletion
family is sufficient exactly when two members cover the whole market. -/
theorem cover_iff (I : Type*) [Finite I] [Nontrivial I] (empty : F ∅)
    (single : ∀ g, F {g}) (down : ∀ A B, A ⊆ B → F B → F A) :
    (∃ A : Set G, F A ∧ F Aᶜ) ↔
    ∀ u : I → Set G → ℕ, (∀ i, Monotone (u i)) → cores u →
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ shared (fun _ ↦ F) u Y := by
  constructor
  · rintro ⟨A,p,q⟩ u m h
    apply split m h (fun _ ↦ single)
    intro _ B
    exact ⟨B ∩ A,inter_subset_left,down _ _ inter_subset_right p,
      down _ Aᶜ (fun _ f a ↦ f.2 ⟨f.1,a⟩) q⟩
  intro yes
  by_contra no
  let S : Set (Set G) := {A | F Aᶜ}
  have ne : S.Nonempty := ⟨univ,by simpa [S] using empty⟩
  have inter : overlap S := by
    intro A p B q d
    exact no ⟨A,down A Bᶜ (fun _ a ↦ disjoint_left.mp d a) q,p⟩
  obtain ⟨Y,y,p,h⟩ := yes (fun _ ↦ levels S) (fun _ ↦ levels_mono S) (identical _)
  obtain ⟨D,f,hit⟩ := must_hit ne inter y.1 p h
  exact hit Dᶜ (by simpa [S] using f) (disjoint_left.mpr fun _ a b ↦ a b)

end FairMany.Envelope
