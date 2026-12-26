module

public import LeanSmallProblems.FairEnvelopeCommon

/-! A different use of the transfer: two deletable pieces suffice
even if the preferences have arbitrary complementarities. -/
@[expose] public section
namespace FairMany.Envelope
open Set
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {X : I → Set G} {F : I → Set G → Prop} {k : ℕ}

omit [Finite I] [Finite G] in
theorem either_side (j : I) (m : ∀ i, Monotone (u i)) (st : stable u X)
    (dom : ∀ A ⊆ X j, ∀ i, u i A ≤ u j A) {D : Set G} (s : D ⊆ X j) :
    (∀ i, u i D ≤ u i (X i)) ∨ (∀ i, u i (X j \ D) ≤ u i (X i)) := by
  by_contra! h
  obtain ⟨⟨a,p⟩,⟨b,q⟩⟩ := h
  have left (i : I) (A : Set G) (sub : A ⊆ X j) (w : u i (X i) < u i A) :
      u j (X j \ A) ≤ u i (X i) := by
    have ne : i ≠ j := by
      rintro rfl
      exact w.not_ge (m i sub)
    exact st i j ne A sub (w.trans_le (m i subset_union_right))
  have e := (dom _ sdiff_subset b).trans (left a _ s p)
  have f := (dom _ s a).trans ((m j (show D ⊆ X j \ (X j \ D) by grind)).trans
    (left b _ sdiff_subset q))
  exact (p.trans_le f).not_ge (q.le.trans e)

theorem split [Nonempty I] (m : ∀ i, Monotone (u i)) (core : cores u)
    (single : ∀ j g, F j {g})
    (two : ∀ j B, ∃ D ⊆ B, F j D ∧ F j (B \ D)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ shared F u Y := by
  obtain ⟨P,p,e,r,dom⟩ := core_start m core
  have fair : shared F u P := by
    intro j
    obtain ⟨D,s,l,h⟩ := two j (P j)
    rcases either_side j m r (dom j) s with a|b
    · exact ⟨_,sdiff_subset,h,fun i ↦
        (m i (show P j \ (P j \ D) ⊆ D by grind)).trans (a i)⟩
    exact ⟨D,s,l,b⟩
  obtain ⟨Y,y,b,f,_⟩ := complete m single p e fair
  exact ⟨Y,y,b,f⟩

theorem half [Nonempty I] (m : ∀ i, Monotone (u i)) (core : cores u)
    (pos : 0 < k) (size : Nat.card G ≤ 2 * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply split (F := fun _ D ↦ D.ncard ≤ k) m core (by simp; omega)
  intro j B
  have := ncard_le_card B
  obtain ⟨D,h,d⟩ := exists_subset_card_eq (show B.ncard - k ≤ B.ncard by omega)
  exact ⟨D,h,by omega,by rw [ncard_sdiff h]; omega⟩

end FairMany.Envelope
