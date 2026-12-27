module

public import LeanSmallProblems.FairLeafCost

/-! Temporarily park a genuine residual at the exempt person, even if they own the failure. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

theorem Board.reach (w : Board u F p {q} W) (x : Burst u F p S X k i)
    (d : ¬ ∃ Z, Board u F p ∅ Z) : q ∈ Path W X i ∅ := by
  by_contra n
  have a : Internal W ∅ := fun _ _ _ h ↦ False.elim h
  have t : Items W ∅ = ∅ := by ext; simp [Items]
  obtain ⟨Y,y⟩ := gate_plan w.good x.good (notMem_empty i) a
    (by rw [t]; exact empty_subset _) (by rw [t]; exact empty_disjoint _)
  apply d
  refine ⟨Y,y.1,fun j ↦ ?_,fun j _ ↦ ?_⟩
  · by_cases r : j ∈ Path W X i ∅
    · rw [y.2.2.1 _ r]; exact w.base _
    rw [y.2.2.2 _ (fun h ↦ h.elim r id)]; exact x.base _
  by_cases r : j ∈ Path W X i ∅
  · rw [y.2.2.1 _ r]; exact w.size _ (fun h ↦ n (mem_singleton_iff.mp h ▸ r))
  rw [y.2.2.2 _ (fun h ↦ h.elim r id)]
  exact x.fit j (fun e ↦ r (e.symm ▸ path_root))

variable [Fintype I] [Finite G]

lemma Board.hold (w : Board u F p {q} W) (hu : ∀ j, StrictMono (u j))
    (x : Burst u F p S X k i) (g : ∀ j, (W j).Nonempty)
    (t : q ∈ Path W X i ∅) (c : ∑ j, p j ≤ k) :
    ∃ Y l, Feasible Y ∧ Scale.Claim u X k l i (Y q) ∧
      ∀ j, j ≠ q → Y j = W j ∨ j ≠ i ∧ Y j = X j := by
  classical
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (fail_large hu x.fail).le
  by_cases a : i = q
  · subst i
    obtain ⟨A,z,h⟩ := exists_subset_card_eq (show s ≤ (X q).ncard by omega)
    obtain ⟨l,d⟩ := Space.strict x.fail e z h
    let Y j := if j = q then A else X j
    have b (j) : Y j ⊆ X j := by
      by_cases n : j = q
      · simpa [Y,n] using z
      simp [Y,n]
    exact ⟨Y,l,fun ⦃_ _ _⦄ f g ↦ x.good (b _ f) (b _ g),by simpa [Y] using d,
      fun j n ↦ Or.inr ⟨n,by simp [Y,n]⟩⟩
  have m := w.cut x.good g t c a
  have := ncard_sdiff_add_ncard_of_subset
    (gate_sub (W := W) (X := X) (i := i) (T := {q}))
  obtain ⟨A,z,h⟩ := exists_subset_card_eq
    (show s ≤ (X i \ Gate W X i {q}).ncard by omega)
  obtain ⟨l,d⟩ := Space.strict x.fail e (z.trans sdiff_subset) h
  have r : Internal (fun _ ↦ A) {q} :=
    fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
  obtain ⟨Y,y⟩ := gate_plan w.good x.good a r
    (by rw [single_items]; exact z.trans sdiff_subset)
    (by rw [single_items]; exact disjoint_left.mpr fun _ t ↦ (z t).2)
  refine ⟨Y,l,y.1,by rw [y.2.1 _ rfl]; exact d,fun j n ↦ ?_⟩
  by_cases b : j ∈ Path W X i {q}
  · exact Or.inl (y.2.2.1 _ b)
  exact Or.inr ⟨fun e ↦ b (e.symm ▸ path_root),y.2.2.2 _ (fun v ↦ v.elim b n)⟩

end FairMany.Retain
