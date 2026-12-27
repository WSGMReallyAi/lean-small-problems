module

public import LeanSmallProblems.FairLatchFork

/-! A threshold need only have a cheap subbundle in every available large set. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}


/-- Count how many goods of a stock suffice to attain the owner's floor.
Different stocks may pay with different subbundles. -/
def Change (u : I → Set G → R) (H : I → Set G) (k b : ℕ) (i : I) :=
  ∀ A : Set G, A.ncard = k + 1 → Available u H i A →
    ∃ B ⊆ A, B.ncard ≤ b ∧ u i (H i) ≤ u i B

lemma Change.enough (c : Change u H k b i) (hu : ∀ i, StrictMono (u i)) :
    Enough u H i (k + 1) := by
  intro A d a
  obtain ⟨B,e,_,v⟩ := c _ d a
  exact v.trans ((hu i).monotone e)

lemma Enough.change (c : Enough u H i b) (v : b ≤ k + 1) : Change u H k b i := by
  intro A d a
  obtain ⟨B,e,t⟩ := exists_subset_card_eq (v.trans d.ge)
  exact ⟨B,e,t.le,c _ t (a.sub e)⟩

lemma Change.lower (c : Change u H k b i) (m : Meets u H F)
    (e : u i (F i) = u i (H i)) : Change u F k b i := by
  intro A d a
  rw [e]
  exact c A d (a.lower m)

variable [Finite G]

theorem Change.pay (c : Change u H k b i) (m : Meets u H F)
    (v : k + 1 ≤ A.ncard) (a : Available u F i A) :
    ∃ W, Feasible W ∧ Meets u H W ∧
      (∀ j, j ≠ i → u j (F j) ≤ u j (W j)) ∧
      W i ⊆ A ∧ (W i).ncard ≤ b ∧ A \ W i ⊆ Free W ∧
      A.ncard ≤ (Free W).ncard + b := by
  obtain ⟨T,t,d⟩ := exists_subset_card_eq v
  obtain ⟨B,e,l,r⟩ := c T d ((a.sub t).lower m)
  obtain ⟨Z,z,p,q⟩ := a
  have s := e.trans t
  obtain ⟨W,w,u',o,f⟩ := put z ((s.trans p).trans subset_union_left)
  have g (j) (n : j ≠ i) : u j (F j) ≤ u j (W j) := by rw [o _ n]; exact q _ n
  have h : A \ B ⊆ Free W := (sdiff_subset_sdiff_left p).trans f
  refine ⟨W,w,?_,g,by rw [u']; exact s,by rw [u']; exact l,by rw [u']; exact h,?_⟩
  · intro j
    by_cases h : j = i
    · rwa [h,u']
    exact (m _).trans (g _ h)
  have := ncard_sdiff_add_ncard_of_subset s
  have := ncard_le_ncard h
  omega

omit [Finite G] in
/-- One can demand less than a uniform ceiling on all small bundles.
For b = 1 only k poor singleton goods in each available set are permitted. -/
theorem single_change (c : ∀ A : Set G, A.ncard = k + 1 → Available u F i A →
    ∃ a ∈ A, u i (F i) ≤ u i {a}) : Change u F k 1 i := by
  intro A d a
  obtain ⟨x,v,g⟩ := c _ d a
  exact ⟨{x},singleton_subset_iff.mpr v,(ncard_singleton _).le,g⟩

end FairMany.Ceiling
