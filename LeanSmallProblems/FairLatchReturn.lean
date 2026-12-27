module

public import LeanSmallProblems.FairLatchPath

/-! Returning to permitted singleton assignments while leaving a good in reserve. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}

variable [Finite G]

lemma return_stock (p : 0 < k) (x : Feasible X)
    (m : ∀ j, j ≠ q → u j (F j) ≤ u j (X j))
    (s : ∀ i ∈ S, i ≠ q → (X i).ncard = 1 ∧ X i ⊆ U)
    (o : q ∈ S) (c : ∀ i ∉ S, Enough u F i (k + 1))
    (a' : k < (X q).ncard) (t : EndItem X Sᶜ q a) (g : a ∈ U)
    (two : ∀ i ∉ S, a ∈ X i → 2 ≤ (X i).ncard) (v : u q (F q) ≤ u q {a}) :
    ∃ W, Feasible W ∧ Meets u F W ∧ InStock S U W ∧ (X q ∩ Free W).Nonempty := by
  obtain ⟨l,w,n⟩ : ∃ l ∈ X q, l ≠ a := by
    by_contra! h
    have y := ncard_le_ncard (show X q ⊆ {a} from fun _ e ↦ h _ e)
    rw [ncard_singleton] at y
    omega
  have restore (W : I → Set G) (e : W q = {a})
      (b : ∀ i ∈ S, i ≠ q → W i = X i) : InStock S U W := by
    intro i t
    by_cases d : i = q
    · rw [d,e]
      exact ⟨ncard_singleton _,singleton_subset_iff.mpr g⟩
    rw [b i t d]
    exact s i t d
  rcases t with h|⟨i,d,h⟩
  · obtain ⟨W,y,b,e,o,f,_⟩ := Space.put x
      ((singleton_subset_iff.mpr h).trans subset_union_left) m v
    exact ⟨W,y,b,restore W e (fun i _ ↦ o i),l,w,f ⟨Or.inl w,n⟩⟩
  have ne : q ≠ i := fun h ↦ d (h ▸ o)
  have z := two i d h
  obtain ⟨W,y,b,e,_,f,j,_⟩ := Space.fund x m ne (c i d) (singleton_subset_iff.mpr h)
    v (singleton_subset_iff.mpr w) (by rw [ncard_singleton,ncard_singleton]; omega)
  exact ⟨W,y,b,restore W e (fun _ t r ↦ j _ r (fun g ↦ d (g ▸ t))),l,w,f rfl⟩

end FairMany.Ceiling
