module

public import LeanSmallProblems.FairFeeEndpoint

/-! Only a bundle containing the particular unmarked endpoint needs a second item. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Finite G] {z : G}

lemma restore_free (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (f : Feasible X) (m : ∀ l, l ≠ q → u l (F l) ≤ u l (X l))
    (s : ∀ l ∉ D, l ≠ q → (X l).ncard = 1) (o : q ∉ D)
    (r : ∀ i ∈ D, z ∈ X i → 2 ≤ (X i).ncard) (c : ∀ i ∈ D, Enough u F i (k + 1))
    (a : k < (X q).ncard) (t : EndItem X D q z) (v : u q (F q) ≤ u q {z})
    (b : z ∉ U) (cold : ∀ l ∉ D, l ≠ q → Disjoint (X l) U) :
    ∃ W, Feasible W ∧ Meets u F W ∧ Single D W ∧
      (∀ l ∉ D, Disjoint (W l) U) ∧ (X q ∩ Free W).Nonempty := by
  have c' := disjoint_singleton_left.mpr b
  obtain ⟨l,w,g⟩ : ∃ l ∈ X q, l ≠ z := by
    by_contra! h
    have y := ncard_le_ncard (show X q ⊆ {z} from fun _ e ↦ h _ e)
    rw [ncard_singleton] at y
    omega
  rcases t with y | ⟨i,d,y⟩
  · obtain ⟨W,h,b,e,free⟩ := put f ((singleton_subset_iff.mpr y).trans subset_union_left)
    refine ⟨W,h,?_,?_,?_,l,w,free ⟨w,g⟩⟩
    · intro i
      by_cases n : i = q
      · rwa [n,b]
      rw [e _ n]; exact m i n
    · intro i t
      by_cases n : i = q
      · rw [n,b,ncard_singleton]
      rw [e _ n]; exact s i t n
    intro i t
    by_cases n : i = q
    · rw [n,b]; exact c'
    rw [e _ n]; exact cold i t n
  have n : q ≠ i := fun h ↦ o (h.symm ▸ d)
  obtain ⟨Y,uY,e,b,h⟩ := split_stock f n ((singleton_subset_iff.mpr y).trans subset_union_right)
  have lmem : l ∈ Y i := by rw [b]; exact ⟨.inl w,g⟩
  obtain ⟨W,uW,atI,off,free⟩ := put (i := i) (A := Y i \ {l}) uY
    (sdiff_subset.trans subset_union_left)
  have keep (j) (ji : j ≠ i) (jq : j ≠ q) : W j = X j := (off j ji).trans (h j jq ji)
  have qeq : W q = {z} := (off q n).trans e
  have pay (j) (ji : j ≠ i) : u j (F j) ≤ u j (W j) := by
    by_cases jq : j = q
    · rwa [jq,qeq]
    rw [keep j ji jq]
    exact m j jq
  refine ⟨W,uW,?_,?_,?_,l,w,free ⟨lmem,fun a ↦ a.2 rfl⟩⟩
  · intro j
    by_cases ji : j = i
    · subst j
      apply (c i d).le hu ⟨W,uW,Subset.rfl,pay⟩
      rw [atI,ncard_sdiff_singleton_of_mem lmem,b,ncard_sdiff_singleton_of_mem
        (show z ∈ X q ∪ X i from .inr y),
        ncard_union_eq (disjoint_left.mpr fun _ a b ↦ n (f a b))]
      have := r i d y
      omega
    exact pay j ji
  · intro j t
    by_cases jq : j = q
    · rw [jq,qeq,ncard_singleton]
    rw [keep j (fun e ↦ t (e.symm ▸ d)) jq]
    exact s j t jq
  intro j t
  by_cases jq : j = q
  · rw [jq,qeq]; exact c'
  rw [keep j (fun e ↦ t (e.symm ▸ d)) jq]
  exact cold j t jq

end FairMany.Fee
