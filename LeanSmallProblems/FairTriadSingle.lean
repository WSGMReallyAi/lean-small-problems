module

public import LeanSmallProblems.FairTriadArrow

/-! The last case: an actual singleton claimant forces a shallow
row, but a shallow row cannot accommodate both claimants. -/
@[expose] public section
namespace FairMany.Triad
open Set Growing
variable {I G R : Type*} [LinearOrder R] [Finite G] {u : I → Set G → R}
  {F : I → Set G} {M : I → I → Set G} {k : ℕ} {i j l : I} {x : G}
  (r : Rows u k 1 F M)
include r

lemma shallow (t : Trio i j l) (a : (hot u F i).Nonempty)
    (w : allWant u M k i j (M i i)) : depth k M j = 1 := by
  have h := deep r t a
  have := bounds r t
  have := bounds r t.swap
  have := big r i
  have := big r j
  by_contra n
  have := count_cut r Subset.rfl w (by omega) (by omega) t.ij
  have := r.cap
  omega

lemma both (t : Trio i j l) (d : depth k M i = 1) :
    ∃ x ∈ M i i, wants u M i j {x} := by
  by_contra! none
  refine no_arrow r t.flip ⟨d,fun x p ↦ ?_⟩
  exact (claim r t (singleton_subset_iff.mpr p) ((ncard_singleton _).trans d.symm)).resolve_left
    (none x p)

omit [Finite G] in
lemma incoming (w : wants u M i j {x}) : x ∈ hot u F j :=
  ((r.h.row i).base j).trans (le_of_lt w)

/-- In a shallow row, j and l each have a claim. In j's own row
all the singletons paying j must therefore be held by l. -/
lemma forced (t : Trio i j l) (d : depth k M i = 1) :
    hot u F j ⊆ M j l ∧ 2 ≤ depth k M j := by
  obtain ⟨x,_,p⟩ := both r t d
  obtain ⟨y,_,q⟩ := both r t.flip d
  have a : (hot u F j).Nonempty := ⟨x,incoming r p⟩
  have b : (hot u F l).Nonempty := ⟨y,incoming r q⟩
  refine ⟨?_,deep r t.swap a⟩
  rcases route r t.swap a with ⟨z,_⟩|⟨_,w⟩
  · exact z
  have := shallow r t.swap.flip a w
  have := deep r t.flip.swap b
  omega

lemma apart (t : Trio i j l) (d : depth k M i = 1) :
    Disjoint (M i i) (M j j) := by
  obtain ⟨x,p,w⟩ := both r t d
  have hx := (forced r t d).1 (incoming r w)
  refine disjoint_left.mpr fun y a c ↦ ?_
  have no : ¬ wants u M i j {y} := fun z ↦ disjoint_left.mp (away r j) (incoming r z) c
  have z := (claim r t (singleton_subset_iff.mpr a)
    ((ncard_singleton _).trans d.symm)).resolve_left no
  have neq : x ≠ y := fun e ↦ no (e ▸ w)
  have lim := block r t ((r.h.row j).base i) w z
    ((sep (r.h.row j).part.1 t.il).mono_right (singleton_subset_iff.mpr hx))
    ((sep (r.h.row j).part.1 t.ij).mono_right (singleton_subset_iff.mpr c))
    (disjoint_singleton.mpr neq)
  rw [ncard_singleton,ncard_singleton] at lim
  have := t.swap.total (r.h.row j).part
  have := big r j
  have := cost r j l
  have := r.budget
  omega

lemma few (t : Trio i j l) (d : depth k M i = 1) : (hot u F j).ncard ≤ 1 := by
  have a := apart r t d
  obtain ⟨p,g⟩ := forced r t d
  have sum := ncard_le_card (M i i ∪ M j j)
  rw [ncard_union_eq a,big r i,big r j,d] at sum
  have := r.cap
  have e : M i i ∪ M j j = univ :=
    eq_of_subset_of_ncard_le (subset_univ _) (by
      rw [ncard_univ,ncard_union_eq a,big r i,big r j,d]; omega)
  have sub : M j i ⊆ M i i := by
    intro x b
    have z : x ∈ M i i ∪ M j j := by rw [e]; trivial
    exact z.resolve_right fun c ↦ t.ij ((r.h.row j).part.1 b c)
  have ld : k ≤ (M j i).ncard := by
    by_contra! v
    obtain ⟨x,h,n⟩ := escapes r ((r.h.row j).base i) (by rw [big r i,d]; omega)
    exact n (sub h)
  have := t.swap.total (r.h.row j).part
  have := big r j
  exact (ncard_le_ncard p).trans (by omega)

lemma no_shallow (t : Trio i j l) (d : depth k M i = 1) : False := by
  have sub : M i i ⊆ hot u F j ∪ hot u F l := by
    intro x a
    exact (claim r t (singleton_subset_iff.mpr a) ((ncard_singleton _).trans d.symm)).imp
      (incoming r) (incoming r)
  have cnt := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  rw [big r i,d] at cnt
  have := few r t d
  have := few r t.flip d
  have := r.budget
  omega

lemma no_hot (t : Trio i j l) (a : (hot u F i).Nonempty) : False := by
  rcases route r t a with ⟨_,w⟩|⟨_,w⟩
  · exact no_shallow r t.swap (shallow r t a w)
  exact no_shallow r t.flip.swap (shallow r t.flip a w)

end FairMany.Triad
