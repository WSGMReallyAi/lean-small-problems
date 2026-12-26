module

public import LeanSmallProblems.FairTriadLayer

/-! Propagating singletons across the three rows. -/
@[expose] public section
namespace FairMany.Triad
open Set Growing
variable {I G R : Type*} [LinearOrder R] [Finite G] {u : I → Set G → R}
  {F : I → Set G} {M : I → I → Set G} {k : ℕ} {i j l : I} {x : G}

def hot (u : I → Set G → R) (F : I → Set G) (i : I) :=
  {x | u i (F i) ≤ u i {x}}

def arrow (u : I → Set G → R) (M : I → I → Set G) (k : ℕ) (i j : I) :=
  depth k M i = 1 ∧ ∀ x ∈ M i i, wants u M i j {x}

variable (r : Rows u k 1 F M)
include r

lemma away (i : I) : Disjoint (hot u F i) (M i i) := by
  refine disjoint_left.mpr fun x a b ↦ ?_
  have := big r i
  have := r.budget
  obtain ⟨y,e,f⟩ := escapes r (i := i) (X := {x}) a (by rw [ncard_singleton]; omega)
  exact f (mem_singleton_iff.mp e ▸ b)

lemma below (w : allWant u M k i j (M i i)) : u i (M i j) < u i (F i) := by
  have := big r i
  have := r.budget
  obtain ⟨A,a,c⟩ := exists_subset_card_eq (by omega : depth k M i ≤ (M i i).ncard)
  exact (r.h.row i).separate r.strict a (w A ⟨a,c⟩) (by omega)

/-- A holder of a hot good cannot claim any residual. Thus all
hot goods must be with the same holder. -/
lemma route (t : Trio i j l) (a : (hot u F i).Nonempty) :
    (hot u F i ⊆ M i l ∧ allWant u M k i j (M i i)) ∨
    (hot u F i ⊆ M i j ∧ allWant u M k i l (M i i)) := by
  have some (x) (h : x ∈ hot u F i) : x ∈ M i j ∨ x ∈ M i l := by
    have z : x ∈ M i i ∪ (M i j ∪ M i l) := by rw [t.cover (r.h.row i).part]; trivial
    exact z.resolve_left (disjoint_left.mp (away r i) h)
  have ban (q) (x) (h : x ∈ hot u F i) (m : x ∈ M i q) :
      ∀ A, layerAt (M i i) (depth k M i) A → ¬ wants u M i q A := by
    rintro A ⟨b,c⟩ w
    have := big r i
    have := r.budget
    exact ((r.h.row i).separate r.strict b w (by omega)).not_ge
      (le_trans h ((r.strict i).monotone (singleton_subset_iff.mpr m)))
  have := big r i
  obtain ⟨A,b,c⟩ := exists_subset_card_eq (by omega : depth k M i ≤ (M i i).ncard)
  obtain ⟨x,h⟩ := a
  rcases claim r t b c with z|z
  · have f : hot u F i ⊆ M i l := fun y v ↦
      (some y v).resolve_left fun p ↦ ban j y v p A ⟨b,c⟩ z
    exact .inl ⟨f,fun B d ↦ (claim r t d.1 d.2).resolve_right (ban l x h (f h) B d)⟩
  have f : hot u F i ⊆ M i j := fun y v ↦
    (some y v).resolve_right fun p ↦ ban l y v p A ⟨b,c⟩ z
  exact .inr ⟨f,fun B d ↦ (claim r t d.1 d.2).resolve_left (ban j x h (f h) B d)⟩

omit r [Finite G] in
lemma to_arrow (d : depth k M i = 1) (w : allWant u M k i j (M i i)) :
    arrow u M k i j :=
  ⟨d,fun x h ↦ w {x} ⟨singleton_subset_iff.mpr h,(ncard_singleton _).trans d.symm⟩⟩

omit r [Finite G] in
lemma to_all (a : arrow u M k i j) : allWant u M k i j (M i i) := by
  rintro A ⟨p,c⟩
  obtain ⟨x,rfl⟩ := ncard_eq_one.mp (c.trans a.1)
  exact a.2 x (p rfl)

omit [Finite G] in
lemma receives (a : arrow u M k i j) : M i i ⊆ hot u F j :=
  fun x p ↦ ((r.h.row i).base j).trans (le_of_lt (a.2 x p))

lemma next (t : Trio i j l) (a : arrow u M k i j) :
    arrow u M k j i ∨ arrow u M k j l := by
  have n := big r i
  rw [a.1] at n
  have hi := receives r a
  have ne := ((ncard_pos (s := M i i) (by toFinite_tac)).mp (by omega)).mono hi
  have z := bounds r t.swap
  have y := bounds r t.swap.flip
  rcases route r t.swap ne with ⟨p,w⟩|⟨p,w⟩
  · have := ncard_le_ncard (hi.trans p)
    exact .inl (to_arrow (by omega) w)
  have := ncard_le_ncard (hi.trans p)
  exact .inr (to_arrow (by omega) w)

lemma backtrack (t : Trio i j l) (a : arrow u M k i j) (b : arrow u M k j i) : False := by
  have eq (i j l) (t : Trio i j l) (a : arrow u M k i j) (b : arrow u M k j i) :
      M j j = M i l := by
    have low := below r (to_all a)
    have inc : M j j ⊆ M i l := by
      intro x h
      have g := receives r b h
      have z : x ∈ M i i ∪ (M i j ∪ M i l) := by rw [t.cover (r.h.row i).part]; trivial
      rcases z.resolve_left (disjoint_left.mp (away r i) g) with e|e
      · exact False.elim (low.not_ge (le_trans g
          ((r.strict i).monotone (singleton_subset_iff.mpr e))))
      exact e
    have := bounds r t.flip
    rw [a.1] at this
    exact eq_of_subset_of_ncard_le inc (by rw [big r j,b.1]; omega)
  have p := eq i j l t a b
  have q := eq j i l t.swap b a
  have inc : M j i ⊆ M i j := by
    intro x h
    have z : x ∈ M i i ∪ (M i j ∪ M i l) := by rw [t.cover (r.h.row i).part]; trivial
    rw [q,← p] at z
    exact (z.resolve_left (fun y ↦ t.il ((r.h.row j).part.1 h y))).resolve_right
      fun y ↦ t.ij ((r.h.row j).part.1 h y)
  exact (below r (to_all a)).not_ge (((r.h.row j).base i).trans ((r.strict i).monotone inc))

lemma no_arrow (t : Trio i j l) (a : arrow u M k i j) : False := by
  have b := (next r t a).resolve_left (backtrack r t a)
  have c := (next r t.swap.flip b).resolve_left (backtrack r t.swap.flip b)
  have ij := (away r j).mono_left (receives r a)
  have jl := (away r l).mono_left (receives r b)
  have li := (away r i).mono_left (receives r c)
  have sep : Disjoint (M i i ∪ M j j) (M l l) :=
    disjoint_left.mpr fun _ v w ↦ v.elim (fun z ↦ disjoint_left.mp li w z)
      (fun z ↦ disjoint_left.mp jl z w)
  have lim := ncard_le_card (M i i ∪ M j j ∪ M l l)
  rw [ncard_union_eq sep,ncard_union_eq ij,big r i,big r j,big r l,a.1,b.1,c.1] at lim
  have := r.cap
  have := r.budget
  omega

lemma deep (t : Trio i j l) (a : (hot u F i).Nonempty) : 2 ≤ depth k M i := by
  have := bounds r t
  by_contra! e
  rcases route r t a with ⟨_,w⟩|⟨_,w⟩
  · exact no_arrow r t (to_arrow (by omega) w)
  exact no_arrow r t.flip (to_arrow (by omega) w)

end FairMany.Triad
