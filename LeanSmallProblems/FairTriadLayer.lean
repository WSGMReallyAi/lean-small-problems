module

public import LeanSmallProblems.FairTriadCut

/-! The minimum paying layer cannot be of size two or more. -/
@[expose] public section
namespace FairMany.Triad
open Set Growing
variable {I G R : Type*} [LinearOrder R] [Finite G] {u : I → Set G → R}
  {F : I → Set G} {M : I → I → Set G} {k b : ℕ} {i j l : I} {X P : Set G}

variable (r : Rows u k b F M) (two : 2 ≤ b)
include r two

lemma reduced (t : Trio i j l) (p : P ⊆ M i i) (w : allWant u M k i j P) :
    depth k M j + P.ncard ≤ (M i i).ncard + 1 := by
  obtain ⟨_,_,a⟩ := bounds r t
  have := (bounds r t).1
  have := (bounds r t.swap).1
  have := big r i
  have := big r j
  have := count_cut r p w (by omega) (by omega) t.ij
  have := r.cap
  omega

/-- Every minimum paying package has exactly one good outside its
owner's failed bundle. A different row has residual size exactly b. -/
lemma border (t : Trio i j l) (pay : u i (F i) ≤ u i X) (z : X.ncard = b) :
    (X \ M i i).ncard = 1 ∧ ∃ q, depth k M q = b := by
  let B := M i i
  let P := B \ X
  have sub : P ⊆ M i i := sdiff_subset
  have size := big r i
  obtain ⟨e,h,_⟩ := bounds r t
  have low := (bounds r t.swap).1
  have low' := (bounds r t.flip.swap).1
  have k3 := r.budget
  obtain ⟨x,a,f⟩ := escapes r pay (by omega)
  have pos := (ncard_pos (s := X \ M i i) (by toFinite_tac)).mpr ⟨x,a,f⟩
  have eq := ncard_inter_add_ncard_sdiff_eq_ncard (M i i) X
  have eq' := ncard_inter_add_ncard_sdiff_eq_ncard X (M i i)
  rw [inter_comm] at eq'
  change (M i i ∩ X).ncard + P.ncard = _ at eq
  have one : (X \ M i i).ncard = 1 := by
    by_contra ne
    have := t.total (r.h.row i).part
    have := cost r i j
    have := cost r i l
    rcases one_colour r t pay sub (disjoint_left.mpr fun _ y w ↦ w.2 y)
        (by omega) (by omega) with g|g
    · have := reduced r two t sub g
      omega
    have := reduced r two t.flip sub g
    omega
  refine ⟨one,?_⟩
  have split : allWant u M k i j P ∨ allWant u M k i l P := by
    have only (y) (v : y ∈ X) (o : y ∉ M i i) : y = x :=
      ncard_le_one_iff_subsingleton.mp one.le ⟨v,o⟩ ⟨a,f⟩
    have aux (j) (ne : i ≠ j) (v : x ∈ M i j) (A) (c : layerAt P (depth k M i) A) :
        ¬ wants u M i j A := by
      intro w
      have loc : X ⊆ M i i ∪ M i j :=
        fun y yx ↦ or_iff_not_imp_left.mpr fun yb ↦ (only y yx yb).symm ▸ v
      have := c.2
      obtain ⟨_,g,m⟩ := (r.h.row i).intercept r.strict ne pay loc
        (c.1.trans sub) (le_of_lt w) (by omega)
      exact (c.1 g).2 m
    have all : x ∈ M i i ∪ (M i j ∪ M i l) := by rw [t.cover (r.h.row i).part]; trivial
    rcases all.resolve_left f with y|y
    · exact .inr fun A c ↦ (claim r t (c.1.trans sub) c.2).resolve_left (aux j t.ij y A c)
    exact .inl fun A c ↦ (claim r t (c.1.trans sub) c.2).resolve_right (aux l t.il y A c)
  rcases split with g|g
  · have := reduced r two t sub g
    exact ⟨j,by omega⟩
  have := reduced r two t.flip sub g
  exact ⟨l,by omega⟩

omit r two in
lemma half (P B : Set G) {a : ℕ} (h : 2 * a ≤ P.ncard + 1) :
    ∃ T ⊆ P, a ≤ T.ncard ∧ (T ⊆ B ∨ Disjoint T B) := by
  have := ncard_inter_add_ncard_sdiff_eq_ncard P B
  by_cases s : a ≤ (P ∩ B).ncard
  · exact ⟨P ∩ B,inter_subset_left,s,.inl inter_subset_right⟩
  exact ⟨P \ B,sdiff_subset,by omega,.inr (disjoint_left.mpr fun _ h ↦ h.2)⟩

/-- Split a b-residual row by membership in the other two large
bundles. One cell has b goods, contradicting the one-good boundary. -/
lemma four_cells (t : Trio i j l) (z : depth k M i = b) : False := by
  have := big r i
  have := (bounds r t).2.1
  obtain ⟨T,a,c,e⟩ := half (M i i) (M j j) (a := 2 * b - 1) (by omega)
  obtain ⟨U,f,g,h⟩ := half T (M l l) (a := b) (by omega)
  obtain ⟨A,v,s⟩ := exists_subset_card_eq g
  have out (q : I) (w : wants u M i q A) (d : A ⊆ M q q ∨ Disjoint A (M q q))
      (p : ∃ y z, Trio q y z) : False := by
    obtain ⟨y,z,big⟩ := p
    have eq := (border r two big (((r.h.row i).base q).trans (le_of_lt w)) s).1
    rcases d with h|h
    · rw [sdiff_eq_empty.mpr h,ncard_empty] at eq
      omega
    rw [show A \ M q q = A from Subset.antisymm sdiff_subset
      (fun _ x ↦ ⟨x,disjoint_left.mp h x⟩),s] at eq
    omega
  rcases claim r t (v.trans (f.trans a)) (s.trans z.symm) with w|w
  · apply out j w _ ⟨_,_,t.swap⟩
    exact e.imp (fun b ↦ v.trans (f.trans b)) (fun b ↦ b.mono_left (v.trans f))
  apply out l w _ ⟨_,_,t.flip.swap⟩
  exact h.imp (fun b ↦ v.trans b) (fun b ↦ b.mono_left v)

end FairMany.Triad
