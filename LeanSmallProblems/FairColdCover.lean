module

public import LeanSmallProblems.FairColdReach

/-! A single size constraint on any disjoint family augmenting a
maximum matching of individually acceptable goods. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

variable [Finite I]

lemma enough_people [Nonempty I] {t : ℕ} (e : S.ncard = t) (d : Disjoint S T)
    (v : Nat.card I ≤ t + T.ncard + 1) :
    ∃ i, (S ∪ T)ᶜ ⊆ ({i} : Set I) := by
  have c := ncard_add_ncard_compl (S ∪ T)
  rw [ncard_union_eq d,e] at c
  by_cases h : (S ∪ T)ᶜ.Nonempty
  · obtain ⟨i,y⟩ := h
    have a : (S ∪ T)ᶜ.ncard ≤ 1 := by omega
    exact ⟨i,fun _ w ↦ (ncard_le_one (by toFinite_tac)).mp a _ w _ y⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ⟨i,fun _ w ↦ False.elim (h ⟨_,w⟩)⟩

lemma singles [Finite G] (x : Feasible X) (g : Meets u F X) :
    Nat.card I ≤ (hot u F).ncard + (Big X).ncard := by
  classical
  let T := (Big X)ᶜ
  have pick (l : ↥T) : ∃ a, X l.val = {a} := ncard_eq_one.mp (by
    by_contra c
    exact l.property c)
  choose f e using pick
  have w (l : ↥T) : f l ∈ X l.val := by rw [e]; exact rfl
  have inj : Function.Injective f := fun l j d ↦ Subtype.ext (x (w l) (d.symm ▸ w j))
  have v : range f ⊆ hot u F := by
    rintro _ ⟨l,rfl⟩
    exact ⟨l.val,mem_univ _,by rw [← e l]; exact g _⟩
  have r := ncard_le_ncard v
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at r
  have := ncard_add_ncard_compl (Big X)
  unfold T at r
  omega

variable [Finite G]

theorem lower_hot (v : ∀ j, u j ∅ < u j (F j)) (x : Large u F k i X) :
    Nat.card I + Nat.card I + k ≤ Nat.card G + (hot u F).ncard := by
  have e := x.size
  have z := Space.stock v x.part.1 x.base (i := i)
    (show (X i).ncard ≠ 1 by omega)
  have := singles x.part.1 x.base
  omega

theorem cover [Nonempty I] (l : Cap u F h) (c : ∀ j, Enough u F j b)
    (m : Avoid u F T) (f : Feasible Y) (p : ∀ j ∈ T, u j (F j) ≤ u j (Y j))
    (s : ∀ j ∈ T, Y j ⊆ A) (a : A ⊆ cold u F)
    (v : Nat.card I ≤ (hot u F).ncard + T.ncard + 1) :
    Nat.card G ≤ (hot u F).ncard + A.ncard + b + h := by
  obtain ⟨S,X,x,d⟩ := m
  obtain ⟨i,w⟩ := enough_people x.size d v
  exact combine l c x f p s a w

theorem empty_cover (l : Cap u F h) (c : ∀ j, Enough u F j b)
    (v : ∀ j, u j ∅ < u j (F j)) (g : ∀ j, Short u F j) (i : I)
    (n : Nat.card I ≤ (hot u F).ncard + 1) :
    Nat.card G ≤ (hot u F).ncard + b + h := by
  let : Nonempty I := ⟨i⟩
  obtain ⟨S,X,x,_⟩ := match_all v g i
  have a : Avoid u F ∅ := ⟨S,X,x,disjoint_empty _⟩
  have := cover l c a x.feasible (fun _ q ↦ False.elim q)
    (A := ∅) (fun _ q ↦ False.elim q) (empty_subset _) (by simpa)
  simpa using this

theorem two_cover (l : Cap u F h) (c : ∀ j, Enough u F j b)
    (m : Avoid u F {i,q}) (e : i ≠ q)
    (p : u i (F i) ≤ u i A) (w : u q (F q) ≤ u q B)
    (a : A ⊆ cold u F) (t : B ⊆ cold u F) (z : Disjoint A B)
    (n : Nat.card I ≤ (hot u F).ncard + 3) :
    Nat.card G ≤ (hot u F).ncard + A.ncard + B.ncard + b + h := by
  classical
  let : Nonempty I := ⟨i⟩
  let Y (j) := if j = i then A else if j = q then B else ∅
  have locate (j) (g) (d : g ∈ Y j) : (j = i ∧ g ∈ A) ∨ (j = q ∧ g ∈ B) := by
    by_cases r : j = i
    · exact Or.inl ⟨r,by simpa [Y,r] using d⟩
    by_cases w : j = q
    · exact Or.inr ⟨w,by simpa [Y,w,e.symm] using d⟩
    simp [Y,r,w] at d
  rw [Nat.add_assoc (hot u F).ncard A.ncard,← ncard_union_eq z]
  refine cover l c m (Y := Y) ?_ ?_ ?_ (union_subset a t) ?_
  · intro j l g d f
    rcases locate _ _ d with ⟨rfl,r⟩|⟨rfl,r⟩ <;> rcases locate _ _ f with ⟨rfl,b⟩|⟨rfl,b⟩
    · rfl
    · exact False.elim (disjoint_left.mp z r b)
    · exact False.elim (disjoint_left.mp z b r)
    · rfl
  · rintro j (rfl|rfl)
    · simpa [Y] using p
    · simpa [Y,e.symm] using w
  · intro j _ g d
    exact (locate _ _ d).imp And.right And.right
  rw [ncard_pair e]
  omega

end FairMany.Cold
