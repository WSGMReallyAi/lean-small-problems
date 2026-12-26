module

public import LeanSmallProblems.FairColdBlock

/-! A packing lemma for arbitrary arity. Outside every chosen package,
if a third disjoint colour cannot occur, all other disjoint packages
are forced to have one and the same colour. -/
@[expose] public section
namespace FairMany.Packing
open Set

variable {I G : Type*} {P : I → Set G → Prop} {i j q : I} {A B C : Set G} {r : ℕ}

def Three (P : I → Set G → Prop) :=
  ∃ i j q A B C, P i A ∧ P j B ∧ P q C ∧ i ≠ j ∧ i ≠ q ∧ j ≠ q ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C

/-- The first condition lets us avoid one colour and a small forbidden set.
The second lets us avoid two colours without a forbidden set. -/
structure Spread (P : I → Set G → Prop) (r : ℕ) : Prop where
  size : ∀ i A, P i A → A.ncard ≤ r
  fresh : ∀ i (Z : Set G), Z.ncard < 3 * r → ∃ j A, P j A ∧ i ≠ j ∧ Disjoint Z A
  other : ∀ i j, i ≠ j → ∃ q A, P q A ∧ i ≠ q ∧ j ≠ q

variable [Finite G]

lemma Spread.unique (v : Spread P r) (n : ¬ Three P) (a : P i A)
    (b : P j B) (c : P q C) (e : i ≠ j) (f : i ≠ q)
    (s : Disjoint A B) (t : Disjoint A C) : j = q := by
  by_contra w
  have z : ¬ Disjoint B C := fun d ↦ n ⟨i,j,q,A,B,C,a,b,c,e,f,w,s,t,d⟩
  have h := (ncard_pos (by toFinite_tac)).mpr (not_disjoint_iff_nonempty_inter.mp z)
  have := ncard_union_add_ncard_inter B C
  have := ncard_union_le A (B ∪ C)
  have := v.size _ _ a
  have := v.size _ _ b
  have := v.size _ _ c
  obtain ⟨p,D,d,g,u⟩ := v.fresh i (A ∪ (B ∪ C)) (by omega)
  rw [disjoint_union_left,disjoint_union_left] at u
  by_cases l : j = p
  · exact n ⟨i,q,p,A,C,D,a,c,d,f,g,fun y ↦ w (l.trans y.symm),t,u.1,u.2.2⟩
  exact n ⟨i,j,p,A,B,D,a,b,d,e,g,l,s,u.1,u.2.1⟩

theorem Spread.three [Nonempty I] (v : Spread P r) (h : 0 < r) : Three P := by
  by_contra n
  obtain ⟨l⟩ := (inferInstance : Nonempty I)
  obtain ⟨i,A,a,_,_⟩ := v.fresh l ∅ (by simp; omega)
  have := v.size _ _ a
  obtain ⟨j,B,b,e,s⟩ := v.fresh i A (by omega)
  obtain ⟨q,C,c,f,g⟩ := v.other _ _ e
  have := v.size _ _ c
  have := ncard_union_le A C
  obtain ⟨p,D,d,z,t⟩ := v.fresh i (A ∪ C) (by omega)
  obtain ⟨m,E,w,y,o⟩ := v.fresh j (A ∪ C) (by omega)
  rw [disjoint_union_left] at t o
  have jp := v.unique n a b d e z s t.1
  have im : i = m := by
    by_contra k
    exact y (v.unique n a b w e k s o.1)
  have pm := v.unique n c d w (g.symm.trans_eq jp) (f.symm.trans_eq im) t.2 o.2
  exact e (im.trans (jp.trans pm).symm)

end FairMany.Packing
