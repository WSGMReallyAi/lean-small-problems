module

public import LeanSmallProblems.FairColdCost

/-! Match all goods that can pay someone on their own, together
with disjoint payments from the remaining goods. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

structure Match (u : I → Set G → R) (F : I → Set G) (S : Set I) (X : I → Set G) :
    Prop where
  feasible : Feasible X
  pay : ∀ i ∈ S, u i (F i) ≤ u i (X i)
  size : S.ncard = (hot u F).ncard
  part : ∀ i, X i ⊆ hot u F

variable [Finite G]

theorem paid (l : Cap u F h) (c : Enough u F i b)
    (x : Omit u F i X) (g : ∀ j, j ≠ i → X j ⊆ A) :
    Nat.card G ≤ A.ncard + b + h := by
  have d : Aᶜ ⊆ pool X i := by
    intro a y
    by_cases t : a ∈ X i
    · exact Or.inl t
    right
    intro j w
    by_cases e : j = i
    · exact t (e ▸ w)
    exact y (g j e w)
  have := (ncard_le_ncard d).trans (limit l c x)
  have := ncard_add_ncard_compl A
  omega

variable [Finite I]

def Avoid (u : I → Set G → R) (F : I → Set G) (D : Set I) :=
  ∃ S X, Match u F S X ∧ Disjoint S D

omit [Finite I] [Finite G] in
theorem avoid (y : Meets u F Y)
    (t : ∀ a ∈ hot u F, ∃ j ∉ D, Y j = {a}) : Avoid u F D := by
  classical
  let P := hot u F
  have pick (a : ↥P) : ∃ j, j ∉ D ∧ Y j = {a.val} := t _ a.property
  choose f n e using pick
  have inj : Function.Injective f := fun l j v ↦ Subtype.ext
    (singleton_eq_singleton_iff.mp ((e l).symm.trans ((congrArg Y v).trans (e j))))
  let X (i : I) := {a | ∃ z : ↥P, f z = i ∧ z.val = a}
  have eq (a : ↥P) : X (f a) = {a.val} := by
    ext b
    constructor
    · rintro ⟨z,p,rfl⟩
      exact congrArg Subtype.val (inj p)
    exact fun h ↦ ⟨a,rfl,(mem_singleton_iff.mp h).symm⟩
  refine ⟨range f,X,⟨?_,?_,?_,?_⟩,?_⟩
  · rintro i j a ⟨z,d,w⟩ ⟨l,b,c⟩
    exact d.symm.trans ((congrArg f (Subtype.ext (w.trans c.symm))).trans b)
  · rintro _ ⟨a,rfl⟩
    rw [eq,← e]
    exact y _
  · rw [ncard_range_of_injective inj,Nat.card_coe_set_eq]
  · rintro i a ⟨z,_,rfl⟩
    exact z.property
  rw [disjoint_left]
  rintro _ ⟨a,rfl⟩
  exact n a

omit [Finite G] in
theorem match_all (v : ∀ i, u i ∅ < u i (F i)) (g : ∀ i, Short u F i) (q : I) :
    ∃ S X, Match u F S X ∧ q ∉ S := by
  obtain ⟨_,Y,y,t⟩ := Space.net v (g q)
  have p : Avoid u F {q} := by
    apply avoid y
    rintro a ⟨i,_,w⟩
    obtain ⟨j,_,b,r⟩ := t i (g i) a w
    exact ⟨j,b,r⟩
  obtain ⟨S,X,x,d⟩ := p
  exact ⟨S,X,x,disjoint_singleton_right.mp d⟩

omit [Finite I] in
theorem combine (l : Cap u F h) (c : ∀ i, Enough u F i b) (x : Match u F S X)
    (y : Feasible Y) (p : ∀ i ∈ T, u i (F i) ≤ u i (Y i))
    (g : ∀ i ∈ T, Y i ⊆ A) (a : A ⊆ cold u F)
    (s : (S ∪ T)ᶜ ⊆ {i}) :
    Nat.card G ≤ (hot u F).ncard + A.ncard + b + h := by
  classical
  let W (j) := if j ∈ T then Y j else X j
  have t (j) (v : j ∉ T) : W j ⊆ hot u F := by simp only [W,ite_eq_right v]; exact x.part j
  have r (j) (v : j ∈ T) : W j ⊆ A := by simp only [W,ite_eq_left v]; exact g _ v
  have f : Feasible W := by
    intro j p z w e
    by_cases v : j ∈ T
    · by_cases n : p ∈ T
      · simp only [W,ite_eq_left v,ite_eq_left n] at w e
        exact y w e
      exact False.elim (a (r _ v w) (t _ n e))
    by_cases n : p ∈ T
    · exact False.elim (a (r _ n e) (t _ v w))
    simp only [W,ite_eq_right v,ite_eq_right n] at w e
    exact x.feasible w e
  have pay : Omit u F i W := by
    refine ⟨f,fun j e ↦ ?_⟩
    by_cases v : j ∈ T
    · simp [W,v,p j v]
    have o : j ∈ S := by
      by_contra q
      exact e (s (show j ∈ (S ∪ T)ᶜ from fun y ↦ y.elim q v))
    simp [W,v,x.pay j o]
  have d' : Disjoint (hot u F) A := disjoint_left.mpr fun _ w q ↦ a q w
  rw [← ncard_union_eq d']
  apply paid l (c i) pay
  intro j _
  by_cases u' : j ∈ T
  · exact (r j u').trans subset_union_right
  exact (t j u').trans subset_union_left

theorem combine_one (l : Cap u F h) (c : ∀ i, Enough u F i b)
    (v : ∀ i, u i ∅ < u i (F i)) (g : ∀ i, Short u F i)
    (p : u q (F q) ≤ u q A) (a : A ⊆ cold u F)
    (n : Nat.card I ≤ (hot u F).ncard + 2) :
    Nat.card G ≤ (hot u F).ncard + A.ncard + b + h := by
  classical
  obtain ⟨S,X,x,d⟩ := match_all v g q
  have r : (S ∪ {q})ᶜ.ncard ≤ 1 := by
    have t := ncard_add_ncard_compl (S ∪ {q})
    rw [ncard_union_eq (disjoint_singleton_right.mpr d),ncard_singleton,x.size] at t
    omega
  have y : ∃ i, (S ∪ {q})ᶜ ⊆ {i} := by
    by_cases z : (S ∪ {q})ᶜ.Nonempty
    · obtain ⟨i,w⟩ := z
      exact ⟨i,fun _ t ↦ (ncard_le_one (by toFinite_tac)).mp r _ t _ w⟩
    exact ⟨q,fun _ t ↦ False.elim (z ⟨_,t⟩)⟩
  obtain ⟨i,s⟩ := y
  let Y (j) := if j = q then A else ∅
  refine combine l c x (Y := Y) ?_ ?_ ?_ a (T := {q}) s
  · intro j i z w e
    have t (l) (p : z ∈ Y l) : l = q := by
      by_contra n
      simp [Y,n] at p
    exact (t _ w).trans (t _ e).symm
  · rintro _ (rfl : _ = q); simp [Y,p]
  rintro _ (rfl : _ = q); simp [Y]

end FairMany.Cold
