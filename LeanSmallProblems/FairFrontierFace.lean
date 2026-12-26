module

public import LeanSmallProblems.FairFrontierCut

/-! For a set S of prescribed strict improvements the obstruction is an
exact integer inequality. The number of coordinates still at their floor
is charged against the number of unassigned goods, simultaneously for
all partial assignments at a single efficient point. -/
@[expose] public section
namespace FairMany.Front
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {E : Policy I G} {K : I → ℕ} {F H X Y W : I → Set G} {b : ℕ} {S : Set I}

def Improves (u : I → Set G → R) (F W : I → Set G) (S : Set I) :=
  ∀ i ∈ S, u i (F i) < u i (W i)

def ties (u : I → Set G → R) (F W : I → Set G) (S : Set I) :=
  {i ∈ S | u i (W i) ≤ u i (F i)}

def supports (u : I → Set G → R) (F : I → Set G) (S : Set I) :=
  ∃ W, Feasible W ∧ Meets u F W ∧ Improves u F W S

structure Face (u : I → Set G → R) (E : Policy I G) (b : ℕ) (F : I → Set G)
    (S : Set I) (Y : I → Set G) : Prop where
  part : Partitioned Y
  po : Efficient u Y
  base : Meets u F Y
  up : Improves u F Y S
  witness : ∃ W, Move u E b F Y W
  stop : ∀ W, Move u E b F Y W → ¬ Improves u F W S

lemma Face.hit (p : Face u E b F S Y) (w : Move u E b F Y W) :
    ∃ i ∈ S ∩ E Y, u i (W i) = u i (F i) := by
  have n := p.stop W w
  unfold Improves at n
  push Not at n
  obtain ⟨i,z,a⟩ := n
  exact ⟨i,⟨z,by_contradiction fun h ↦ (p.up i z).not_ge ((w.keep i h).trans a)⟩,
    a.antisymm (w.paid i)⟩

variable [Finite G]

/-- Raise all designated coordinates to their next attainable personal values.
The bundles representing these values need not be pairwise disjoint. -/
lemma next (a : supports u F S) : ∃ H, Meets u F H ∧ Improves u F H S ∧
    ∀ W, Meets u F W → (Meets u H W ↔ Improves u F W S) := by
  classical
  obtain ⟨X,_,_,x⟩ := a
  have step (i : I) : ∃ A, u i (F i) ≤ u i A ∧ (i ∈ S → u i (F i) < u i A) ∧
      ∀ B, u i (F i) ≤ u i B → (i ∈ S → u i (F i) < u i B) → u i A ≤ u i B := by
    by_cases e : i ∈ S
    · obtain ⟨A,m,p⟩ := Set.Finite.exists_minimalFor (u i)
        {A | u i (F i) < u i A} (by toFinite_tac) ⟨_,x i e⟩
      change u i (F i) < u i A at m
      exact ⟨A,m.le,fun _ ↦ m,fun B _ h ↦ le_of_not_gt fun v ↦
        v.not_ge (p (j := B) (h e) v.le)⟩
    exact ⟨F i,le_rfl,fun z ↦ (e z).elim,fun _ h _ ↦ h⟩
  choose H g t m using step
  exact ⟨H,g,t,fun _ y ↦ ⟨fun h i e ↦ (t i e).trans_le (h i),fun q i ↦ m i _ (y i) (q i)⟩⟩

theorem Peak.face (p : Peak u E b F) (s : S.Nonempty) (a : supports u F S) :
    ∃ Y, Face u E b F S Y := by
  obtain ⟨H,h,t,z⟩ := next a
  obtain ⟨X,x,f,g⟩ := a
  obtain ⟨i,r⟩ := s
  obtain ⟨Y,y⟩ := p.cut h ⟨X,x,(z X f).mpr g⟩ ⟨i,t i r⟩
  refine ⟨Y,y.part,y.po,fun j ↦ (h j).trans (y.higher j),fun j v ↦
    (t j v).trans_le (y.higher j),y.witness,?_⟩
  intro W w a
  obtain ⟨j,_,n⟩ := y.loss W w
  exact n.not_ge ((z W w.paid).mpr a j)

variable [Finite I]

lemma boost_reserve (hu : ∀ i, StrictMono (u i)) (f : Feasible W)
    (room : S.ncard + b ≤ (Free W).ncard) :
    ∃ X, Feasible X ∧ Meets u W X ∧ Improves u W X S ∧ b ≤ (Free X).ncard := by
  classical
  obtain ⟨X,x,g,v,e,t⟩ := boost f hu S (by omega)
  have choose (i : S) : ∃ z ∈ Free W, X i = insert z (W i) := t i i.property
  choose z _ h using choose
  have sub : Free W \ range z ⊆ Free X := by
    rintro y ⟨p,q⟩ j a
    by_cases b : j ∈ S
    · rw [h ⟨j,b⟩] at a
      exact (mem_insert_iff.mp a).elim (fun o ↦ q ⟨⟨j,b⟩,o.symm⟩) (p j)
    exact p j (e j b ▸ a)
  have n := ncard_le_ncard sub
  have r := ncard_image_le (s := univ) (f := z)
  rw [image_univ,ncard_univ,Nat.card_coe_set_eq] at r
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Free W) (range z)
  have := ncard_le_ncard (inter_subset_right (s := Free W) (t := range z))
  exact ⟨X,x,g,v,by omega⟩

theorem discount (hu : ∀ i, StrictMono (u i)) :
    (∃ X, Move u E b F Y X ∧ Improves u F X S) ↔
    ∃ W, Move u E 0 F Y W ∧ b + (ties u F W S).ncard ≤ (Free W).ncard := by
  constructor
  · rintro ⟨X,x,v⟩
    have e : ties u F X S = ∅ := eq_empty_of_forall_notMem fun i p ↦ (v i p.1).not_ge p.2
    exact ⟨X,⟨x.feasible,Nat.zero_le _,x.paid,x.keep⟩,by simpa [e] using x.spare⟩
  rintro ⟨W,w,q⟩
  obtain ⟨X,x,h,g,t⟩ := boost_reserve hu w.feasible (S := ties u F W S) (b := b) (by omega)
  refine ⟨X,⟨x,t,fun i ↦ (w.paid i).trans (h i),fun i e ↦ (w.keep i e).trans (h i)⟩,?_⟩
  intro i e
  rcases lt_or_ge (u i (F i)) (u i (W i)) with n|n
  · exact n.trans_le (h i)
  exact (w.paid i).trans_lt (g i ⟨e,n⟩)

theorem Face.bound (p : Face u E b F S Y) (hu : ∀ i, StrictMono (u i))
    (w : Move u E 0 F Y W) : (Free W).ncard < b + (ties u F W S).ncard :=
  lt_of_not_ge fun r ↦ by
    obtain ⟨X,x,g⟩ := (discount hu).mpr ⟨W,w,r⟩
    exact p.stop X x g

theorem Face.count (p : Face u E b F S Y) (hu : ∀ i, StrictMono (u i))
    (w : Move u E 0 F Y W) : (Free W).ncard < b + (S ∩ E Y).ncard := by
  have sub : ties u F W S ⊆ S ∩ E Y := fun i v ↦ ⟨v.1,
    by_contradiction fun h ↦ (p.up i v.1).not_ge ((w.keep i h).trans v.2)⟩
  exact (p.bound hu w).trans_le (Nat.add_le_add_left (ncard_le_ncard sub) _)

theorem Peak.group [Nonempty I] (p : Peak u E b F) (hu : ∀ i, StrictMono (u i))
    (v : Valid u K E) (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y)
    (s : S.Nonempty) (small : S.ncard ≤ b) : ∃ Y, Face u E b F S Y := by
  obtain ⟨W,w,g,c⟩ := p.free hu v no
  obtain ⟨X,x,t,a,_⟩ := boost w hu S (small.trans c)
  exact p.face s ⟨X,x,fun i ↦ (g i).trans (t i),fun i e ↦ (g i).trans_lt (a i e)⟩

end FairMany.Front
