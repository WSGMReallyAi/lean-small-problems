module

public import LeanSmallProblems.FairMarginLevel

/-! Every maximum set of designated agents gives rise to a whole
layer of tight states. An owner one item above the window can give
any one of those items to any person still at the floor. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y W : I → Set G} {i j : I} {S T : Set I} {h k r : ℕ}
  {A B : Set G}

structure Camp (u : I → Set G → R) (F : I → Set G) (h : ℕ) (T : Set I)
    (X : I → Set G) : Prop where
  feasible : Feasible X
  pay : Meets u F X
  exact : high u F X = T
  size : T.ncard = h

lemma Camp.up (x : Camp u F h T X) : Improves u F X T :=
  fun i e ↦ show i ∈ high u F X by rw [x.exact]; exact e

lemma Camp.low (x : Camp u F h T X) (v : i ∉ T) : u i (X i) = u i (F i) :=
  le_antisymm (le_of_not_gt fun d ↦ v (x.exact ▸ (show i ∈ high u F X from d))) (x.pay i)

lemma Camp.possible (x : Camp u F h T X) : supports u F T :=
  ⟨X,x.feasible,x.pay,x.up⟩

lemma Camp.holds (x : Camp u F h T X) (a : A ⊆ X i) : Available u F i A :=
  ⟨X,x.feasible,a,fun l _ ↦ x.pay l⟩

variable [Finite I]

lemma Camp.block (x : Camp u F h T X) (z : Limit u F h) : (Block u F T).Nonempty := by
  have d : ¬ univ ⊆ T := fun g ↦ z.missing (smaller x.possible g)
  obtain ⟨i,_,v⟩ := not_subset.mp d
  refine ⟨i,fun g ↦ ?_⟩
  have a := z.upper g
  rw [ncard_insert_of_notMem v,x.size] at a
  omega

lemma Camp.keep (x : Camp u F h T X) (z : Limit u F h) (y : Feasible Y) (m : Meets u X Y) :
    Camp u F h T Y := by
  have a : Meets u F Y := fun l ↦ (x.pay l).trans (m l)
  exact ⟨y,a,z.exact y a x.size (fun l q ↦ (x.up l q).trans_le (m l)),x.size⟩

variable [Finite G]

lemma Camp.part (x : Camp u F h T X) (z : Limit u F h) (hu : ∀ i, StrictMono (u i)) :
    Partitioned X := z.full hu x.feasible x.pay (by rw [x.exact,x.size])

lemma Camp.trim (x : Camp u F h T X) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (d : A ⊂ X j) (m : u j (F j) ≤ u j A) :
    j ∈ T ∧ u j A = u j (F j) ∧ A.ncard + 1 = (X j).ncard ∧
      ∃ W, Face u F h W ∧ W j = A ∧ high u F W = T \ {j} ∧
        (Free W).ncard = 1 ∧ ∀ l, l ≠ j → u l (X l) ≤ u l (W l) := by
  obtain ⟨i,b⟩ := x.block z
  have c := ncard_lt_ncard d
  obtain ⟨W,⟨w,s,g⟩,e⟩ := reflow_trim (u := u) (b := (X j).ncard - A.ncard)
    x.feasible d.1 (by omega)
  have p : Meets u F W := by
    intro l
    by_cases y : l = j
    · rwa [y,e]
    exact (x.pay l).trans (g l y)
  have v : Improves u F W (T \ {j}) := fun l a ↦ (x.up _ a.1).trans_le (g l a.2)
  obtain ⟨a,t,r,_⟩ := spend hu b w p v (by omega)
  have l : (T \ {j}).ncard + 1 = h := by
    have := (ncard_pos (s := T) (by toFinite_tac)).mpr ⟨j,a⟩
    rw [ncard_sdiff_singleton_of_mem a,← x.size]
    omega
  have sc := z.stock hu w p
  have eq := eq_of_subset_of_ncard_le (show T \ {j} ⊆ high u F W from fun _ r ↦ v _ r)
    (by omega)
  exact ⟨a,e ▸ t,by omega,W,⟨w,p,by rw [← eq,r,l]⟩,e,eq.symm,r,g⟩

lemma Camp.bound (x : Camp u F h T X) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (a : Window u k r F) (j) : (X j).ncard ≤ k + r + 1 := by
  by_contra! e
  obtain ⟨D,d,t⟩ := exists_subset_card_eq (show k + r ≤ (X j).ncard by omega)
  have y : D ⊂ X j := ⟨d,fun v ↦ by have := ncard_le_ncard v; omega⟩
  have := (x.trim z hu y (a.large j _ t (x.holds d))).2.2.1
  omega

omit [Finite I] in
lemma Camp.big (x : Camp u F h T X) (hu : ∀ i, StrictMono (u i))
    (a : Window u k r F) (e : (X j).ncard = k + r + 1) : j ∈ T :=
  x.exact ▸ (show j ∈ high u F X from a.full hu (x.holds Subset.rfl) (by omega))

lemma Camp.layer (x : Camp u F h T X) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (a : Window u k r F) (e : (X j).ncard = k + r + 1) (v : A ⊆ X j)
    (s : A.ncard = k + r) : u j A = u j (F j) :=
  (x.trim z hu ⟨v,fun d ↦ by have := ncard_le_ncard d; omega⟩
    (a.large _ _ s (x.holds v))).2.1

theorem Camp.change (x : Camp u F h T X) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (a : Window u k r F) (e : (X j).ncard = k + r + 1) (s : i ∉ T) :
    ∃ Y, Camp u F h (insert i (T \ {j})) Y ∧
      ∀ l, l ≠ j → u l (X l) ≤ u l (Y l) := by
  obtain ⟨D,d,c⟩ := exists_subset_card_eq (show k + r ≤ (X j).ncard by omega)
  obtain ⟨_,_,_,W,f,_,w,g,v⟩ := x.trim z hu
    ⟨d,fun q ↦ by have := ncard_le_ncard q; omega⟩ (a.large j _ c (x.holds d))
  obtain ⟨Y,y,m,t,l,_⟩ := f.promote z hu (D := {i})
    (by rw [w]; exact disjoint_singleton_left.mpr fun e ↦ s e.1) (by rw [ncard_singleton,g])
  rw [w,union_singleton] at t
  exact ⟨Y,⟨y,fun j ↦ (f.pay j).trans (m j),t,t ▸ l⟩,fun l q ↦ (v l q).trans (m l)⟩

end FairMany.Margin
