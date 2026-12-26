module

public import LeanSmallProblems.FairLiftMain
public import LeanSmallProblems.FairCeilingPanel

/-! With a fixed attainable floor, a spare good is worth a strict
improvement until everybody is strictly above the floor. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y W : I → Set G} {i j : I} {S T D : Set I} {h : ℕ}

structure Limit (u : I → Set G → R) (F : I → Set G) (h : ℕ) : Prop where
  lt : h < Nat.card I
  upper : ∀ {S}, supports u F S → S.ncard ≤ h
  sharp : ∃ S, supports u F S ∧ S.ncard = h

structure Face (u : I → Set G → R) (F : I → Set G) (h : ℕ) (X : I → Set G) :
    Prop where
  feasible : Feasible X
  pay : Meets u F X
  eq : (high u F X).ncard + (Free X).ncard = h

lemma Limit.best (a : Limit u F h) (x : Feasible X) (m : Meets u F X) :
    (high u F X).ncard ≤ h := a.upper (realized x m)

variable [Finite I]

theorem limit (a : attainable u F) (n : ¬ supports u F univ) :
    ∃ h, Limit u F h := by
  obtain ⟨X,x,y⟩ := a
  obtain ⟨S,s,v⟩ := Set.Finite.exists_maximalFor Set.ncard {T | supports u F T}
    (by toFinite_tac) ⟨_,realized x y⟩
  have ne : ¬ univ ⊆ S := fun c ↦ n (smaller s c)
  have l := ncard_lt_ncard (show S ⊂ univ from ⟨subset_univ _,ne⟩) (by toFinite_tac)
  rw [ncard_univ] at l
  exact ⟨S.ncard,l,fun {_} t ↦ le_of_not_gt fun d ↦ d.not_ge (v t d.le),S,s,rfl⟩

lemma Limit.exact (a : Limit u F h) (x : Feasible X) (m : Meets u F X)
    (e : S.ncard = h) (g : Improves u F X S) : high u F X = S := by
  apply Eq.symm
  exact eq_of_subset_of_ncard_le (fun l t ↦ g l t) (e.symm ▸ a.best x m)

omit [Finite I] in
lemma Limit.missing (a : Limit u F h) : ¬ supports u F univ := by
  intro s
  have d := a.upper s
  rw [ncard_univ] at d
  exact a.lt.not_ge d

variable [Finite G]

theorem Limit.stock (a : Limit u F h) (hu : ∀ i, StrictMono (u i)) (x : Feasible X)
    (m : Meets u F X) : (high u F X).ncard + (Free X).ncard ≤ h := by
  let T := high u F X
  have p : (Free X).ncard ≤ Tᶜ.ncard := by
    by_contra! n
    obtain ⟨Y,y,g,v,_⟩ := boost x hu Tᶜ n.le
    apply a.missing
    refine ⟨Y,y,fun l ↦ (m l).trans (g l),fun l _ ↦ ?_⟩
    by_cases d : l ∈ T
    · exact lt_of_lt_of_le d (g l)
    exact (m l).trans_lt (v l d)
  obtain ⟨D,d,e⟩ := exists_subset_card_eq p
  obtain ⟨Y,y,w,v,_⟩ := boost x hu D e.le
  have r : supports u F (T ∪ D) := by
    refine ⟨Y,y,fun l ↦ (m l).trans (w l),fun l t ↦ ?_⟩
    exact t.elim (fun z ↦ lt_of_lt_of_le z (w l)) (fun z ↦ (m l).trans_lt (v l z))
  have l := a.upper r
  rwa [ncard_union_eq (disjoint_left.mpr fun _ g z ↦ d z g),e] at l

lemma Face.freeze (a : Limit u F h) (hu : ∀ i, StrictMono (u i)) (p : Face u F h X)
    (y : Feasible Y) (m : Meets u F Y) (s : high u F X ⊆ high u F Y)
    (e : (Free X).ncard ≤ (Free Y).ncard) :
    high u F X = high u F Y ∧ (Free X).ncard = (Free Y).ncard := by
  have := p.eq
  have := a.stock hu y m
  have := ncard_le_ncard s
  exact ⟨eq_of_subset_of_ncard_le s (by omega),by omega⟩

lemma Face.promote (a : Limit u F h) (hu : ∀ i, StrictMono (u i)) (p : Face u F h X)
    (d : Disjoint D (high u F X)) (b : D.ncard = (Free X).ncard) :
    ∃ Y, Feasible Y ∧ Meets u X Y ∧ high u F Y = high u F X ∪ D ∧
      (high u F Y).ncard = h ∧ ∀ l ∉ D, Y l = X l := by
  obtain ⟨Y,y,m,g,e,_⟩ := boost p.feasible hu D b.le
  have t : Meets u F Y := fun l ↦ (p.pay l).trans (m l)
  have c : (high u F X ∪ D).ncard = h := by rw [ncard_union_eq d.symm,b,p.eq]
  have w : high u F Y = high u F X ∪ D := a.exact y t c fun l v ↦
    v.elim (fun z ↦ lt_of_lt_of_le z (m l)) (fun z ↦ (p.pay l).trans_lt (g l z))
  exact ⟨Y,y,m,w,w ▸ c,e⟩


lemma Limit.face (a : Limit u F h) (hu : ∀ i, StrictMono (u i)) (x : Feasible X)
    (m : Meets u F X) (e : (high u F X).ncard = h) : Face u F h X :=
  ⟨x,m,le_antisymm (a.stock hu x m) (e ▸ Nat.le_add_right _ _)⟩

lemma Limit.full (a : Limit u F h) (hu : ∀ i, StrictMono (u i)) (x : Feasible X)
    (m : Meets u F X) (e : (high u F X).ncard = h) : Partitioned X := by
  have s : Free X = ∅ := (ncard_eq_zero (by toFinite_tac)).mp (by
    have := a.stock hu x m; omega)
  refine ⟨x,fun z ↦ ?_⟩
  by_contra! n
  have v : z ∈ Free X := n
  rw [s] at v
  exact v

/-- Any choice of a maximum number of designated strict coordinates
yields a tight problem. The new floors encode all old inequalities. -/
theorem Limit.tight (a : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (p : ∀ i, u i ∅ < u i (F i)) (s : supports u F S) (c : S.ncard = h) :
    ∃ H, Ceiling.Tight u H ∧ Meets u F H ∧ Improves u F H S ∧
      ∀ Z, Meets u H Z ↔ Meets u F Z ∧ Improves u F Z S := by
  obtain ⟨H,r,g,w⟩ := Front.next s
  have d (Z) : Meets u H Z ↔ Meets u F Z ∧ Improves u F Z S := by
    refine ⟨fun t ↦ ⟨fun l ↦ (r l).trans (t l),fun l v ↦ (g l v).trans_le (t l)⟩,
      fun t ↦ (w Z t.1).mpr t.2⟩
  obtain ⟨X,x,m,z⟩ := s
  refine ⟨H,⟨⟨X,x,(w X m).mpr z⟩,fun i ↦ (p i).trans_le (r i),?_⟩,r,g,d⟩
  intro Y y b
  obtain ⟨f,t⟩ := (d _).mp b
  exact a.full hu y f (by rw [a.exact y f c t,c])

end FairMany.Margin
