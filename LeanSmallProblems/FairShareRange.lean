module

public import LeanSmallProblems.FairShareBoundary

/-! Exact feasibility for the shared-good family. The negative statements
allow ordinary EFk, and the positive statements need no deletions. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} [Finite I] [Finite G] {k : ℕ} {D : I → PairBlock G k}
  {a : I} {R : Set G} {X : I × Bool → Set G}

def Weak (D : I → PairBlock G k) (X : I × Bool → Set G) : Prop :=
  Partitioned X ∧ Efficient (market D) X ∧ EF k (market D) X

omit [Finite I] [Finite G] in
lemma Exact.weak (h : Exact D X) : Weak D X :=
  ⟨h.1,h.2.1,fun i j ↦ ⟨∅,empty_subset _,by simp,by simpa using h.2.2 i j⟩⟩

/-- No injectivity or upper quota on recipients is imposed. -/
theorem Family.pattern_iff (d : Family D) (hk : 0 < k) (sub : R ⊆ (D a).center)
    {f : R → I} (away : ∀ x, f x ≠ a) :
    (∃ X, Weak D X ∧ Pattern D a R f X) ↔ ∃ x y, f x ≠ f y := by
  constructor
  · rintro ⟨X,⟨p,po,fair⟩,h⟩
    by_contra! same
    apply d.need_two p po fair h
    by_cases ne : Nonempty R
    · obtain ⟨x⟩ := ne
      exact ⟨f x,fun y ↦ same y x⟩
    exact ⟨a,fun y ↦ False.elim (ne ⟨y⟩)⟩
  intro diff
  let r : Route D a R := ⟨sub,f,diff,away⟩
  obtain ⟨X,e,h⟩ := r.realize d hk
  refine ⟨X,e.weak,(h a).2 (.inl ⟨rfl,rfl⟩),fun x ↦ (h _).2 (.inr ⟨x.property,rfl⟩),?_⟩
  intro g
  rw [(h g).1]
  exact subset_union_left

theorem Family.exact_pattern_iff (d : Family D) (hk : 0 < k) (sub : R ⊆ (D a).center)
    {f : R → I} (away : ∀ x, f x ≠ a) :
    (∃ X, Exact D X ∧ Pattern D a R f X) ↔ ∃ x y, f x ≠ f y := by
  refine ⟨fun ⟨X,e,h⟩ ↦ (d.pattern_iff hk sub away).mp ⟨X,e.weak,h⟩,fun diff ↦ ?_⟩
  let r : Route D a R := ⟨sub,f,diff,away⟩
  obtain ⟨X,e,h⟩ := r.realize d hk
  refine ⟨X,e,(h a).2 (.inl ⟨rfl,rfl⟩),fun x ↦ (h _).2 (.inr ⟨x.property,rfl⟩),?_⟩
  intro g
  rw [(h g).1]
  exact subset_union_left

/-- Even without any transfer prescription the small populations fail. -/
theorem Family.three [Nonempty I] (d : Family D) (h : Weak D X) : 3 ≤ Nat.card I := by
  classical
  obtain ⟨p,po,fair⟩ := h
  by_contra! small
  have pos : 0 < Nat.card I := Nat.card_pos
  by_cases one : Nat.card I = 1
  · have : Subsingleton I := (Nat.card_eq_one_iff_unique.mp one).1
    obtain ⟨g⟩ := ‹Nonempty I›
    obtain ⟨⟨l,i⟩,z⟩ := p.2 (D g).z
    rw [Subsingleton.elim l g] at z
    apply must_lose p po fair z
    intro x _
    obtain ⟨⟨u,j⟩,b⟩ := p.2 x
    rw [Subsingleton.elim u g] at b
    cases j
    · exact .inr b
    exact .inl b
  let := Fintype.ofFinite I
  have sz : Nat.card I = 2 := by omega
  let e : Bool ≃ I := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using sz.symm)
  let f := Equiv.prodCongr e (Equiv.refl Bool)
  let V (j : Bool) := D (e j)
  have sub : Restriction (utility V) (market D) f id X :=
    ⟨fun _ g _ ↦ f.surjective g,fun _ _ t ↦ t,fun _ _ _ t ↦ t⟩
  have pp : Partitioned (fun i ↦ X (f i)) := sub.partition f.injective p
  have opt : Efficient (utility V) (fun i ↦ X (f i)) :=
    sub.efficient f.injective injective_id p.1 po
  refine impossible (D := V) (fun g ↦ d.apart (e.injective.ne (by simp)))
    (fun g ↦ d.common _ _) ?_ pp opt (fun i j ↦ fair (f i) (f j))
  intro g x
  rcases d.cover (e g) x with t|⟨j,m⟩
  · exact .inr (.inr t)
  obtain ⟨i,rfl⟩ := e.surjective j
  by_cases w : i = g
  · subst i; exact .inl m
  rw [show i = !g by simp [Bool.eq_not_iff,w]] at m
  exact .inr (.inl m)

theorem Family.exact_iff [Nonempty I] (d : Family D) (hk : 0 < k) :
    (∃ X, Exact D X) ↔ 3 ≤ Nat.card I := by
  refine ⟨fun ⟨_,h⟩ ↦ d.three h.weak,fun size ↦ ?_⟩
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨_,_,_,X,e,_⟩ := d.exists_route hk a (s := 2) le_rfl (by omega) size
  exact ⟨X,e⟩

theorem Family.weak_iff [Nonempty I] (d : Family D) (hk : 0 < k) :
    (∃ X, Weak D X) ↔ 3 ≤ Nat.card I := by
  refine ⟨fun ⟨_,h⟩ ↦ d.three h,fun size ↦ ?_⟩
  obtain ⟨X,h⟩ := (d.exact_iff hk).mpr size
  exact ⟨X,h.weak⟩

end FairMany.PairBlock
