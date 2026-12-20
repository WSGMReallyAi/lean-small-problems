module

public import LeanSmallProblems.FairLabelPlan

/-! One condition for every budget from zero to k, with arbitrary
multiplicities of the designated common goods. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G}
  [Finite G] [Finite I]

theorem Supply.label_route (s : Supply D C) (hk : 0 < k) {U : I → Set G}
    (p : Partitioned U) (h : ∀ g, (D g).LabelShape (activeLabels D) (U g)) :
    ∃ X, Exact D X ∧ ∀ g, X (g, true) ∪ X (g, false) = U g := by
  have inside (g) : (D g).M \ U g ⊆ (D g).center := by
    rcases h g with ⟨_,e⟩|⟨m,_⟩
    · rw [e]
      exact fun _ w ↦ by_contra (fun n ↦ w.2 (.inl ⟨w.1,n⟩))
    exact fun _ t ↦ False.elim (t.2 (m t.1))
  choose A B dis join peace price using fun g ↦
    (D g).label_split hk ((s.sep g).mono_right (s.active_sub.trans inter_subset_left)) (h g)
  let X (p : I × Bool) := if p.2 then A p.1 else B p.1
  have sub (g i) : X (g,i) ⊆ U g := by
    rw [← join g]
    cases i
    · exact subset_union_right
    exact subset_union_left
  have full : Partitioned X := by
    constructor
    · rintro ⟨g,i⟩ ⟨j,t⟩ x a b
      have e := p.1 (sub g i a) (sub j t b)
      subst j
      cases i <;> cases t
      · rfl
      · exact False.elim (disjoint_left.mp (dis g) b a)
      · exact False.elim (disjoint_left.mp (dis g) a b)
      rfl
    intro x
    obtain ⟨g,m⟩ := p.2 x
    rw [← join g] at m
    exact m.elim (fun t ↦ ⟨(g, true),t⟩) (fun t ↦ ⟨(g, false),t⟩)
  refine ⟨X,⟨full,label_efficient (T := activeLabels D) full price,?_⟩,join⟩
  rintro ⟨g,i⟩ ⟨j,t⟩
  by_cases eq : g = j
  · subst j
    cases i <;> cases t
    · exact le_rfl
    · exact ((D g).gain _ (peace g).2.2.2).le
    · exact ((D g).gain _ (peace g).2.2.1).le
    exact le_rfl
  have low : (D g).level i (X (j,t)) < 1 := by
    apply (D g).center_low hk
    exact fun _ x ↦ inside g ⟨x.2,fun u ↦ eq (p.1 u (sub j t x.1))⟩
  have high : 1 ≤ (D g).level i (X (g,i)) := by
    cases i
    · exact (peace g).2.1
    exact (peace g).1
  exact ((D g).gain _ (low.trans_le high)).le

theorem Supply.label_exact_iff (s : Supply D C) (hk : 0 < k) :
    (∃ X, Exact D X) ↔ C.ncard ≤ 2 * k * surplus D := by
  refine ⟨fun ⟨_,e⟩ ↦ s.label_bound hk e.weak,fun c ↦ ?_⟩
  obtain ⟨U,p,h⟩ := s.label_plan c
  obtain ⟨X,e,_⟩ := s.label_route hk p h
  exact ⟨X,e⟩

theorem Supply.label_iff (s : Supply D C) (hk : 0 < k) {l b : ℕ} (hl : l ≤ k) (hb : 0 < b) :
    (∃ X, Partitioned X ∧ Efficient (market D) X ∧
      Observers b l X (contours (market D) X)) ↔ C.ncard ≤ 2 * k * surplus D := by
  constructor
  · rintro ⟨X,p,po,o⟩
    refine s.label_bound hk (X := X) ⟨p,po,?_⟩
    intro i j
    obtain ⟨R,r,n,t⟩ := Observers.ef hb o i j
    exact ⟨R,r,n.trans hl,t⟩
  intro cap
  obtain ⟨X,e⟩ := (s.label_exact_iff hk).mpr cap
  exact ⟨X,e.1,e.2.1,e.all_budgets _ _⟩

end FairMany.PairBlock
