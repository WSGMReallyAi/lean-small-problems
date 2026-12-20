module

public import LeanSmallProblems.FairFlowPlan

/-! An exact test for simultaneous flows from arbitrary numbers of sources. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}

variable [Finite I] [Finite G]

lemma Network.glue (u : Network D a U) (d : Family D) {A B : I → Set G}
    (dis : ∀ g, Disjoint (A g) (B g)) (join : ∀ g, A g ∪ B g = U g)
    (src : (D a).z ∈ A a ∧ (D a).Source (A a) (B a))
    (rest : ∀ g, g ≠ a → (D g).Guard (U a).ncard (A g) (B g)) :
    let X (p : I × Bool) := if p.2 then A p.1 else B p.1
    Partitioned X ∧ Efficient (market D) X ∧ Matches D a U X ∧ ∀ g i, X (g,i) ⊆ U g := by
  let X (p : I × Bool) := if p.2 then A p.1 else B p.1
  have sub (g i) : X (g,i) ⊆ U g := by
    rw [← join g]
    cases i
    · exact subset_union_right
    exact subset_union_left
  have full : Partitioned X := by
    constructor
    · rintro ⟨g,i⟩ ⟨h,j⟩ x y v
      have e := u.full.1 (sub g i y) (sub h j v)
      subst h
      by_cases eq : i = j
      · rw [eq]
      have t : j = !i := by simp [Bool.eq_not_iff,Ne.symm eq]
      subst j
      cases i
      · exact False.elim (disjoint_left.mp (dis g) v y)
      exact False.elim (disjoint_left.mp (dis g) y v)
    intro x
    obtain ⟨g,m⟩ := u.full.2 x
    rw [← join g] at m
    exact m.elim (fun h ↦ ⟨(g,true),h⟩) (fun h ↦ ⟨(g,false),h⟩)
  have card (g : I) : mass X g = (U g).ncard := by
    rw [← join g,ncard_union_eq (dis g)]
    rfl
  have po := guarded (D := D) full a (fun g ↦ d.common g a) src.2
    (fun g ne ↦ by rw [card]; exact rest g ne)
  exact ⟨full,po,⟨src.1,join⟩,sub⟩

theorem Network.realize (u : Network D a U) (d : Family D) (hk : 0 < k) (ok : Valid D a U) :
    ∃ X, Exact D X ∧ Matches D a U X := by
  classical
  choose A B dis join peace src rest using
    fun g ↦ u.plan d ok hk g (fun n t ↦ by have := ok.thin g n t; omega)
  let X (p : I × Bool) := if p.2 then A p.1 else B p.1
  obtain ⟨full,po,m,sub⟩ := u.glue d dis join (src a rfl) rest
  refine ⟨X,⟨full,po,?_⟩,m⟩
  rintro ⟨g,i⟩ ⟨h,j⟩
  by_cases e : g = h
  · subst h
    by_cases u : i = j
    · rw [u]
    have t : j = !i := by simp [Bool.eq_not_iff,Ne.symm u]
    subst j
    cases i
    · exact ((D g).gain false (peace g).2.2.2).le
    exact ((D g).gain true (peace g).2.2.1).le
  have low := (D g).center_low hk i (B := X (h,j))
    (fun _ t ↦ u.central g ⟨t.2,fun m ↦ e (u.full.1 m (sub h j t.1))⟩)
  have high : 1 ≤ (D g).level i (X (g,i)) := by
    cases i
    · exact (peace g).2.1
    exact (peace g).1
  exact ((D g).gain i (low.trans_le high)).le


theorem Network.exact_iff (u : Network D a U) (d : Family D) (hk : 0 < k) :
    (∃ X, Exact D X ∧ Matches D a U X) ↔ Valid D a U :=
  ⟨fun ⟨_,e,m⟩ ↦ u.necessary d e m hk,u.realize d hk⟩

end FairMany.PairBlock
