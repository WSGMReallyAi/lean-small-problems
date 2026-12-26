module

public import LeanSmallProblems.FairDomainGroup

/-! A Hall test on the exact goods released by a group, with unchanged
outsiders. The test charges the change in reserve against the quotas
of that group alone. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

lemma source_compl (x : Feasible X) :
    (source X D Z)ᶜ = Z ∪ Items X Dᶜ := by
  ext a
  constructor
  · intro r
    by_cases n : a ∈ Z
    · exact Or.inl n
    have t : a ∉ Free X := fun e ↦ r ⟨Or.inl e,n⟩
    obtain ⟨i,e⟩ := not_forall_not.mp t
    exact Or.inr ⟨i,fun g ↦ r ⟨Or.inr ⟨i,g,e⟩,n⟩,e⟩
  rintro (s|⟨i,n,g⟩) ⟨r,t⟩
  · exact t s
  rcases r with e|⟨j,d,b⟩
  · exact e _ g
  exact n (x b g ▸ d)

lemma free_compl (x : Feasible X) :
    (Free X ∪ Items X D)ᶜ = Items X Dᶜ := by
  have := source_compl (D := D) (Z := ∅) x
  simpa [source] using this

variable [Finite G]

lemma stock_count (x : Feasible X) (D : Set I) :
    (Free X).ncard + (Items X D).ncard + (Items X Dᶜ).ncard = Nat.card G := by
  have a := ncard_add_ncard_compl (Free X ∪ Items X D)
  have f : Disjoint (Free X) (Items X D) := by
    rw [disjoint_left]; rintro _ v ⟨j,_,w⟩; exact v _ w
  rwa [free_compl x,ncard_union_eq f] at a

variable [Fintype I]

theorem local_iff (x : Feasible X) (g : Z ⊆ Free X) (w : ∀ i ∉ D, K i (X i)) :
    Fits (pinned K Dᶜ X) Z s ↔
      ∃ d P, Menu (rest K Dᶜ) (source X D Z)ᶜ P d ∧
        (∑ i, d i) + s ≤ (Free X).ncard + (Items X D).ncard ∧ Access.Hall P d := by
  have a : Allowed K Dᶜ X Z := by
    refine ⟨?_,w,fun _ _ _ _ _ g b ↦ x g b⟩
    rw [disjoint_left]
    rintro _ ⟨i,_,p⟩ q
    exact g q i p
  have e := stock_count x D
  rw [pinned_iff,and_iff_right a,fits_iff,source_compl x]
  exact exists_congr fun m ↦ exists_congr fun P ↦ and_congr_right fun _ ↦
    and_congr (by omega) Iff.rfl

theorem local_cut (x : Feasible X) (g : Z ⊆ Free X) (w : ∀ i ∉ D, K i (X i)) :
    ¬ Fits (pinned K Dᶜ X) Z s ↔
      ∀ d P, Menu (rest K Dᶜ) (source X D Z)ᶜ P d →
        (∑ i, d i) + s ≤ (Free X).ncard + (Items X D).ncard →
        ∃ B : Finset I, (Access.area P B).ncard < ∑ i ∈ B, d i := by
  rw [local_iff x g w]
  unfold Access.Hall
  push Not
  rfl

/-- Fix the people outside D at X. A separate reference Y gives the
actual envies, and is allowed to be different from X. -/
theorem claims_iff {N : I → ℕ} {O : I → Set I}
    (x : Witness (pay u F S) Z X) (v : T \ D ⊆ gains u F S X) :
    (∃ W, Witness (pay u F S) Z W ∧ T ⊆ gains u F S W ∧
      (∀ i ∉ D, W i = X i) ∧ (∀ i ∈ D, challenged u Y N O i (W i)) ∧ s ≤ (Free W).ncard) ↔
    ∃ d P, Menu (rest (ask u F (replaceFrom u Y N O D) S T) Dᶜ) (source X D Z)ᶜ P d ∧
      (∑ i, d i) + s ≤ (Free X).ncard + (Items X D).ncard ∧ Access.Hall P d := by
  let M := ask u F (replaceFrom u Y N O D) S T
  have p (i) (z : i ∉ D) : M i (X i) :=
    ⟨x.2.2 i,fun h ↦ False.elim (z h),fun e ↦ v ⟨e,z⟩⟩
  rw [← local_iff x.1 x.2.1 p]
  constructor
  · rintro ⟨W,w,t,g,b,r⟩
    have m : Witness M Z W := ask_iff.mpr ⟨w,b,t⟩
    exact ⟨W,⟨w.1,w.2.1,fun i ↦ ⟨m.2.2 i,g i⟩⟩,r⟩
  rintro ⟨W,⟨f,g,m⟩,r⟩
  have a : Witness M Z W := ⟨f,g,fun i ↦ (m i).1⟩
  obtain ⟨w,t,b⟩ := ask_iff.mp a
  exact ⟨W,w,b,fun i ↦ (m i).2,t,r⟩

end FairMany.Domain
