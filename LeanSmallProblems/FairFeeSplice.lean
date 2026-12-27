module

public import LeanSmallProblems.FairFeeDesk

/-! The cut splice keeps every positive-price item assigned under unequal rates. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable {bill : I → ℕ} {tax : G → ℕ}

variable [Fintype G]

theorem splice (x : Row u F X bill tax k i) (w : Feasible W) (g : Meets u F W)
    (a : i ∉ T) (d : ∀ j ∈ Path W X i T, Rate tax (bill j) (W j))
    (c : ∀ j ∈ T, ∃ l ∈ Path W X i T, (W l ∩ X j).Nonempty) :
    ∃ Y, Blank u F W X Y bill tax T ∧ X i \ Gate W X i T ⊆ Free Y ∧
      ∀ j ∈ Path W X i T, Y j = W j := by
  let D := Path W X i T
  let P : I → Set G := fun _ ↦ ∅
  have z : Internal P T := fun _ _ _ _ _ h ↦ False.elim h
  have h : Items P T = ∅ := by ext; simp [P,Items]
  obtain ⟨Y,y⟩ := gate_plan w x.part.1 a z (by rw [h]; exact empty_subset _)
    (by rw [h]; exact empty_disjoint _)
  have back : ∀ j ∈ D, Y j = W j := y.2.2.1
  have rest (j) (v : j ∉ D) (t : j ∉ T) : Y j = X j := y.2.2.2 _ (fun r ↦ r.elim v t)
  have edge (j) (v : j ∈ D) (e : j ≠ i) : ∃ l ∈ D, (W l ∩ X j).Nonempty := by
    obtain ⟨l,r,_,f⟩ := parent (disjoint_singleton_left.mpr a) ⟨v,e⟩
    exact ⟨l,r,f⟩
  refine ⟨Y,⟨y.1,y.2.1,fun j t ↦ ?_,fun j t ↦ ?_,fun j t ↦ ?_,?_⟩,?_,back⟩
  · by_cases v : j ∈ D
    · exact Or.inl (back _ v)
    exact Or.inr (rest _ v t)
  · by_cases v : j ∈ D
    · rw [back _ v]; exact d _ v
    rw [rest _ v t]; exact x.normal _ (fun e ↦ v (e.symm ▸ path_root))
  · by_cases v : j ∈ D
    · rw [back _ v]; exact g _
    rw [rest _ v t]; exact x.pay _
  · rw [disjoint_left]
    intro b f u'
    obtain ⟨j,p⟩ := x.part.2 b
    obtain ⟨e,k'⟩ := x.single u' p
    have l : ∃ l ∈ D, (W l ∩ X j).Nonempty := by
      by_cases t : j ∈ T
      · exact c j t
      by_cases v : j ∈ D
      · exact edge j v e
      exact (f j (by rw [rest j v t]; exact p)).elim
    obtain ⟨l,v,y,r,s⟩ := l
    rw [k'] at s
    exact f l (by rw [back _ v]; exact mem_singleton_iff.mp s ▸ r)
  rintro z ⟨v,o⟩ j r
  by_cases t : j ∈ T
  · rw [y.2.1 _ t] at r; exact r
  by_cases u' : j ∈ D
  · rw [back _ u'] at r
    exact o (by rw [gate_eq]; exact ⟨v,j,u',r⟩)
  rw [rest j u' t] at r
  exact u' ((x.part.1 v r) ▸ path_root)

end FairMany.Fee
