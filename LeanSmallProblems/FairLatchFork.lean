module

public import LeanSmallProblems.FairLatchEdge

/-! Release at least k+1 goods by relaxing a single priority coordinate. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}


/-- The source of the stock is recorded, including the whole
family of actual residual demands for an inside failure. -/
def Release (u : I → Set G → R) (H Y : I → Set G) (k : ℕ) (S : Set I) (i : I) :=
  i ∈ S ∧
    ((Fails u Y k (Y i) ∧ Available u H i (Y i) ∧
      ∀ q A, Scale.Claim u Y k q i A →
        Available u H i ((Y q ∪ Y i) \ A)) ∨
    (∃ j ∉ S, Fails u Y k (Y j) ∧ (Y j).ncard = k + 1 ∧
      2 ≤ (Y i).ncard ∧ ∃ a ∈ Y i, Space.Link u H Y j a ∧
        Available u H i (Y j ∪ (Y i \ {a}))))

variable [Finite G]

lemma Release.size (z : Release u H Y k S i) (hu : ∀ i, StrictMono (u i))
    (x : Feasible Y) :
    ∃ A, Available u H i A ∧ k + 1 ≤ A.ncard ∧ (Y i).ncard ≤ A.ncard ∧
      (¬ Fails u Y k (Y i) → k + (Y i).ncard ≤ A.ncard ∧ 2 ≤ (Y i).ncard) := by
  rcases z with ⟨_,⟨f,b,_⟩|⟨j,s,_,e,v,a,l,_,g⟩⟩
  · exact ⟨_,b,fail_large hu f,le_rfl,fun h ↦ (h f).elim⟩
  have n : i ≠ j := fun h ↦ s (h ▸ ‹i ∈ S›)
  have t : Disjoint (Y j) (Y i \ {a}) := disjoint_left.mpr fun _ p q ↦ n (x q.1 p)
  refine ⟨_,g,?_⟩
  rw [ncard_union_eq t,ncard_sdiff_singleton_of_mem l,e]
  exact ⟨by omega,by omega,fun _ ↦ ⟨by omega,v⟩⟩

variable [Finite I]

theorem Fixed.fork (p : Fixed u F S H Y) (hu : ∀ i, StrictMono (u i))
    (v : 0 < k) (c : ∀ i ∉ S, Enough u F i (k + 1)) (f : Fails u Y k (Y j)) :
    ∃ i, Release u H Y k S i ∧ (j ∈ S → j = i) := by
  by_cases h : j ∈ S
  · refine ⟨j,⟨h,.inl ⟨f,⟨Y,p.first.part.1,Subset.rfl,fun i _ ↦ p.second.base i⟩,?_⟩⟩,
      fun _ ↦ rfl⟩
    intro q A g
    obtain ⟨_,Z,z,_,r,_,t,_⟩ := claim_pool hu p.first.part.1 g
    exact ⟨Z,z,r.symm.subset,fun i e ↦ (p.second.base _).trans (t i e)⟩
  obtain ⟨e,i,g,w,r⟩ := p.outside hu v c h f
  exact ⟨i,⟨g,.inr ⟨j,h,f,e,w,r⟩⟩,fun a ↦ (h a).elim⟩

theorem Fixed.release (p : Fixed u F S H Y) (hu : ∀ i, StrictMono (u i))
    (v : 0 < k) (c : ∀ i ∉ S, Enough u F i (k + 1)) (n : ¬ Solution u k) :
    ∃ i, Release u H Y k S i := by
  obtain ⟨j,f⟩ := not_forall.mp
    (show ¬ UniformEF k u Y from fun g ↦ n ⟨Y,p.first.part,p.first.po,g⟩)
  obtain ⟨i,e,_⟩ := p.fork hu v c f
  exact ⟨i,e⟩

end FairMany.Ceiling
