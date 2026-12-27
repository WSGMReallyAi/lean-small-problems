module

public import LeanSmallProblems.FairLatchPool

/-! Sharp stock alternatives on every projected Pareto face. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable [Finite I] [Finite G]

/-- No assumption on singleton ranks for agents outside the projection. -/
theorem Fixed.edge (p : Fixed u F S H Y) (hu : ∀ i, StrictMono (u i))
    (v : 0 < k) (c : ∀ j ∉ S, Enough u F j (k + 1))
    (e : ∀ i ∈ S, LimitAt u H i (k + 1)) (f : Fails u Y k (Y j)) :
    j ∈ S ∧ (Y j).ncard = k + 1 ∧
      ∀ a ∈ Y j, (∃ q, Scale.Claim u Y k q j {a}) ∧
        ∀ q, Scale.Claim u Y k q j {a} → (Y q).ncard = 1 := by
  have m := p.second.base
  have x := p.first.part.1
  have h : j ∈ S := by
    by_contra h
    obtain ⟨b,l,s,t,a,w,_,u'⟩ := p.outside hu v c h f
    have := (e l s).pool (j := j) (fun g ↦ h (g ▸ s)) x w u'
    omega
  have b := e j h
  have eq : (Y j).ncard = k + 1 :=
    (b _ ⟨Y,x,Subset.rfl,fun l _ ↦ m l⟩).antisymm (fail_large hu f)
  exact ⟨h,eq,fun _ w ↦ ⟨Space.strict f eq (singleton_subset_iff.mpr w) (ncard_singleton _),
    fun _ a ↦ b.singleton hu p.tight.positive x m a⟩⟩

/-- Whenever all priority agents have at most k+1 goods available,
an outside failure can be excluded on a representative of every
projected face. A remaining claim must use a singleton recipient. -/
theorem boundary (hu : ∀ i, StrictMono (u i)) (v : 0 < k)
    (a : ∀ i, u i ∅ < u i (F i)) (s : S.Nonempty) (x : Panel u F S X)
    (c : ∀ j ∉ S, Enough u F j (k + 1)) (b : ∀ i ∈ S, LimitAt u F i (k + 1))
    (n : ¬ Solution u k) :
    ∃ Y, Panel u F S Y ∧ (∀ i ∈ S, u i (X i) = u i (Y i)) ∧
      (∀ i, (Y i).ncard ≤ k + 1) ∧ (∃ j, Fails u Y k (Y j)) ∧
      ∀ j, Fails u Y k (Y j) → j ∈ S ∧ (Y j).ncard = k + 1 ∧
        ∀ a ∈ Y j, (∃ q, Scale.Claim u Y k q j {a}) ∧
          ∀ q, Scale.Claim u Y k q j {a} → (Y q).ncard = 1 := by
  obtain ⟨H,Y,p,m⟩ := freeze hu a s x
  have fail : ¬ UniformEF k u Y := fun g ↦ n ⟨Y,p.first.part,p.first.po,g⟩
  have e (i) (h : i ∈ S) := (b i h).mono p.low
  refine ⟨Y,p.first,m,?_,not_forall.mp fail,fun _ ↦ p.edge hu v c e⟩
  intro i
  by_cases h : i ∈ S
  · exact e i h _ ⟨Y,p.first.part.1,Subset.rfl,fun j _ ↦ p.second.base j⟩
  exact p.tight.bound p.first.part.1 p.second.base (p.enough h (c i h))

end FairMany.Ceiling
