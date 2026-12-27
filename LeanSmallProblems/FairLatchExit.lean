module

public import LeanSmallProblems.FairLatchFix

/-! Any failed target outside the frozen group can be completely released. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable [Finite I] [Finite G]

theorem Fixed.exit (p : Fixed u F S H Y) (hu : ∀ i, StrictMono (u i))
    (v : 0 < k) (h : j ∉ S) (c : Enough u F j (k + 1)) (f : Fails u Y k (Y j)) :
    (Y j).ncard = k + 1 ∧ ¬ Short u H j ∧ ∃ l ∈ Big Y, l ≠ j ∧ ∃ a ∈ Y l,
      Space.Link u H Y j a ∧ Available u H l (Y j ∪ (Y l \ {a})) ∧
      ∀ b, Enough u H l b → k + (Y l).ncard ≤ b := by
  have y := p.second
  have m := y.base
  have t := p.tight
  have e : (Y j).ncard = k + 1 :=
    (t.bound y.part.1 m (p.enough h c)).antisymm (fail_large hu f)
  have g : j ∈ Big Y := by change (Y j).ncard ≠ 1; omega
  have n : ¬ Short u H j := by
    intro s
    obtain ⟨z,w⟩ := t.nonempty m j
    have b : Enough u H j (Y j).ncard := by rw [e]; exact p.enough h c
    exact leave_one hu e.le w (t.guard hu y s g b w) f
  refine ⟨e,n,?_⟩
  obtain ⟨a,⟨q,path,acc⟩,d⟩ := Space.lost m g n
  rcases d with d|⟨l,b,w⟩
  · obtain ⟨i,r⟩ := y.part.2 a
    exact (d i r).elim
  have val (r) (c' : Enough u H l r) : k + (Y l).ncard ≤ r := by
    by_contra! z
    exact (t.exclude hu y.part.1 m path b c' (by omega) w).not_ge acc
  have ne : j ≠ l := by
    rintro rfl
    have := val _ (p.enough h c)
    omega
  refine ⟨l,b,ne.symm,a,w,⟨q,path,acc⟩,?_,val⟩
  obtain ⟨Z,z,eq,keep,off,_⟩ := Space.move t.positive y.part.1 m path
  obtain ⟨nq,el⟩ := off l b ne
  obtain ⟨W,x,qeq,leq,r⟩ := split_stock z nq.symm
    (singleton_subset_iff.mpr (show a ∈ Z q ∪ Z l by rw [el]; exact Or.inr w))
  refine ⟨W,x,?_,?_⟩
  · rw [leq,eq,el]
    have bad : a ∉ Y j := fun r ↦ ne (y.part.1 r w)
    grind
  intro i sl
  by_cases m : i = q
  · rwa [m,qeq]
  rw [r i m sl]
  exact keep i m

theorem Fixed.outside (p : Fixed u F S H Y) (hu : ∀ i, StrictMono (u i))
    (v : 0 < k) (c : ∀ j ∉ S, Enough u F j (k + 1)) (h : j ∉ S)
    (f : Fails u Y k (Y j)) :
    (Y j).ncard = k + 1 ∧ ∃ l ∈ S, 2 ≤ (Y l).ncard ∧
      ∃ a ∈ Y l, Space.Link u H Y j a ∧ Available u H l (Y j ∪ (Y l \ {a})) := by
  obtain ⟨e,_,l,b,_,a,d,g,w,r⟩ := p.exit hu v h (c j h) f
  have two := p.tight.two p.second.base b
  refine ⟨e,l,?_,two,a,d,g,w⟩
  by_contra s
  have := r _ (p.enough s (c l s))
  omega

end FairMany.Ceiling
