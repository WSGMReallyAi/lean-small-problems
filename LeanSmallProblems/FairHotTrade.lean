module

public import LeanSmallProblems.FairHotEscape

/-! Wholesale trades and simultaneous moves involving only one source of used goods. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

def Trade (W X : I → Set G) (i j l : I) (A : Set G) :=
  A = W j ∨ (A = X l ∧ l ≠ i ∧ ∀ q, (W q ∩ A).Nonempty → j = q)

lemma trade_market (w : Feasible W) (x : Feasible X) : Market (Trade W X i) W := by
  refine ⟨fun _ ↦ Or.inl rfl,?_⟩
  intro j l q t A B n o a b
  rw [disjoint_left]
  rintro z p r
  rcases a with rfl|⟨rfl,_,v⟩ <;> rcases b with rfl|⟨rfl,_,g⟩
  · exact n (w p r)
  · exact n (g _ ⟨z,p,r⟩).symm
  · exact n (v _ ⟨z,r,p⟩)
  exact o (x p r)

lemma Opt.trade (w : Opt u F U b ∅ W) (x : Row u F X U k b i)
    (t : Trade W X i j l A) : Unit b U A := by
  rcases t with e|⟨e,s,_⟩
  · rw [e]; exact w.fit _ (notMem_empty _)
  rw [e]; exact x.normal l s

variable [Finite G]

lemma tree_trade (w : Desk u F U b ∅ W) (x : Row u F X U k b i)
    (p : 0 < b) (g : Tree W X {i} (Path W X i ∅))
    (h : ∀ l ∉ Path W X i ∅, (W l).ncard = 1)
    (s : j ∈ Path W X i ∅) (n : l ≠ i) (t : (W j ∩ X l).Nonempty) :
    Trade W X i j l (X l) := by
  have z : l ∈ Path W X i ∅ := force_closed _ s _ (notMem_empty _) t
  refine Or.inr ⟨rfl,n,fun q d ↦ ?_⟩
  by_cases v : q ∈ Path W X i ∅
  · exact tree_unique w.good g ⟨z,n⟩ s v t d
  rcases (w.fit q (notMem_empty _)).split with a|⟨b',m,a⟩
  · have := h _ v
    have := a.1
    omega
  obtain ⟨z,t',e⟩ := d
  rw [a] at t'
  obtain rfl : z = b' := mem_singleton_iff.mp t'
  obtain ⟨l',y,l''⟩ := t
  rw [(x.single m e).2] at l''
  exact w.good y (by rwa [a])

end FairMany.Hot
