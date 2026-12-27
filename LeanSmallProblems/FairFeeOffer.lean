module

public import LeanSmallProblems.FairFeeSink

/-! Offers of subpackages obey the recipient's own rate. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

open Hot (Market Trade trade_market)
variable [Fintype G]

def Offer (W X : I → Set G) (p : I → ℕ) (w : G → ℕ) (i j l : I) (A : Set G) :=
  Rate w (p l) A ∧ ∃ B, Trade W X i j l B ∧ A ⊆ B

lemma Desk.market (a : Desk u F p w ∅ W) (x : Feasible X) :
    Market (Offer W X p w i) W := by
  refine ⟨fun j ↦ ⟨a.fit j (notMem_empty _),_,Or.inl rfl,Subset.rfl⟩,?_⟩
  rintro j l q t A B n o ⟨_,V,d,s⟩ ⟨_,U,e,h⟩
  exact ((trade_market a.good x).apart n o d e).mono s h

theorem Opt.sink [Finite I] (a : Opt u F p w ∅ W) (x : Feasible X) (t : T.Nonempty) :
    ∃ S ⊆ T, S.Nonempty ∧ Closed (obj u F p) W (Offer W X p w i) T S := by
  apply sink_in (a.toDesk.market x) t
  intro Y y g m j
  have z : Desk u F p w ∅ Y := by
    refine ⟨y,above a.pay m,fun l _ ↦ ?_⟩
    obtain ⟨_,v,_⟩ := g l
    exact v
  exact a.top Y z (fun l _ ↦ m l) j (notMem_empty _)

lemma tree_offer (a : Desk u F p w ∅ W) (x : Row u F X p w k i)
    (v : ∀ j, 0 < p j) (g : Tree W X {i} (Path W X i ∅))
    (h : ∀ l ∉ Path W X i ∅, (W l).ncard = 1)
    (s : j ∈ Path W X i ∅) (n : l ≠ i) (t : (W j ∩ X l).Nonempty) :
    Offer W X p w i j l (X l) := by
  have z : l ∈ Path W X i ∅ := force_closed _ s _ (notMem_empty _) t
  refine ⟨x.normal _ n,_,Or.inr ⟨rfl,n,fun q d ↦ ?_⟩,Subset.rfl⟩
  by_cases b : q ∈ Path W X i ∅
  · exact tree_unique a.good g ⟨z,n⟩ s b t d
  obtain ⟨z,m,o⟩ := (a.fit q (notMem_empty _)).small (v q) (h q b)
  obtain ⟨u,t',e⟩ := d
  rw [o] at t'
  obtain rfl : u = z := mem_singleton_iff.mp t'
  obtain ⟨l',y,l''⟩ := t
  rw [(x.single m e).2] at l''
  exact a.good y (by rwa [o])

end FairMany.Fee
