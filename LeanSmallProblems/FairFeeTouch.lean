module

public import LeanSmallProblems.FairFeeBreak

/-! A closed class of priority agents cannot consist solely of singleton owners. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype I] [Fintype G] [Nonempty I]

theorem Closed.touch (c : Closed (obj u F p) W (Offer W X p w i) (D ∪ Cheapest p) S)
    (d : S ⊆ D ∪ Cheapest p) (s : S.Nonempty) (a : Desk u F p w ∅ W)
    (r : Rule u F p w k) (pos : ∀ j, 0 < p j) (hu : ∀ j, StrictMono (u j))
    (n : ¬ Solution u k) (f : (Free W).ncard = k)
    (h : ∀ l ∉ D, (W l).ncard = 1) : (S ∩ D).Nonempty := by
  by_contra e
  have off (j) (v : j ∈ S) : j ∉ D := fun t ↦ e ⟨j,v,t⟩
  have low (j) (v : j ∈ S) : j ∈ Cheapest p := (d v).resolve_left (off _ v)
  obtain ⟨j,t⟩ := s
  obtain ⟨Z,z,g,b,_⟩ := boost a.good hu {j} (by rw [ncard_singleton,f]; exact r.pos)
  obtain ⟨Y,l,y,m,_⟩ := r.next hu n z (fun q ↦ (a.pay q).trans (g q))
  have v : Meets (obj u F p) W Y := fun q ↦ (step (g q)).trans (m q)
  have inc : obj u F p j (W j) < obj u F p j (Y j) :=
    lt_of_lt_of_le (b := obj u F p j (Z j))
      (by rw [same (low j t),same (low j t)]; exact b j rfl) (m j)
  have intact (q) (u : q ∈ S) : ∃ r, Y r = W q ∧ r ∈ Cheapest p ∧ Rate w (p r) (W q) := by
    have fit := a.fit q (notMem_empty _)
    obtain ⟨z,o,v⟩ := fit.small (pos q) (h q (off q u))
    obtain ⟨r,g⟩ := y.part.2 z
    obtain ⟨l',u'⟩ := y.single o g
    have eq := u'.trans v.symm
    have y' := y.normal _ l'
    have same' := (y'.mark u').symm.trans (fit.mark v)
    exact ⟨r,eq,fun j ↦ same'.le.trans (low q u j),by rw [← eq]; exact y'⟩
  have o (q) (u : q ∈ S) (l) (z : Y l = W q) :
      l ∈ D ∪ Cheapest p ∧ Offer W X p w i q l (W q) := by
    obtain ⟨v,b⟩ := r.ne a.pay q
    obtain ⟨r,g,c,y'⟩ := intact q u
    have eq := y.part.1 (show v ∈ Y l by rwa [z]) (show v ∈ Y r by rwa [g])
    subst l
    exact ⟨Or.inr c,y',_,Or.inl rfl,Subset.rfl⟩
  obtain ⟨q,u,b⟩ := c.broken a.good (fun j _ ↦ r.ne a.pay j) o v t inc
  obtain ⟨r,g,_⟩ := intact q u
  exact b _ g

end FairMany.Fee
