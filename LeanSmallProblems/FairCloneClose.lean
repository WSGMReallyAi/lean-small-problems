module

public import LeanSmallProblems.FairCloneClean

/-! Project to the original two types, keeping ties and arbitrary Pareto challenges. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}
variable [Finite G] [Finite H] [Finite S] [Finite I]
  {P : Seed G k n} {F : Deck G H S k} {b : I} {X : I → Set (G ⊕ H)}

namespace Trial

theorem impossible (d : Trial P F b X) : False := by
  classical
  let W := winners F b X
  let J := ↥(Wᶜ : Set I)
  let f : J → I := Subtype.val
  let a : J := ⟨b,fun h ↦ h.1 rfl⟩
  have eq (i : J) : side a i = side b (f i) := by
    have t : i = a ↔ f i = b := Subtype.ext_iff
    simp [side,t]
  have card : Nat.card J = n := by
    unfold J
    rw [Nat.card_coe_set_eq,ncard_compl,d.agents,show W.ncard = Nat.card S from d.saturated]
    omega
  have low (i : J) : f i ∉ winners F b X := i.property
  let U (i : J) := P.u (side a i)
  have id (i : J) : level P F b (f i) (X (f i)) = U i (base (X (f i))) := by
    unfold U; rw [eq,plain (low i) P]
  have pay (i : J) (A : Set (G ⊕ H)) : U i (base A) ≤ level P F b (f i) A := by
    unfold U; rw [eq]; exact level_base _ _ _ _ _
  have r : Restriction U (value (level P F b)) f inl X := by
    constructor
    · intro x j v
      obtain ⟨i,l,u⟩ := d.clean x
      exact ⟨⟨i,l⟩,d.part.1 u v⟩
    · intro i A t
      exact gain ((id i).trans_lt (t.trans_le (pay i A)))
    intro i A e t
    rcases t.eq_or_lt with h|h
    · have q := P.ties (side a i) _ _ h
      have z : (X (f i)).ncard = A.ncard := by
        have split (B : Set (G ⊕ H)) :
            B.ncard = (base B).ncard + (B \ range inl).ncard := by
          rw [base,← ncard_image_of_injective (inl ⁻¹' B) inl_injective,
            image_preimage_eq_inter_range,
            ncard_inter_add_ncard_sdiff_eq_ncard]
        rw [split,split A,e]
        exact congrArg (· + _) q
      have le := (id i).trans_le (h.trans_le (pay i A))
      exact Prod.Lex.toLex_le_toLex.mpr
        (le.eq_or_lt.elim (fun t ↦ .inr ⟨t,z.le⟩) Or.inl)
    exact (gain (v := level P F b) ((id i).trans_lt (h.trans_le (pay i A)))).le
  apply P.fails a card _ (r.partition Subtype.val_injective d.part)
    (r.efficient Subtype.val_injective inl_injective d.part.1 d.po)
  intro i j
  obtain ⟨D,t,h,w⟩ := d.fair (f i) (f j)
  exact ⟨inl ⁻¹' D,preimage_mono t,(preimage_size inl_injective D).trans h,
    le_of_not_gt fun l ↦ (r.strict i (X (f j) \ D) l).not_ge w⟩

end Trial
end FairMany.Clone
