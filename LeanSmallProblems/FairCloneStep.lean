module

public import LeanSmallProblems.FairCloneScore

/-! The construction can be iterated. The small-bundle bound accumulates
only k additional goods per new participant. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}

variable [Finite G] [Finite H] [Finite S]

lemma scattered (F : Deck G H S k) (B : Set (G ⊕ H)) (t : ¬ Wins F B) :
    B.ncard ≤ (base B).ncard + Nat.card S * k := by
  classical
  let := Fintype.ofFinite S
  let R s := F.block s ∩ B
  have p : Feasible R := fun _ _ _ u v ↦ F.dis u.1 v.1
  have sub : B ⊆ (inl '' base B) ∪ ⋃ s, R s := by
    rintro (x|y) v
    · exact .inl ⟨x,v,rfl⟩
    obtain ⟨s,e⟩ := F.covers y
    exact .inr (mem_iUnion.mpr ⟨s,e,v⟩)
  refine (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans ?_)
  rw [ncard_image_of_injective _ inl_injective,← p.sum_sizes,Nat.card_eq_fintype_card]
  apply Nat.add_le_add_left
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    (le_of_not_gt (fun q ↦ t ⟨i,q⟩) : (R i).ncard ≤ k))

noncomputable def nextRank (P : Seed G k n) (F : Deck G H S k) (c : Bool) :=
  level P F false c

lemma next_small (P : Seed G k n) (F : Deck G H S k) (A B : Set (G ⊕ H))
    (t : A.ncard ≤ k) (q : (Nat.card S + n) * k < B.ncard) :
    code (nextRank P F true) A < code (nextRank P F true) B := by
  have no : ¬ Wins F A := by
    rintro ⟨s,v⟩
    exact v.not_ge ((ncard_le_ncard inter_subset_right).trans t)
  have eq : nextRank P F true A = P.u true (base A) := by
    have nf : ¬ Full F A := fun t ↦ no t.wins
    simp [nextRank,level,side,nf,no]
  apply code_lt
  rw [eq]
  by_cases h : Wins F B
  · exact (P.bound _ _).trans_le (level_win P F (by decide : true ≠ false) h)
  have z := scattered F B h
  rw [Nat.add_mul] at q
  exact (P.small (base A) (base B) ((base_le _).trans t) (by omega)).trans_le
    (by simpa [side,nextRank] using level_base P F false true B)

omit [Finite G] [Finite H] [Finite S] in
lemma next_side (P : Seed G k n) (F : Deck G H S k) (b i : I) :
    nextRank P F (side b i) = level P F b i := by
  classical
  funext A
  by_cases e : i = b <;> simp [nextRank,level,side,e]

noncomputable def Seed.extend (P : Seed G k n) (F : Deck G H S k) :
    Seed (G ⊕ H) k (Nat.card S+n) where
  agents := P.agents.trans (Nat.le_add_left _ _)
  goods := by
    rw [Nat.card_sum,Nat.mul_add,Nat.mul_comm (2*k) (Nat.card S)]
    have := F.count; have := P.goods; omega
  u c := code (nextRank P F c)
  mono c := code_mono (level_mono P F false c)
  small := next_small P F
  ties _ _ _ := code_tie
  roof := (P.roof+1+1)*scale (G ⊕ H)
  bound c A := by
    apply code_bound
    have t := P.bound (side false c) (base A)
    unfold nextRank level; split_ifs <;> omega
  fails := by
    intro I _ b card X p po e
    simp_rw [next_side] at po e
    obtain ⟨y,w⟩ := code_fails po e
    exact (show Trial P F b X from ⟨card,p,y,w⟩).impossible

end FairMany.Clone
