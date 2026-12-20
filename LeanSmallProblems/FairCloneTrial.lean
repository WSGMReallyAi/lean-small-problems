module

public import LeanSmallProblems.FairClonePack

/-! The unmatched copy rules out an intact block anywhere in the market. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve
variable {G H S I : Type} [Finite G] [Finite H] [Finite S] [Finite I] {k n : ℕ}
  {P : Seed G k n} {F : Deck G H S k} {b : I} {X : I → Set (G ⊕ H)}

structure Trial (P : Seed G k n) (F : Deck G H S k) (b : I) (X : I → Set (G ⊕ H)) :
    Prop where
  agents : Nat.card I = Nat.card S + n
  part : Partitioned X
  po : Efficient (value (level P F b)) X
  fair : EF k (value (level P F b)) X

abbrev Low (F : Deck G H S k) (b : I) (X : I → Set (G ⊕ H)) (a : I) :=
  a ≠ b ∧ a ∉ winners F b X

omit [Finite G] [Finite H] [Finite I] [Finite S] in
lemma plain {i : I} (h : i ∉ winners F b X) (P : Seed G k n) :
    level P F b i (X i) = P.u (side b i) (base (X i)) :=
  (ite_eq_right (fun t ↦ h ⟨t.1,t.2.wins⟩)).trans (ite_eq_right h)

namespace Trial

lemma low (d : Trial P F b X) : ∃ a, Low F b X a := by
  have cap := ncard_insert_le b (winners F b X)
  have := wins_le F d.part.1 b
  have nn := P.agents
  by_contra! no
  have all : (univ : Set I) ⊆ insert b (winners F b X) := by
    intro i _
    by_contra t
    exact no i ⟨fun r ↦ t (.inl r),fun r ↦ t (.inr r)⟩
  have := ncard_le_ncard all
  rw [ncard_univ,d.agents] at this
  omega

lemma no_full (d : Trial P F b X) (j) : ¬ Full F (X j) := by
  obtain ⟨a,y,l⟩ := d.low
  rintro ⟨s,t⟩
  obtain ⟨D,_,c,u⟩ := d.fair a j
  have w : Wins F (X j \ D) := by
    have h := ncard_le_ncard_sdiff_add_ncard (F.block s) D
    rw [F.size] at h
    refine ⟨s,lt_of_lt_of_le (by omega : k < (F.block s \ D).ncard) (ncard_le_ncard ?_)⟩
    exact fun _ v ↦ ⟨v.1,t v.1,v.2⟩
  have z := (P.bound (side b a) (base (X a))).trans_le (level_win P F y w)
  exact (gain (v := level P F b) ((plain l P).trans_lt z)).not_ge u

lemma win (d : Trial P F b X) {i} (h : i ∈ winners F b X) :
    level P F b i (X i) = P.roof ∧ k+1 ≤ (X i).ncard := by
  obtain ⟨s,t⟩ := h.2
  exact ⟨(ite_eq_right (fun z ↦ d.no_full i z.2)).trans (ite_eq_left h),
    t.trans_le (ncard_le_ncard inter_subset_right)⟩

omit [Finite I] [Finite S] in
lemma test (d : Trial P F b X) {i} (l : i ∉ winners F b X) (j : I) :
    ∃ D : Set G, D.ncard ≤ k ∧
      P.u (side b i) (base (X j) \ D) ≤ P.u (side b i) (base (X i)) := by
  obtain ⟨D,_,t,u⟩ := d.fair i j
  refine ⟨base D,(base_le D).trans t,?_⟩
  have r : level P F b i (X j \ D) ≤ level P F b i (X i) :=
    (Prod.Lex.toLex_le_toLex.mp u).elim (fun h ↦ h.le) (fun h ↦ h.1.le)
  exact (level_base P F b i (X j \ D)).trans (r.trans_eq (plain l P))

end Trial
end FairMany.Clone
