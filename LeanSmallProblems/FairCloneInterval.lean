module

public import LeanSmallProblems.FairCloneDeck

/-! Exact projection of variable block sizes, retaining any specified reuse vector. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum
variable {G H S : Type} {k : ℕ} [Finite G] [Finite H] [Fintype S]

lemma fill_interval (lo hi : S → ℕ) (bounds : ∀ i, lo i ≤ hi i) (h : ℕ)
    (low : ∑ i, lo i ≤ h) (high : h ≤ ∑ i, hi i) :
    ∃ t : S → ℕ, (∀ i, lo i ≤ t i ∧ t i ≤ hi i) ∧ ∑ i, t i = h := by
  classical
  induction h with
  | zero => exact ⟨lo,fun i ↦ ⟨le_rfl,bounds i⟩,by omega⟩
  | succ h ih =>
    rcases low.eq_or_lt with e|e
    · exact ⟨lo,fun i ↦ ⟨le_rfl,bounds i⟩,e⟩
    obtain ⟨t,p,q⟩ := ih (by omega) (by omega)
    obtain ⟨i,lt⟩ : ∃ i, t i < hi i := by
      by_contra! bad
      have := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ bad i)
      omega
    refine ⟨fun j ↦ t j + if j = i then 1 else 0,fun j ↦ ?_,?_⟩
    · dsimp only; split
      · subst j; have := p i; omega
      · simpa using p j
    simp [Finset.sum_add_distrib,q]

def FitsReuse (k g h : ℕ) (a : S) (r : S → ℕ) :=
  r a = 0 ∧ (∀ i, r i ≤ k) ∧ ∑ i, r i ≤ g ∧ Nat.card S * (2*k) ≤ h ∧
    Nat.card S * (k+1) + k ≤ h ∧ h + ∑ i, r i ≤ Nat.card S * (2*k+1)

theorem deck_iff (a : S) (r : S → ℕ) :
    (∃ F : Deck G H S k, F.first = a ∧ F.reuse = r) ↔
      FitsReuse k (Nat.card G) (Nat.card H) a r := by
  classical
  let lo (i : S) := k+1 + if i = a then k else 0
  have total : ∑ i, lo i = Nat.card S * (k+1) + k := by
    simp [lo,Finset.sum_add_distrib,Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨F,ha,rfl⟩
    let L i := F.block i \ range inl
    have parts (i) : F.reuse i + (L i).ncard = (F.block i).ncard :=
      ncard_inter_add_ncard_sdiff_eq_ncard _ _
    have zero : F.reuse a = 0 := by
      rw [← ha,Deck.reuse,disjoint_iff_inter_eq_empty.mp F.clear,ncard_empty]
    have dis : Feasible L := fun _ _ _ p q ↦ F.dis p.1 q.1
    have eq : ⋃ i, L i = range inr := by
      ext x; cases x with
      | inl x => simp [L]
      | inr x => simpa [L] using F.covers x
    have size : ∑ i, (L i).ncard = Nat.card H := by
      rw [dis.sum_sizes,eq,ncard_range_of_injective inr_injective]
    refine ⟨zero,fun i ↦ ?_,?_,F.count,?_,?_⟩
    · have := F.upper i
      have f : k+1 ≤ (L i).ncard := F.fresh i
      have := parts i
      omega
    · have d : Feasible (fun i ↦ F.block i ∩ range inl) := fun _ _ _ p q ↦ F.dis p.1 q.1
      unfold Deck.reuse
      rw [d.sum_sizes]
      exact (ncard_le_ncard (iUnion_subset fun i ↦ inter_subset_right)).trans_eq
        (ncard_range_of_injective inl_injective)
    · rw [← total,← size]
      apply Finset.sum_le_sum
      intro i _
      by_cases e : i = a
      · subst i
        have := parts a
        have big : (F.block a).ncard = 2*k+1 := by rw [← ha,F.large]
        simp [lo]; omega
      simpa [lo,e,L] using F.fresh i
    rw [← size,add_comm,← Finset.sum_add_distrib]
    simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ (parts i).trans_le (F.upper i))
  rintro ⟨z,limit,stock,extra,minimal,maximal⟩
  let hi i := 2*k+1 - r i
  have top : ∑ i, hi i + ∑ i, r i = Nat.card S * (2*k+1) := by
    rw [← Finset.sum_add_distrib]
    have e (i) : hi i + r i = 2*k+1 := Nat.sub_add_cancel (by have := limit i; omega)
    simp [e,Nat.card_eq_fintype_card]
  have b (i) : lo i ≤ hi i := by
    have := limit i
    unfold lo hi
    split
    · subst i; omega
    omega
  obtain ⟨t,p,q⟩ := fill_interval lo hi b (Nat.card H) (by omega) (by omega)
  apply flexible_deck a r t z _ _ _ stock q extra
  · have := p a; simp [hi,lo,z] at this; omega
  · intro i; have := p i; unfold hi at this; have := limit i; omega
  · intro i; have := p i; unfold lo at this; omega

end FairMany.Clone
