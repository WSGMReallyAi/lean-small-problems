module

public import LeanSmallProblems.FairCloneMove

/-! If a block were spare, two small copies would force a large transfer from b. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve
variable {G H S I : Type} [Finite G] [Finite H] [Finite S] [Finite I] {k n : ℕ}
  {P : Seed G k n} {F : Deck G H S k} {b : I} {X : I → Set (G ⊕ H)}

namespace Trial

lemma limit (d : Trial P F b X) (a : I) (e : a ≠ b)
    (room : (insert a (winners F b X)).ncard ≤ Nat.card S) :
    (X a).ncard ≤ 2*k ∧ (a ∉ winners F b X → (X a).ncard ≤ k) := by
  have step (t : k+1 ≤ (X a).ncard) (u : a ∈ winners F b X → 2*k+1 ≤ (X a).ncard) :
      False := by
    refine d.promote e room t u (t := (X b).ncard) le_rfl Subset.rfl (base_le _)
      (.inl le_rfl) ?_
    exact fun i h _ ↦ disjoint_left.mpr fun _ l r ↦ h.1 (d.part.1 r l)
  exact ⟨by by_contra! n; exact step (by omega) (fun _ ↦ n),
    fun h ↦ le_of_not_gt fun t ↦ step t (fun u ↦ False.elim (h u))⟩

lemma cap (d : Trial P F b X) {i} (h : i ∈ winners F b X) : (X i).ncard ≤ 2*k :=
  (d.limit i h.1 (by rw [insert_eq_of_mem h]; exact wins_le F d.part.1 b)).1

lemma excess (d : Trial P F b X) (vac : (winners F b X).ncard < Nat.card S) :
    n*k+2*k+4 ≤ (X b).ncard ∧ (base (X b)).ncard ≤ n*k+k := by
  classical
  let := Fintype.ofFinite I
  have z (a) (e : a ≠ b) := d.limit a e ((ncard_insert_le a _).trans vac)
  obtain ⟨a,ab,u⟩ := d.low
  have small := (z a ab).2 u
  constructor
  · have each (i) : (X i).ncard + (if i = b then k else 0) ≤
        k + (if i ∈ winners F b X then k else 0) + (if i = b then (X b).ncard else 0) := by
      by_cases e : i = b
      · subst i; simp [winners,Nat.add_comm]
      have t := z i e
      rw [ite_eq_right e,ite_eq_right e]
      split
      · omega
      · rename_i q; exact Nat.add_le_add_right (t.2 q) _ |>.trans (by omega)
    have y := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ each i)
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,d.part.sum_sizes,Nat.card_sum,
      ← Nat.card_eq_fintype_card,d.agents,Nat.add_mul] at y
    have e : Finset.univ.filter (· ∈ winners F b X) = (winners F b X).toFinset := by ext; simp
    rw [← Finset.sum_filter,e,Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card'] at y
    have size := P.goods
    have f := F.count
    have t := Nat.mul_le_mul_right k vac
    rw [Nat.succ_mul] at t
    rw [← Nat.mul_assoc,Nat.mul_comm (Nat.card S) 2,Nat.mul_assoc] at f
    rw [Nat.mul_assoc,Nat.mul_comm k n] at size
    omega
  obtain ⟨E,t,w⟩ := d.test u b
  have s := (base_le (X a)).trans small
  rw [show side b a = true by simp [side,ab]] at w
  have q := le_of_not_gt (fun r ↦ (P.small _ _ s r).not_ge w)
  have := ncard_le_ncard_sdiff_add_ncard (base (X b)) E
  omega

theorem saturated (d : Trial P F b X) : (winners F b X).ncard = Nat.card S := by
  refine le_antisymm (wins_le F d.part.1 b) (le_of_not_gt fun vac ↦ ?_)
  obtain ⟨large,small⟩ := d.excess vac
  obtain ⟨x,miss⟩ : ∃ x, x ∉ base (X b) := by
    by_contra! all
    rw [eq_univ_of_forall all,ncard_univ] at small
    have sz := P.goods
    rw [Nat.mul_assoc,Nat.mul_comm k n] at sz
    have := Nat.mul_le_mul_right k P.agents
    omega
  obtain ⟨j,hx⟩ := d.part.2 (inl x)
  obtain ⟨a,l,r⟩ : ∃ a, Low F b X a ∧ (Low F b X j → j = a) := by
    by_cases h : Low F b X j
    · exact ⟨j,h,fun _ ↦ rfl⟩
    obtain ⟨a,l⟩ := d.low
    exact ⟨a,l,fun y ↦ False.elim (h y)⟩
  have sz := ncard_insert_le x (base (X b))
  refine d.promote l.1 ((ncard_insert_le a _).trans vac) (r := k+1) le_rfl
    (fun h ↦ False.elim (l.2 h)) (t := (insert x (base (X b))).ncard) (by omega)
    (subset_insert _ _) le_rfl (.inr (ssubset_insert miss)) ?_
  intro i u e
  apply disjoint_left.mpr
  rintro y (rfl|w) v
  · have eq := d.part.1 hx v
    exact e (eq.symm.trans (r (eq.symm ▸ u)))
  exact u.1 (d.part.1 v w)

end Trial
end FairMany.Clone
