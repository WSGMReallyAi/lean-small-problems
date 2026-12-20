module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Union

/-!
# Reducing the number of distinct moments in a sparse polynomial

Filtering monomials containing a variable amounts in characteristic zero to
applying its Euler operator. When the union is too large we can always keep
a nonempty fraction of at most 3/4. The set J is a certificate of the filters.
-/

@[expose] public section
namespace HomMoments
open Finset
variable {E I : Type*} [DecidableEq I]

theorem rare (s : Finset E) (f : E → Finset I) (L : ℕ)
    (hs : s.Nonempty) (size : ∀ e ∈ s, (f e).card ≤ L)
    (large : 4 * L < 3 * (s.biUnion f).card) :
    ∃ i, (s.filter fun e => i ∈ f e).Nonempty ∧
      4 * (s.filter fun e => i ∈ f e).card ≤ 3 * s.card := by
  let u := s.biUnion f
  let t := fun i => s.filter fun e => i ∈ f e
  have total : ∑ i ∈ u, (t i).card ≤ s.card * L := by
    simp only [t, Finset.card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _e ∈ s, L := by
        apply sum_le_sum
        intro e he
        rw [← card_filter]
        exact (card_le_card (show (u.filter (fun i => i ∈ f e)) ⊆ f e from
          fun _ h => (mem_filter.mp h).2)).trans (size e he)
      _ = _ := by simp
  by_contra! h
  have bad : ∑ i ∈ u, 3 * s.card ≤ ∑ i ∈ u, 4 * (t i).card := by
    apply sum_le_sum
    intro i hi
    obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
    exact (h i ⟨e,mem_filter.mpr ⟨he,hi⟩⟩).le
  rw [sum_const, ← mul_sum] at bad
  change u.card * (3 * s.card) ≤ 4 * ∑ i ∈ u, (t i).card at bad
  apply (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right large (card_pos.mpr hs)))
  calc
    _ = u.card * (3 * s.card) := by dsimp [u]; ac_rfl
    _ ≤ _ := bad
    _ ≤ 4 * (s.card * L) := Nat.mul_le_mul_left _ total
    _ = _ := by ac_rfl

theorem prune (s : Finset E) (f : E → Finset I) (L : ℕ)
    (hs : s.Nonempty) (size : ∀ e ∈ s, (f e).card ≤ L) :
    ∃ (J : Finset I) (t : Finset E), t.Nonempty ∧
      (∀ e, e ∈ t ↔ e ∈ s ∧ J ⊆ f e) ∧
      4 ^ J.card ≤ 3 ^ J.card * s.card ∧ 3 * (t.biUnion f).card ≤ 4 * L := by
  by_cases h : 4 * L < 3 * (s.biUnion f).card
  · obtain ⟨i,hi,small⟩ := rare s f L hs size h
    let r := s.filter fun e => i ∈ f e
    have hr : r.Nonempty := hi
    have b : 4 * r.card ≤ 3 * s.card := small
    have lt : r.card < s.card := by have := card_pos.mpr hs; omega
    obtain ⟨J,t,ht,eq,pow,good⟩ := prune r f L hr
      (fun e he => size e (mem_filter.mp he).1)
    refine ⟨insert i J,t,ht,?_,?_,good⟩
    · intro e
      rw [eq,show e ∈ r ↔ _ from mem_filter,insert_subset_iff,and_assoc]
    · by_cases mem : i ∈ J
      · rw [insert_eq_of_mem mem]
        exact pow.trans (Nat.mul_le_mul_left _ lt.le)
      rw [card_insert_of_notMem mem, pow_succ', pow_succ']
      calc
        _ ≤ 4 * (3 ^ J.card * r.card) := Nat.mul_le_mul_left _ pow
        _ = 3 ^ J.card * (4 * r.card) := by ac_rfl
        _ ≤ 3 ^ J.card * (3 * s.card) := Nat.mul_le_mul_left _ b
        _ = _ := by ac_rfl
  · refine ⟨∅,s,hs,by simp,?_,le_of_not_gt h⟩
    simpa using (show 1 ≤ s.card from card_pos.mpr hs)
termination_by s.card

end HomMoments
