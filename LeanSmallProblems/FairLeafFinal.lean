module

public import LeanSmallProblems.FairLeafHall

/-! A supply threshold and its two-coefficient version, including the joint price endpoint. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

def slackUnit (k t : ℕ) := if t ≤ k then 1 else (0 : ℕ)

variable [Fintype I] [Finite G] [Nonempty I]

theorem Billable.threshold (c : Billable u k p) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (m : Nat.card G < Nat.card I + k + (∑ j, p j) + slackUnit k (∑ j, p j)) :
    Solution u k := by
  by_contra n
  obtain ⟨F,b⟩ := Ceiling.obstruction hu h n
  have d : Paid u F p := fun X x g ↦ c X x (b.pay g)
  apply n
  apply d.solve hu h b.att b.pos b.cap
  · unfold slackUnit at m
    split at m <;> omega
  intro e
  unfold slackUnit at m
  split at m <;> omega

theorem affine_bill {a' b' : ℝ} (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (c : HallBill u k p)
    (m : (Nat.card G : ℝ) ≤ a' * Nat.card I + b' * k)
    (l : (a' - 1) * Nat.card I + (b' - 1) * k <
      ((∑ j, p j : ℕ) : ℝ) + slackUnit k (∑ j, p j)) :
    Solution u k := by
  apply (hall_bill_iff.mp c).threshold hu h
  have t : (Nat.card G : ℝ) < (Nat.card I : ℝ) + k +
      ((∑ j, p j : ℕ) : ℝ) + slackUnit k (∑ j, p j) := by linarith
  exact_mod_cast t

theorem twice_bill (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k)
    (l : Nat.card G ≤ Nat.card I + k + ∑ j, cheapestCost u k j) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  apply (cheapest_cost (k := k) hu).threshold hu h
  unfold slackUnit
  split <;> omega

/-- These minima need not occur in a common allocation. -/
theorem separate_minima (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k) :
    Nat.card I + k + ∑ j, cheapestCost u k j < Nat.card G ∧
    ∀ j, ∃ Y, Feasible Y ∧ (∀ l, Pays (u l) k (Y l)) ∧
      (Y j).ncard = cheapestCost u k j + 1 := by
  obtain ⟨_,b⟩ := Ceiling.obstruction hu h n
  obtain ⟨Y,y,r⟩ := b.att
  exact ⟨lt_of_not_ge (fun l ↦ n (twice_bill hu h m l)),cheapest_attained hu y (b.pay r)⟩

end FairMany.Retain
