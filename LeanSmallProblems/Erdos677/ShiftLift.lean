module

public import LeanSmallProblems.Erdos677.ShiftFiber

/-!
# 提升的精确分支规则

奇素数的子层，要么每个母类都能取零，要么每个母类都能取正负，
且此时只有零母类能取零。非零母类总能保持原符号。
-/

@[expose] public section
namespace Erdos677.ShiftLift
open Finset ShiftPulse ShiftFiber

variable {n k d q p : ℕ} {z : ℤ}

def can (n k d q p : ℕ) (z : ℤ) :=
  ∃ t ∈ range p, diff (n+t*q) k d (q*p) = z

theorem exists_iff : can n k d q p z ↔ 0 < #(signs n k d q p z) := by
  simp [can,signs,Finset.card_pos,Finset.Nonempty]

theorem census (n k d : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (#(signs n k d q p 1) : ℤ) - #(signs n k d q p (-1)) = diff n k d q ∧
    #(signs n k d q p 1) + #(signs n k d q p (-1)) + #(signs n k d q p 0) = p := by
  constructor
  · rw [signs,signs,← sum_boole,← sum_boole,← sum_sub_distrib,← project n k d hp hq]
    apply sum_congr rfl
    intro t _
    have := unit (n+t*q) k d (Nat.mul_pos hq hp)
    split_ifs <;> omega
  · have h₁ (z : ℤ) : #(signs n k d q p z) =
        ∑ t ∈ range p, if diff (n+t*q) k d (q*p) = z then 1 else 0 := by simp [signs]
    rw [h₁,h₁,h₁,← sum_add_distrib,← sum_add_distrib]
    have h₂ : ∑ _t ∈ range p, (1 : ℕ) = p := by simp
    refine Eq.trans ?_ h₂
    apply sum_congr rfl
    intro t _
    have := unit (n+t*q) k d (Nat.mul_pos hq hp)
    split_ifs <;> omega

theorem keep (hp : 0 < p) (hq : 0 < q) (he : diff n k d q = z) (hz : z ≠ 0) :
    can n k d q p z := by
  have := (census n k d hp hq).1
  have := unit n k d hq
  rw [exists_iff]
  rcases show z = 1 ∨ z = -1 by omega with rfl | rfl <;> omega

theorem quiet (hp : Odd p) (hq : 0 < q) (he : diff n k d q = 0) :
    can n k d q p 0 := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨h₁,h₂⟩ := census n k d (show 0 < p by omega) hq
  rw [exists_iff]
  omega

theorem exact (hp : 0 < p) (hq : 0 < q) (he : diff n k d q ≠ 0) :
    #(signs n k d q p 0) + 2*(width k d (q*p)/q) + 1 = p := by
  obtain ⟨h₁,h₂⟩ := census n k d hp hq
  have := band n k d hp hq (Or.inl rfl)
  have := band n k d hp hq (Or.inr rfl)
  omega

def full (k d q p : ℕ) := 2*(width k d (q*p)/q)+1 = p

theorem criterion (hp : Odd p) (hq : 0 < q) :
    can n k d q p 0 ↔ ¬full k d q p ∨ diff n k d q = 0 := by
  by_cases he : diff n k d q = 0
  · exact iff_of_true (quiet hp hq he) (Or.inr he)
  obtain ⟨s,hs⟩ := hp
  have := exact (show 0 < p by omega) hq he
  rw [exists_iff]
  unfold full
  omega

theorem both (hp : 2 ≤ p) (hq : 0 < q) (h : full k d q p) (n : ℕ)
    (hz : z = 1 ∨ z = -1) : can n k d q p z := by
  rw [exists_iff]
  have := (band n k d (show 0 < p by omega) hq hz).1
  unfold full at h
  omega

end Erdos677.ShiftLift
