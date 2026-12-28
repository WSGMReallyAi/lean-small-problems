module

public import Mathlib

/-!
# 由一阶计数和互异点对计数强迫空纤维

用于好约化素数上的有限覆盖。两个计数可在不同曲线上完成，
此处仅需纤维大小的统一上界。
-/

@[expose] public section
namespace Erdos677.EscapeFibers
open Finset

variable {I : Type*}

theorem moment (s : Finset I) (f : I → ℕ) {r : ℕ} (h : ∀ i ∈ s, f i ≤ r) :
    (∑ i ∈ s, f i * (f i - 1)) + r * s.card ≤
      r * ((∑ i ∈ s, f i) + (s.filter fun i => f i = 0).card) := by
  have h₁ (i : I) (hi : i ∈ s) :
      f i * (f i - 1) + r ≤ r * (f i + if f i = 0 then 1 else 0) := by
    by_cases hz : f i = 0
    · simp [hz]
    rw [ite_eq_right hz,add_zero]
    have he : r * (f i - 1) + r = r * f i := by
      rw [← Nat.mul_succ,show (f i - 1).succ = f i by omega]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (h i hi)) _).trans_eq he
  have ht := sum_le_sum h₁
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ r] at ht
  simpa using ht

theorem missing (s : Finset I) (f : I → ℕ) {r : ℕ} (h : ∀ i ∈ s, f i ≤ r)
    (hb : r * (∑ i ∈ s, f i) < (∑ i ∈ s, f i * (f i - 1)) + r * s.card) :
    ∃ i ∈ s, f i = 0 := by
  by_contra! hn
  have he : (s.filter fun i => f i = 0) = ∅ := filter_eq_empty_iff.mpr hn
  have ht := moment s f h
  rw [he,card_empty,add_zero] at ht
  exact hb.not_ge ht

end Erdos677.EscapeFibers
