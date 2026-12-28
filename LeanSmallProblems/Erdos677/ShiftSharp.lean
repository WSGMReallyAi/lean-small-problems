module

public import LeanSmallProblems.Erdos677.ShiftGlue

/-!
# 固定平移的整除界可达，以及联合高层后的排除定理
-/

@[expose] public section
namespace Erdos677.ShiftSharp
open Finset ShiftTree ShiftPeak ShiftRatio Period

variable {k d p n : ℕ}

theorem abs_bound (hp : p.Prime) (hk : 0 < k) (hd : 0 < d) (n : ℕ) :
    |amount n k d p| ≤ (allowance k d).factorization p := by
  rw [ShiftRatio.read _ _ _ hp,ShiftRatio.exponent hp hk hd]
  exact bound _ _ _ _ hp.pos

theorem orthant (hk : 0 < k) (hd : 0 < d) (w : ℕ → ℤ)
    (hw : ∀ p, Nat.Prime p → w p = 1 ∨ w p = -1) (H : ℕ) :
    ∃ n, H ≤ n ∧ ∀ p, Nat.Prime p →
      amount n k d p = w p * (allowance k d).factorization p := by
  let s := (allowance k d).primeFactors
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have ha : ∀ p ∈ s, ∃ x a : ℕ, ∀ y, y ≡ x [MOD p ^ a] →
      amount y k d p = w p * (allowance k d).factorization p := by
    intro p h
    obtain ⟨n,he⟩ := saturate (hs p h) hk hd (hw p (hs p h))
    exact ⟨n,_,fun _ ht => (unchanged (hs p h) ht d).trans he⟩
  obtain ⟨n,hn,he⟩ := ShiftGlue.lift hs _ ha H
  refine ⟨n,hn,fun p hp => ?_⟩
  by_cases h : p ∈ s
  · exact he p h
  · have ht : ¬p ∣ allowance k d :=
      fun hv => h (Nat.mem_primeFactors.mpr ⟨hp,hv,(positive _ _).ne'⟩)
    have hb := abs_bound hp hk hd n
    rw [Nat.factorization_eq_zero_of_not_dvd ht,Nat.cast_zero,abs_le] at hb
    rw [Nat.factorization_eq_zero_of_not_dvd ht,Nat.cast_zero,mul_zero]
    omega

theorem sharp (hk : 0 < k) (hd : 0 < d) (H : ℕ) :
    ∃ n, H ≤ n ∧ loss (n + d) k = allowance k d * loss n k := by
  obtain ⟨n,hn,he⟩ := orthant hk hd (fun _ => 1) (fun _ _ => Or.inl rfl) H
  refine ⟨n,hn,Nat.eq_of_factorization_eq (loss_pos _ _).ne'
    (Nat.mul_pos (positive _ _) (loss_pos _ _)).ne' ?_⟩
  intro p
  by_cases hp : p.Prime
  · have h := he p hp
    rw [amount,one_mul] at h
    rw [Nat.factorization_mul (positive _ _).ne' (loss_pos _ _).ne',Finsupp.add_apply]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem divisor (hk : 0 < k) (hd : 0 < d) (p : ℕ) (hp : Nat.Prime p)
    (he : lcmInterval (n + d) k = lcmInterval n k) :
    |amount n k d p| ≤ if p = 2 then ((allowance k d).factorization p : ℤ)
      else (limit k d p : ℤ) := by
  split
  · exact abs_bound hp hk hd n
  · rename_i h
    exact (compatible hp (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h)) hk).mp
      ⟨n,rfl,by rw [agree,he]⟩

theorem exclude (hk : 0 < k) (hd : k ≤ d)
    (h : ∀ p, Nat.Prime p → p ∣ allowance k d → p ≠ 2 ∧ limit k d p = 0) (n : ℕ) :
    lcmInterval (n + d) k ≠ lcmInterval n k := by
  intro he
  have hd' := hk.trans_le hd
  have ht : loss (n + d) k = loss n k := by
    apply Nat.eq_of_factorization_eq (loss_pos _ _).ne' (loss_pos _ _).ne'
    intro p
    by_cases hp : p.Prime
    · have hz : |amount n k d p| ≤ 0 := by
        by_cases hv : p ∣ allowance k d
        · obtain ⟨h₂,hl⟩ := h p hp hv
          simpa only [ite_eq_right h₂,hl,Nat.cast_zero] using divisor hk hd' p hp he
        · simpa only [Nat.factorization_eq_zero_of_not_dvd hv,Nat.cast_zero] using
            abs_bound hp hk hd' n
      rw [abs_le,amount] at hz
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hs := Period.strict hk (by omega) he
  rw [coef,coef,ht] at hs
  exact (lt_irrefl _ hs)

end Erdos677.ShiftSharp
