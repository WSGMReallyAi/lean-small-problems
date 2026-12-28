module

public import LeanSmallProblems.Erdos677.RootSplit
public import LeanSmallProblems.Erdos677.QuotientDecision

/-!
# 任意长度的统一间距终止定理

不假设满次数、曲线不可约或任何外部高度定理。常数只依赖 k，
适用于同一间距的全部分解 d = u r。小余因子分支得到有限性，未断言为空。
-/

@[expose] public section
namespace Erdos677.ContactTotal
open Finset Period ContactCover QuotientRead
noncomputable section

variable {k : ℕ}

/-- 低次分支已经有高度界，满次数分支对全部真子集统一处理。 -/
theorem locations (hk : 0 < k) :
    ∃ C : ℕ, ∀ n d r, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
      ∀ S ⊆ Ioc 0 k, #S < k → d ≤ covered n d S * r → d ≤ C * r ^ order k := by
  obtain ⟨H,hH⟩ := RootSplit.beyond hk
  obtain ⟨C,hC⟩ := ContactWidth.uniform hk k
  refine ⟨max H C,fun n d r hd he S hs ht hr => ?_⟩
  rcases lt_or_ge H (n+d) with hh|hh
  · exact (hC n d r hd he (hH n d hd he hh) S hs ht hr).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hp : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hr; omega)
  exact (show d ≤ max H C by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem factors (hk : 0 < k) :
    ∃ C : ℕ, ∀ n d u r, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
      d = u * r → #u.primeFactors < k → d ≤ C * r ^ order k := by
  obtain ⟨H,hH⟩ := RootSplit.beyond hk
  obtain ⟨C,hC⟩ := ContactFactors.joint hk k
  refine ⟨max H C,fun n d u r hd he hf ht => ?_⟩
  rcases lt_or_ge H (n+d) with hh|hh
  · exact (hC n d u r hd he (hH n d hd he hh) hf ht).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hp : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hf; omega)
  exact (show d ≤ max H C by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem stop (hk : 0 < k) :
    ∃ H : ℕ, ∀ n d u r, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
      d = u * r → #u.primeFactors < k → r ^ (2 * order k) ≤ d → n + d ≤ H := by
  obtain ⟨C,hC⟩ := factors hk
  refine ⟨2 * Nat.lcmUpto k * k * C^2,fun n d u r hd he hf ht hs => ?_⟩
  have hv := Nat.pow_le_pow_left (hC n d u r hd he hf ht) 2
  rw [mul_pow,← pow_mul,mul_comm (order k) 2,sq d] at hv
  have hu := Nat.le_of_mul_le_mul_right (hv.trans (Nat.mul_le_mul_left _ hs))
    (by omega : 0 < d)
  have hh := (Recurrence.height_gap (m := n+d) rfl hk hd le_rfl he.dvd).trans
    (Nat.mul_le_mul_left _ hu)
  omega

theorem failure (hk : 0 < k) :
    ∃ H : ℕ, ∀ n d u r, k ≤ d → H < n + d → d = u * r → #u.primeFactors < k →
      r ^ (2 * order k) ≤ d → ∃ i ∈ Ioc 0 k, ¬ row (n+d) n k 3 (n+d+i) := by
  obtain ⟨H,hH⟩ := stop hk
  refine ⟨H,fun n d u r hd hh hf ht hs => ?_⟩
  exact (QuotientDecision.witness hk (by omega)).mp fun he => hh.not_ge (hH n d u r hd he hf ht hs)

theorem finite (hk : 0 < k) :
    {z : ℕ × ℕ | z.2 + k ≤ z.1 ∧ lcmInterval z.1 k = lcmInterval z.2 k ∧
      #(z.1-z.2).primeFactors < k}.Finite := by
  obtain ⟨H,hH⟩ := stop hk
  apply (Set.finite_Iic (H,H)).subset
  rintro ⟨m,n⟩ ⟨hm,he,ht⟩
  change n+k ≤ m at hm
  change lcmInterval m k = lcmInterval n k at he
  have hv : n + (m-n) = m := by omega
  have hh := hH n (m-n) (m-n) 1 (by omega) (by rwa [hv]) (by simp) ht (by rw [one_pow]; omega)
  exact ⟨show m ≤ H by omega,show n ≤ H by omega⟩

end
end Erdos677.ContactTotal
