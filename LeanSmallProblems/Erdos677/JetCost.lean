module

public import LeanSmallProblems.Erdos677.JetDivisor

/-!
# 从全部首项系数导出高度矛盾

每个格允许使用不同阶数。外部输入为局部截断恒等式、首项系数上界与总交数上界。
-/

@[expose] public section
namespace Erdos677.Jets
open Finset MvPolynomial Packets

/-- 在两个有理坐标下检验 p 进首项时只要有限多项式恒等式。 -/
structure LocalData (m n k : ℕ) (z : ℕ × ℕ) (r : ℕ) (a : ℤ) where
  p : Bool → ℚ
  T : MvPolynomial Bool ℤ
  Z : MvPolynomial Bool ℤ
  U : MvPolynomial Bool ℤ
  V : MvPolynomial Bool ℤ
  J : MvPolynomial Bool ℤ
  R : MvPolynomial Bool ℤ
  coord : ∀ i, ∃ b : ℤ, p i * (Nat.lcmUpto k) = (cell m n z : ℚ) * b
  base : eval 0 T = 0
  unit : eval 0 U = 1
  lead : eval 0 V = a
  nonzero : aeval p T ≠ 0 ∨ aeval p Z ≠ 0
  first : aeval p (Z * U + T ^ (r + 1) * J) = 0
  second : aeval p (Z * R + T ^ r * V) = 0

theorem divisor {m n k : ℕ} {z : ℕ × ℕ} {r : ℕ} {a : ℤ}
    (c : LocalData m n k z r a) : packet m n k z ∣ a.natAbs := by
  rw [← c.lead]
  exact packet_dvd_coeff m n k z c.p c.coord c.T c.Z c.U c.V c.J c.R r
    c.base c.unit c.nonzero c.first c.second

theorem region {m n k : ℕ} (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℕ) (a : ℕ × ℕ → ℤ)
    (h : ∀ z ∈ S, Nonempty (LocalData m n k z (r z) (a z))) :
    (∏ z ∈ S, packet m n k z) ∣ ∏ z ∈ S, (a z).natAbs := by
  apply prod_dvd_prod_of_dvd
  intro z hz
  exact divisor (Classical.choice (h z hz))

open scoped Nat in
theorem cost {m n k D B C : ℕ} (hk : 0 < k) (hc : 0 < C)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (r : ℕ × ℕ → ℕ) (a : ℕ × ℕ → ℤ)
    (hr : ∑ z ∈ grid k, r z ≤ k * D)
    (hu : ∀ z ∈ grid k, 0 < (a z).natAbs ∧ (a z).natAbs ≤ B * C ^ r z)
    (h : ∀ z ∈ grid k, Nonempty (LocalData m n k z (r z) (a z))) :
    (m + 1)^k ≤ (k - 1)! * Nat.lcmUpto k * (B^(k*k) * C^(k*D)) := by
  refine (mass k hk hd).trans (Nat.mul_le_mul_left _ ?_)
  have hp := prod_pos (s := grid k) fun z hz ↦ (hu z hz).1
  apply (Nat.le_of_dvd hp (region (grid k) r a h)).trans
  refine (prod_le_prod (fun z hz ↦ (hu z hz).2)).trans ?_
  rw [prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum]
  simp only [grid,card_product,Nat.card_Ioc, tsub_zero]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc hr)

end Erdos677.Jets
