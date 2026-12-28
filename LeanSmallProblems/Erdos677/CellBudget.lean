module

public import LeanSmallProblems.Erdos677.Packets
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# 局部重复量和重数平方和

有限乘积部分无须外部的雅可比估计。
重数部分把平面曲线的亏格不等式作为显式输入。
-/

@[expose] public section
namespace Erdos677.CellBudget
open Finset Packets UniqueFactorizationMonoid

/-- 只要两侧都有同一个因子 P，乘积扣去根基后至少包含 P²/rad(P)。 -/
theorem repeated {A B P : ℕ} (ha : P ∣ A) (hb : P ∣ B) :
    radical (A * B) * P ^ 2 ∣ A * B * radical P := by
  obtain ⟨t, ht⟩ : P ^ 2 ∣ A * B := by rw [sq]; exact mul_dvd_mul ha hb
  rw [ht, show P ^ 2 * t * radical P = radical P * t * P ^ 2 by ring]
  exact mul_dvd_mul (radical_mul_dvd.trans
    (mul_dvd_mul radical_pow_dvd radical_dvd_self)) dvd_rfl

/-- 所选格子的完整公因数用最小公倍数合并，不假定它们互素。 -/
theorem joint {m n : ℕ} {S : Finset (ℕ × ℕ)} {I J : Finset ℕ} (hs : S ⊆ I ×ˢ J) :
    let P := S.lcm (cell m n)
    let T := (∏ i ∈ I, (m + i)) * (∏ j ∈ J, (n + j))
    radical T * P ^ 2 ∣ T * radical P := by
  apply repeated
  · apply Finset.lcm_dvd
    intro z hz
    exact (Nat.gcd_dvd_left _ _).trans
      (dvd_prod_of_mem (fun i ↦ m + i) (mem_product.mp (hs hz)).1)
  · apply Finset.lcm_dvd
    intro z hz
    exact (Nat.gcd_dvd_right _ _).trans
      (dvd_prod_of_mem (fun j ↦ n + j) (mem_product.mp (hs hz)).2)

/-- 对约化后的互素因子可以直接相乘。 -/
theorem packets {m n k : ℕ} {S : Finset (ℕ × ℕ)} {I J : Finset ℕ}
    (hk : S ⊆ grid k) (hs : S ⊆ I ×ˢ J) :
    let P := ∏ z ∈ S, packet m n k z
    let T := (∏ i ∈ I, (m + i)) * (∏ j ∈ J, (n + j))
    radical T * P ^ 2 ∣ T * radical P := by
  apply repeated
  · apply product_dvd le_rfl hk
    intro z hz
    exact (packet_dvd m n k z).trans ((Nat.gcd_dvd_left _ _).trans
      (dvd_prod_of_mem (fun i ↦ m + i) (mem_product.mp (hs hz)).1))
  · apply product_dvd le_rfl hk
    intro z hz
    exact (packet_dvd m n k z).trans ((Nat.gcd_dvd_right _ _).trans
      (dvd_prod_of_mem (fun j ↦ n + j) (mem_product.mp (hs hz)).2))

/-- 用外部给定的总量上限同时约束跨度和重复素因子。 -/
theorem log_cost {T P : ℕ} (ht : 0 < T) (hp : 0 < P)
    (hd : radical T * P ^ 2 ∣ T * radical P) :
    2 * Real.log (P : ℝ) - Real.log (↑(radical P) : ℝ) ≤
      Real.log (T : ℝ) - Real.log (↑(radical T) : ℝ) := by
  have h₁ : 0 < radical T := Nat.radical_pos T
  have h₂ : 0 < radical P := Nat.radical_pos P
  have hh : (↑(radical T) : ℝ) * (P : ℝ) ^ 2 ≤ (T : ℝ) * (↑(radical P) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos ht h₂) hd
  have h := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Nat.cast_ofNat] at h
  linarith

/-- 任何次数至少三的不可约平面曲线，在重数严格大于次数三分之一的点上，
重数平方和至多为次数平方减一。亏格公式只通过 hg 使用。 -/
theorem genus_budget {ι : Type*} {s : Finset ι} {d : ℤ} {r : ι → ℤ}
    (hd : 3 ≤ d) (hr : ∀ i ∈ s, d < 3 * r i)
    (hg : ∑ i ∈ s, r i * (r i - 1) ≤ (d - 1) * (d - 2)) :
    ∑ i ∈ s, (r i) ^ 2 ≤ d ^ 2 - 1 := by
  have h₁ : (d - 2) * (∑ i ∈ s, r i) ≤ 3 * (∑ i ∈ s, r i * (r i - 1)) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    have hri := hr i hi
    have hm := mul_le_mul_of_nonneg_left (show d - 2 ≤ 3 * (r i - 1) by omega)
      (show 0 ≤ r i by omega)
    linarith
  have h₂ : ∑ i ∈ s, r i ≤ 3 * (d - 1) := by
    apply le_of_mul_le_mul_left _ (show 0 < d - 2 by omega)
    linarith
  calc
    _ = ∑ i ∈ s, (r i * (r i - 1) + r i) := by apply sum_congr rfl; intros; ring
    _ ≤ (d - 1) * (d - 2) + 3 * (d - 1) := by rw [sum_add_distrib]; exact add_le_add hg h₂
    _ = _ := by ring

/-- 只保留超过 k 且仅出现一次的素因子。 -/
def single (k T : ℕ) := ∏ p ∈ T.primeFactors with k < p ∧ ¬ p ^ 2 ∣ T, p

/-- 根基下界可直接传递到只出现一次的大素数。 -/
theorem single_dvd (k T : ℕ) :
    radical T ^ 2 ∣ T * (Nat.lcmUpto k * single k T) := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · exact fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
      (Nat.coprime_pow_primes 2 2 (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq) hpq)
  · intro p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    by_cases hh : p ^ 2 ∣ T
    · exact dvd_mul_of_dvd_left hh _
    rw [sq]
    apply mul_dvd_mul hd
    by_cases hk : p ≤ k
    · exact dvd_mul_of_dvd_left (Cross.upto hpr.pos hk) _
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i : ℕ ↦ i)
      (mem_filter.mpr ⟨hp, lt_of_not_ge hk, hh⟩)) _

end Erdos677.CellBudget
