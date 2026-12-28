module

public import LeanSmallProblems.Erdos677.CutSeries

/-!
# 从幂和到剩余类上的整数等式

用次数 h(p−1) 的多项式同时读取模 p 的每一类，工作精度为 p ^ h。
-/

@[expose] public section
namespace Erdos677.CutResidue
open Finset Polynomial CutSeries
variable {k N p h j : ℕ} {u : ℕ → ℤ}

theorem vanish (hz : ∀ r ≤ N, moment k u r = 0) {P : Polynomial ℤ}
    (hd : P.natDegree ≤ N) :
    ∑ i ∈ Ioc 0 k, u i * P.eval (-(i : ℤ)) = 0 := by
  simp_rw [eval_eq_sum, Polynomial.sum, Finset.mul_sum]
  rw [sum_comm]
  apply Finset.sum_eq_zero
  intro d hd'
  simp_rw [mul_left_comm (u _) (P.coeff d)]
  rw [← Finset.mul_sum, ← moment, hz _ ((le_natDegree_of_mem_supp d hd').trans hd), mul_zero]

theorem indicator (hp : p.Prime) (hh : h ≤ p - 1) (hj : j < p) (i : ℕ) :
    (1 - (-(i : ℤ) + j) ^ (p - 1)) ^ h ≡
      (if i % p = j then 1 else 0) [ZMOD (p : ℤ) ^ h] := by
  have : Fact p.Prime := ⟨hp⟩
  let z : ℤ := -(i : ℤ) + j
  have hz : (z : ZMod p) = 0 ↔ i % p = j := by
    simp only [z, Int.cast_add, Int.cast_neg, Int.cast_natCast, neg_add_eq_zero,
      ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hj]
  split
  next he =>
    have hd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz.mpr he)
    have hw : z ^ (p - 1) ≡ 0 [ZMOD (p : ℤ) ^ h] :=
      Int.modEq_zero_iff_dvd.mpr
        ((pow_dvd_pow (p : ℤ) hh).trans (pow_dvd_pow_of_dvd hd _))
    simpa [z] using (hw.sub_left 1).pow h
  next he =>
    have hd : (p : ℤ) ∣ 1 - z ^ (p - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, Int.cast_pow,
        ZMod.pow_card_sub_one_eq_one (mt hz.mp he), sub_self]
    exact Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd hd h)

/-- 所有低阶幂和消失时，每一剩余类的权重和可被同一素数幂整除。 -/
theorem divisible (hz : ∀ r ≤ N, moment k u r = 0)
    (hp : p.Prime) (hh : h ≤ p - 1) (hn : h * (p - 1) ≤ N) (hj : j < p) :
    (p : ℤ) ^ h ∣ ∑ i ∈ Ioc 0 k with i % p = j, u i := by
  let P : Polynomial ℤ := (1 - (X + C (j : ℤ)) ^ (p - 1)) ^ h
  have hd : P.natDegree ≤ N := by
    unfold P
    rw [natDegree_pow]
    refine (Nat.mul_le_mul_left h ((natDegree_sub_le _ _).trans ?_)).trans hn
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have hw := vanish hz hd
  rw [sum_filter]
  rw [← sub_zero (∑ i ∈ Ioc 0 k, if i % p = j then u i else 0)]
  conv_rhs => rhs; rw [← hw]
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  simpa [P, mul_ite] using Int.modEq_iff_dvd.mp ((indicator hp hh hj i).mul_left (u i))

/-- 超过总权重后整除升级为整数等式。 -/
theorem fiber (hz : ∀ r ≤ N, moment k u r = 0)
    (hp : p.Prime) (hh : h ≤ p - 1) (hn : h * (p - 1) ≤ N)
    (hw : ∑ i ∈ Ioc 0 k, (u i).natAbs < p ^ h) (hj : j < p) :
    ∑ i ∈ Ioc 0 k with i % p = j, u i = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (divisible hz hp hh hn hj)
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact (Int.natAbs_sum_le _ _).trans_lt
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)).trans_lt hw)

end Erdos677.CutResidue
