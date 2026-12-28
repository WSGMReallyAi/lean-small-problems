module

public import LeanSmallProblems.Erdos677.JointBox
public import LeanSmallProblems.Erdos677.JointInitial

/-!
# 整数标号的素数赋值及实对数

所有素数同时使用。非素数对应零行，故允许以自然数作行指标。
-/

@[expose] public section
namespace Erdos677.JointPrime
open Finset Real CutSeries JointInitial
variable {m n k D a p : ℕ} {u v : ℕ → ℤ}

def side (m k : ℕ) (u : ℕ → ℤ) (p : ℕ) : ℤ :=
  ∑ i ∈ Ioc 0 k, u i * ((m + i).factorization p : ℤ)

def valuation (m n k : ℕ) (u v : ℕ → ℤ) (p : ℕ) := side m k u p - side n k v p

theorem fact_log (ha : 0 < a) (hd : a ≤ D) :
    log (a : ℝ) = ∑ p ∈ range (D + 1), (a.factorization p : ℝ) * log (p : ℝ) := by
  have hs : a.primeFactors ⊆ range (D + 1) := by
    intro p hp
    exact mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd ha (Nat.mem_primeFactors.mp hp).2.1).trans hd))
  rw [← sum_subset hs (by
    intro p _ hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    simp [hp])]
  have he := congrArg (fun b : ℕ ↦ log (b : ℝ)) (Nat.prod_primeFactors_pow_factorization ha.ne')
  simp only [Nat.cast_prod, Nat.cast_pow] at he
  rw [log_prod (by
    intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.pos
    positivity)] at he
  simpa only [log_pow] using he

theorem side_log (hd : m + k ≤ D) (u : ℕ → ℤ) :
    value k u m = ∑ p ∈ range (D + 1), (side m k u p : ℝ) * log (p : ℝ) := by
  rw [value]
  simp only [side, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
  rw [sum_comm (s := range (D + 1))]
  apply sum_congr rfl
  intro i hi
  obtain ⟨_,_⟩ := mem_Ioc.mp hi
  rw [← Nat.cast_add, fact_log (by omega) (show m + i ≤ D by omega), Finset.mul_sum]
  simp only [mul_assoc]

theorem recover (hm : n ≤ m) (he : ∀ p, valuation m n k u v p = 0) :
    value k u m = value k v n := by
  rw [side_log (le_refl (m + k)), side_log (show n + k ≤ m + k by omega)]
  exact sum_congr rfl fun p _ ↦ by rw [sub_eq_zero.mp (he p : side m k u p - side n k v p = 0)]

theorem fact_bound (ha : 0 < a) (hd : a ≤ D) (p : ℕ) : a.factorization p ≤ Nat.log 2 D := by
  by_cases hp : p.Prime
  · have hl := (hp.pow_dvd_iff_le_factorization ha.ne').mpr (le_refl (a.factorization p))
    exact (Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd ha hl).trans hd)).trans
      (Nat.log_anti_left (by decide) hp.two_le)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem side_bound (hd : m + k ≤ D) (u : ℕ → ℤ) (p : ℕ) :
    (side m k u p).natAbs ≤ mass k u * Nat.log 2 D := by
  rw [side, JointInitial.mass, Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  obtain ⟨_,_⟩ := mem_Ioc.mp hi
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (fact_bound (by omega) (by omega) p)

theorem bound (hm : n ≤ m) (k : ℕ) (u v : ℕ → ℤ) (p : ℕ) :
    (valuation m n k u v p).natAbs ≤ (mass k u + mass k v) * Nat.log 2 (m + k) := by
  rw [valuation, add_mul]
  exact (Int.natAbs_sub_le _ _).trans (add_le_add
    (side_bound le_rfl u p) (side_bound (by omega) v p))

end Erdos677.JointPrime
