module

public import LeanSmallProblems.Erdos677.PellJoint

/-!
# 两个平方覆盖三个因子的素数支撑

若一个整数的每个素因子都出现至少两次，则各素数的平方两两互素，
它们的乘积整除原数。对三个因子 x、y、z，只要 xy 和 xz 都是平方，
任一素因子就已在某个平方中出现。无需三个因子互素，也无需固定共同平方类。
-/

@[expose] public section
namespace Erdos677.MovingRadical

/-- 取不同素因子的乘积，零的根基约定为零。 -/
def rad (n : ℕ) : ℕ := if n = 0 then 0 else ∏ p ∈ n.primeFactors, p

/-- 每个素因子至少出现两次时，根基的平方不超过原数。 -/
theorem rad_sq_of_cover {n : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) :
    rad n ^ 2 ≤ n := by
  by_cases hn : n = 0
  · simp [hn, rad]
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
  rw [rad, ite_eq_right hn, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · exact fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
      (Nat.coprime_pow_primes 2 2 (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq) hpq)
  · intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hp' hd

theorem rad_sq (n : ℕ) : rad (n ^ 2) ^ 2 ≤ n ^ 2 := by
  apply rad_sq_of_cover
  exact fun _ hp hd ↦ pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2

/-- 两个平方可以共享一个因子，且允许任意符号及零因子。 -/
theorem rad_triple {x y z u v : ℤ} (h : x * y = u ^ 2) (g : x * z = v ^ 2) :
    rad (x * y * z).natAbs ^ 2 ≤ (x * y * z).natAbs := by
  apply rad_sq_of_cover
  intro p hp hd
  rw [Int.natAbs_mul] at hd
  rcases hp.dvd_mul.mp hd with hxy | hz
  · rw [h, Int.natAbs_pow] at hxy
    rw [Int.natAbs_mul, h, Int.natAbs_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hxy) 2) _
  · have hxz : p ∣ (x * z).natAbs := by
      rw [Int.natAbs_mul]
      exact dvd_mul_of_dvd_right hz _
    rw [g, Int.natAbs_pow] at hxz
    rw [mul_right_comm x y z, Int.natAbs_mul, g, Int.natAbs_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hxz) 2) _

end Erdos677.MovingRadical
