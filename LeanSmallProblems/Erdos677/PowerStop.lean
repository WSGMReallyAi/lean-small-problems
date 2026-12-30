module

public import Mathlib

/-!
# 精度递增时的整除上限和停止阈值

c 是任一格的固定整数读数之绝对值。全表各格不要求互素。
-/

@[expose] public section
namespace Erdos677.PowerStop

variable {q c m : ℕ}

theorem limit_dvd (hq : q ≠ 0) (m c : ℕ) :
    Nat.gcd (q^m) c ∣ (Nat.gcd q c)^m := by
  by_cases hc : c = 0
  · simp [hc]
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left (pow_ne_zero _ hq))
    (pow_ne_zero _ (Nat.gcd_ne_zero_left hq)), Nat.factorization_gcd (pow_ne_zero _ hq) hc,
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_gcd hq hc]
  intro p
  simp only [Finsupp.inf_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : m = 0
  · simp [h]
  rcases le_total (q.factorization p) (c.factorization p) with hl | hl
  · rw [min_eq_left hl]
    exact min_le_left _ _
  rw [min_eq_right hl]
  exact (min_le_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem stop (hq : q ≠ 0) (hc : c ≠ 0) (hm : Nat.log 2 c ≤ m) :
    Nat.gcd (q^(m+1)) c = Nat.gcd (q^m) c := by
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left (pow_ne_zero _ hq))
    (Nat.gcd_ne_zero_left (pow_ne_zero _ hq))
  intro p
  rw [Nat.factorization_gcd (pow_ne_zero _ hq) hc, Nat.factorization_gcd (pow_ne_zero _ hq) hc,
    Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.inf_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · have h : c.factorization p ≤ m := by
      have hb := Nat.factorization_choose_le_log (n := c) (k := 1) (p := p)
      rw [Nat.choose_one_right] at hb
      exact hb.trans ((Nat.log_anti_left (by decide) hp.two_le).trans hm)
    by_cases hq' : q.factorization p = 0
    · simp [hq']
    have h₁ : c.factorization p ≤ m * q.factorization p :=
      h.trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [min_eq_right h₁, min_eq_right (h₁.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)))]
  · simp [Nat.factorization_eq_zero_of_not_prime c hp]

theorem step (hq : q ≠ 0) (hm : Nat.log 2 c ≤ m) :
    Nat.gcd (q^(m+1)) c = Nat.gcd (q^m) c * (if c = 0 then q else 1) := by
  split
  · subst c
    simp [pow_succ]
  · rw [stop hq ‹_› hm, mul_one]

/-- 达到公共精度以后，下一层恰由固定读数为零的格贡献。 -/
theorem prod_step {ι : Type*} (s : Finset ι) (q c : ι → ℕ)
    (hq : ∀ i ∈ s, q i ≠ 0) (hm : ∀ i ∈ s, Nat.log 2 (c i) ≤ m) :
    ∏ i ∈ s, Nat.gcd (q i ^ (m+1)) (c i) =
    (∏ i ∈ s, Nat.gcd (q i ^ m) (c i)) * ∏ i ∈ s, if c i = 0 then q i else 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => step (hq i hi) (hm i hi)

end Erdos677.PowerStop
