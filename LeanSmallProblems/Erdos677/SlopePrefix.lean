module

public import LeanSmallProblems.Erdos677.SlopeMeet

/-!
# 一个完整的整数方向初段可以同时误判

对相邻的前两段，当晚段的两个端点都不是素数幂，首次失败的倍数
正好等于严格大于 k 的最小素数幂。
-/

@[expose] public section
namespace Erdos677.SlopePrefix
open Finset SlopeCode SlopeMeet

variable {k p e q r : ℕ}

def inside (k : ℕ) : Prop :=
  ∀ p e : ℕ, p.Prime → k < p ^ e → p ^ e ≤ 2 * k → k + 1 < p ^ e ∧ p ^ e < 2 * k

lemma interior (t : ℕ) : inside (30 * t + 5) := by
  intro p e hp h₁ h₂
  have two : 2 ∣ p ^ e → 2 = p :=
    fun h => (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)
  constructor
  · by_contra! h
    have h₃ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p ^ e by omega))
    have h₄ := two (by omega)
    omega
  by_contra! h
  have h₃ := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp
    (Nat.prime_five.dvd_of_dvd_pow (show 5 ∣ p ^ e by omega))
  have h₄ := two (by omega)
  omega

lemma plusMinus (h₁ : k + 1 < q) (h₂ : q < 2 * k) (hr : ¬ q ∣ r) :
    hit 0 k k q r := by
  have hpos : 0 < r % q := Nat.pos_of_ne_zero (fun h => hr (Nat.dvd_of_mod_eq_zero h))
  have hu := Nat.mod_lt r (by omega : 0 < q)
  by_cases h : r % q ≤ k
  · refine ⟨r % q,mem_Ioc.mpr (by omega),q + 1,mem_Ioc.mpr (by omega),?_⟩
    exact (Nat.mod_modEq _ _).trans (by
      rw [mul_add,mul_one]
      simp)
  refine ⟨q - r % q,mem_Ioc.mpr (by omega),q - 1,mem_Ioc.mpr (by omega),?_⟩
  apply Nat.ModEq.add_right_cancel (Nat.mod_modEq r q)
  rw [Nat.sub_add_cancel hu.le,show r * (q - 1) + r = r * q by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]]
  exact (dvd_refl q).modEq_zero_nat.trans (dvd_mul_left q r).zero_modEq_nat

theorem exactPrefix (hk : 0 < k) (he : inside k) (r : ℕ) :
    lcmInterval k k ∣ line 0 k k r ↔
      ∀ p e : ℕ, p.Prime → k < p ^ e → p ^ e ≤ 2 * k → ¬ p ^ e ∣ r := by
  constructor
  · intro h p e hp h₁ h₂ hr
    have he' : 0 < e := Nat.pos_of_ne_zero (by intro hz; rw [hz,pow_zero] at h₁; omega)
    obtain ⟨i,hi,j,_,hc⟩ := (power hp he').mp
      ((dvd_lcmInterval h₁ (by omega : p ^ e ≤ k + k)).trans h)
    have hh := mem_Ioc.mp hi
    exact (Nat.not_dvd_of_pos_of_lt hh.1 (by omega : i < p ^ e))
      ((hc.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_left hr _))
  intro h
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he₀ : e = 0
  · simp [he₀]
  have he' := Nat.pos_of_ne_zero he₀
  obtain ⟨j,hj,hj'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he' hd
  have hj'' := mem_Ioc.mp hj
  apply (power hp he').mpr
  rcases le_or_gt (p ^ e) k with hs|hs
  · have h₀ := pow_pos hp.pos e
    exact ⟨p ^ e,mem_Ioc.mpr (by omega),j,hj,(dvd_refl _).modEq_zero_nat.trans
      (dvd_mul_of_dvd_right hj' _).zero_modEq_nat⟩
  have hu := (Nat.le_of_dvd (by omega : 0 < j) hj').trans (by omega : j ≤ 2 * k)
  obtain ⟨ha,hb⟩ := he p e hp hs hu
  exact plusMinus ha hb (h p e hp hs hu)

theorem simultaneous (hk : 0 < k) (he : inside k) :
    (∀ r, 0 < r → r ≤ k → lcmInterval k k ∣ line 0 k k r) ∧
    (∃ p, p.Prime ∧ k < p ∧ p ≤ 2 * k ∧ ¬ lcmInterval k k ∣ line 0 k k p) ∧
    ¬ lcmInterval k k ∣ lcmInterval 0 k := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul k hk.ne'
  have hf : ¬ lcmInterval k k ∣ line 0 k k p := by
    intro h
    exact (exactPrefix hk he p).mp h p 1 hp (by simpa) (by simpa) (by simp)
  refine ⟨?_,⟨p,hp,h₁,h₂,hf⟩,fun h => hf ((Nat.dvd_gcd h (dvd_refl _)).trans (lower _ _ _ _))⟩
  intro r h hr
  exact (exactPrefix hk he r).mpr fun _ _ _ h₁ _ =>
    Nat.not_dvd_of_pos_of_lt h (hr.trans_lt h₁)

end Erdos677.SlopePrefix
