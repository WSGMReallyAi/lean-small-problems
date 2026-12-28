module

public import LeanSmallProblems.Erdos677.SpectrumGrowth

/-!
# 所有冲突距离均可刻画

固定 q 时，两个相邻倍数产生冲突恰当且仅当两个相邻系数都整除 L_q / q。
存在冲突的距离恰为奇素数幂。
-/

@[expose] public section
namespace Erdos677.SpectrumLabels
open SpectrumBlock SpectrumCorner SpectrumGrowth
variable {g a b c q : ℕ}

theorem pair (hc : 0 < c) (hq : IsPrimePow q) :
    Corner (mass (c * q) ((c + 1) * q)) (c * q) ((c + 1) * q) ↔
      c ∣ Nat.lcmUpto q / q ∧ c + 1 ∣ Nat.lcmUpto q / q := by
  have h₁ : c * q < (c + 1) * q := Nat.mul_lt_mul_of_pos_right (by omega) hq.pos
  have h₂ : (c + 1) * q - c * q = q := by rw [add_mul,one_mul]; omega
  have he (t : ℕ) : t * q ∣ Nat.lcmUpto q ↔ t ∣ Nat.lcmUpto q / q := by
    rw [← Nat.mul_dvd_mul_iff_left (b := t) hq.pos,
      Nat.mul_div_cancel' (Cross.upto hq.pos le_rfl),Nat.mul_comm q t]
  rw [arithmetic (Nat.mul_pos hc hq.pos) h₁,h₂,he c,he (c + 1)]
  exact ⟨fun h => h.2.2.2,fun h => ⟨rfl,hq,dvd_mul_left _ _,h⟩⟩

theorem odd (h : Corner g a b) : Odd (b - a) := by
  obtain ⟨hq,hd⟩ := label h
  obtain ⟨p,e,hp,he,heq⟩ := (isPrimePow_nat_iff _).mp hq
  have hpos := h.pos
  have hlt := h.lt
  have hneq : p ≠ 2 := by
    intro hh
    subst p
    obtain ⟨_,_,_,hl,hr⟩ := (arithmetic h.pos h.lt).mp h
    obtain ⟨u,hu⟩ := hd
    have hv : b = (b - a) * (u + 1) := by rw [mul_add,mul_one,← hu]; omega
    have hdiv : 2 ^ (e + 1) ∣ Nat.lcmUpto (b - a) := by
      rw [pow_succ,heq]
      by_cases hu' : 2 ∣ u
      · exact ((Nat.mul_dvd_mul_left _ hu').trans hu.symm.dvd).trans hl
      · exact ((Nat.mul_dvd_mul_left _ (show 2 ∣ u + 1 by omega)).trans hv.symm.dvd).trans hr
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne',
      Nat.factorization_lcmUpto _ Nat.prime_two] at hdiv
    have hi := (Nat.le_log_iff_pow_le Nat.prime_two.one_lt (show b - a ≠ 0 by omega)).mp hdiv
    rw [pow_succ,heq] at hi
    omega
  rw [← heq]
  exact (hp.odd_of_ne_two hneq).pow

theorem possible : (∃ g a b, Corner g a b ∧ b - a = q) ↔ IsPrimePow q ∧ Odd q := by
  constructor
  · rintro ⟨g,a,b,h,rfl⟩
    exact ⟨(label h).1,odd h⟩
  · rintro ⟨hp,ho⟩
    have hq := hp.one_lt
    have ht : 2 * q ∣ Nat.lcmUpto q :=
      (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd
        (Cross.upto (by omega) (by omega)) (Cross.upto hp.pos le_rfl)
    have ha : q < 2 * q := by omega
    refine ⟨mass q (2 * q),q,2 * q,(arithmetic hp.pos ha).mpr ?_,by omega⟩
    rw [show 2 * q - q = q by omega]
    exact ⟨rfl,hp,dvd_rfl,Cross.upto hp.pos le_rfl,ht⟩

end Erdos677.SpectrumLabels
