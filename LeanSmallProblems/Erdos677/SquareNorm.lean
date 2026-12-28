module

public import LeanSmallProblems.Erdos677.SquareFour

/-!
# 两个平方减一之比为有理平方时的整数间隔

c 由范数为一的两项之商得到。用正整数恒等式，避免实数开方误差。
-/

@[expose] public section
namespace Erdos677.SquareNorm
open SquareKernel
variable {s z n m c t x y : ℕ}

theorem trace (hs : 0 < s) (hz : s < z) (hn : n ^ 2 = s + 1)
    (hm : m ^ 2 = z + 1) (he : IsSquare (s * z)) :
    ∃ c t : ℕ, 1 < c ∧ s < t ∧ t ^ 2 = s * z ∧
      c ^ 2 + 2 * c * t = s + z + 1 ∧ IsSquare ((c ^ 2 - 1) * z) := by
  obtain ⟨t,ht⟩ := he
  have ht' : t ^ 2 = s * z := by rw [sq,← ht]
  have ht₁ : s < t := Nat.mul_self_lt_mul_self_iff.mp
    (by rw [← ht]; exact Nat.mul_lt_mul_of_pos_left hz hs)
  have hnm : (n * m) ^ 2 = t ^ 2 + (s + z + 1) := by
    rw [mul_pow,hn,hm,ht']
    ring
  have ht₂ : t + 1 < n * m := by
    apply (Nat.pow_lt_pow_iff_left (by omega : 2 ≠ 0)).mp
    rw [hnm]
    have h₂ : 2 * t < s + z := by
      apply Nat.lt_of_mul_lt_mul_left (a := s)
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht₁.le
      rw [hj] at ht' ht₁ ⊢
      nlinarith
    nlinarith
  let c := n * m - t
  have hc : 1 < c := by unfold c; omega
  have hct : c + t = n * m := Nat.sub_add_cancel (by omega)
  have h₁ : c ^ 2 + 2 * c * t = s + z + 1 := by
    rw [← hct] at hnm
    nlinarith
  have hl : n < m := (Nat.pow_lt_pow_iff_left (by omega : 2 ≠ 0)).mp (by omega)
  have hn' : n ≤ c * m := hl.le.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨c,t,hc,ht₁,ht',h₁,c * m - n,?_⟩
  have h₂ : (c * m - n + n) ^ 2 = c ^ 2 * m ^ 2 := by
    rw [Nat.sub_add_cancel hn',mul_pow]
  have h₃ : (c * m - n + n) * n = c * (c + t) := by
    rw [Nat.sub_add_cancel hn',hct]
    ring
  rw [Nat.sub_mul,one_mul,← sq]
  apply Nat.sub_eq_of_eq_add
  rw [hm] at h₂
  nlinarith only [h₁,h₂,h₃,hn]

theorem strict_gap (hs : 0 < s) (hc : 1 < c) (ht : s < t) (he : t ^ 2 = s * z)
    (hb : c ^ 2 + 2 * c * t = s + z + 1) : (2 * c - 1) * s < t := by
  have h₁ : 2 * c * t < s + z := by nlinarith
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ hs
  by_contra! h
  rw [Nat.sub_mul,one_mul] at h
  have h₃ : t + s ≤ 2 * c * s := by omega
  have h₄ := Nat.mul_le_mul_left t h₃
  nlinarith only [h₂,h₄,he,Nat.mul_lt_mul_of_pos_left ht hs]

theorem modulus {d : ℕ} (hs : d ∣ s) (hz : d ∣ z) (he : t ^ 2 = s * z)
    (hb : c ^ 2 + 2 * c * t = s + z + 1) : c ^ 2 ≡ 1 [MOD d] := by
  have hd : d ∣ t := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
    (by rw [sq d,he]; exact Nat.mul_dvd_mul hs hz)
  have h₁ := (dvd_mul_of_dvd_right hd (2 * c)).zero_modEq_nat.add_left (c ^ 2)
  have h₂ := (dvd_add hs hz).modEq_zero_nat.add_right 1
  rw [add_zero,hb] at h₁
  exact h₁.trans (by simpa using h₂)

theorem odd_trace (h : c ^ 2 ≡ 1 [MOD 2]) : c % 2 = 1 := by
  by_contra hh
  have h₀ := dvd_pow (show 2 ∣ c by omega) (by omega : 2 ≠ 0)
  have := Nat.modEq_zero_iff_dvd.mp (h.symm.trans h₀.modEq_zero_nat)
  omega

theorem pair (hx : 0 < x) (hy : x < y)
    (he : IsSquare (x * (x + 1) * (y * (y + 1)))) :
    29 * (x * (x + 1)) < y * (y + 1) := by
  let s := 4 * (x * (x + 1))
  let z := 4 * (y * (y + 1))
  have hs : 0 < s := by unfold s; positivity
  have hz : s < z := by unfold s z; nlinarith
  have hh : IsSquare (s * z) := by
    unfold s z
    rw [show 4 * (x * (x + 1)) * (4 * (y * (y + 1))) =
      4 ^ 2 * (x * (x + 1) * (y * (y + 1))) by ring]
    exact (cancel (by omega : 0 < 4)).mpr he
  obtain ⟨c,t,hc,ht,h₁,h₂,_⟩ := trace hs hz
    (show (2 * x + 1) ^ 2 = s + 1 by unfold s; ring)
    (show (2 * y + 1) ^ 2 = z + 1 by unfold z; ring) hh
  have ho := odd_trace (modulus (by unfold s; omega) (by unfold z; omega) h₁ h₂)
  have hl := (Nat.mul_le_mul_right s (by omega : 5 ≤ 2 * c - 1)).trans_lt
    (strict_gap hs hc ht h₁ h₂)
  have h₃ : 29 * s < z := by nlinarith [show 3 ≤ c by omega]
  unfold s z at h₃
  omega

def four (x : ℕ) := x * (x + 1) * (x + 2) * (x + 3)

theorem four_eq (x : ℕ) : four (x + 1) = prodI x 4 := by
  simp only [four,prodI]
  ring

theorem small (hx : 0 < x) : 24 ∣ four x := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [four_eq,prodI_eq_factorial_mul_choose]
  exact dvd_mul_right (Nat.factorial 4) _

theorem large (hx : 0 < x) (hy : x < y)
    (he : IsSquare (four x * four y)) : 289 * four x < four y := by
  have hx' : 0 < four x := by unfold four; positivity
  have hy' : four x < four y := by
    unfold four
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le hy (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega)
  obtain ⟨c,t,hc,ht,h₁,h₂,h₃⟩ := trace hx' hy'
    (show (x * (x + 3) + 1) ^ 2 = four x + 1 by unfold four; ring)
    (show (y * (y + 3) + 1) ^ 2 = four y + 1 by unfold four; ring) he
  have hm := modulus (small hx) (small (hx.trans hy)) h₁ h₂
  have ho := odd_trace (hm.of_dvd (by norm_num))
  have hn₃ : c ≠ 3 := by intro h; rw [h] at hm; norm_num [Nat.ModEq] at hm
  have hn₅ : c ≠ 5 := by
    intro h
    rw [h,show 5 ^ 2 - 1 = 2 ^ 2 * 6 by rfl,mul_assoc,cancel (by omega)] at h₃
    have := SquareFour.only_one (hx.trans hy) (.inr rfl) h₃
    omega
  have hn₇ : c ≠ 7 := by
    intro h
    rw [h,show 7 ^ 2 - 1 = 4 ^ 2 * 3 by rfl,mul_assoc,cancel (by omega)] at h₃
    have := SquareFour.only_one (hx.trans hy) (.inl rfl) h₃
    omega
  have hl := (Nat.mul_le_mul_right (four x) (by omega : 17 ≤ 2 * c - 1)).trans_lt
    (strict_gap hx' hc ht h₁ h₂)
  apply Nat.lt_of_mul_lt_mul_left (a := four x)
  rw [← h₁]
  nlinarith only [Nat.mul_self_lt_mul_self_iff.mpr hl]

end Erdos677.SquareNorm
