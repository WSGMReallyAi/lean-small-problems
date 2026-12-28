module

public import LeanSmallProblems.Erdos677.PascalClose

/-!
# 正整数的平方类与短块中的奇数

用两整数的乘积是否为平方，表示它们的比是否为有理数平方。
-/

@[expose] public section
namespace Erdos677.SquareKernel

variable {a b c d u v p : ℕ}

theorem ratio (hb : 0 < b) : IsSquare ((a : ℚ) / b) ↔ IsSquare (a * b) := by
  rw [← Rat.isSquare_natCast_iff, Nat.cast_mul]
  have h : (b : ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x * b,?_⟩
    rw [(div_eq_iff h).mp hx]
    ring
  · rintro ⟨x,hx⟩
    refine ⟨x / b,?_⟩
    rw [div_mul_div_comm,← hx]
    field_simp

theorem cancel (ha : 0 < a) : IsSquare (a ^ 2 * b) ↔ IsSquare b := by
  constructor
  · rintro ⟨w,hw⟩
    have hd : a ∣ w := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
      (by rw [sq w,← hw]; exact dvd_mul_right _ _)
    obtain ⟨z,rfl⟩ := hd
    refine ⟨z,Nat.eq_of_mul_eq_mul_left (pow_pos ha 2) ?_⟩
    rw [hw]; ring
  · exact fun h => (show IsSquare (a ^ 2) from ⟨a,sq _⟩).mul h

theorem common (hb : 0 < b) (h₁ : IsSquare (a * b)) (h₂ : IsSquare (b * c)) :
    IsSquare (a * c) := by
  apply (cancel hb).mp
  rw [show b ^ 2 * (a * c) = a * b * (b * c) by ring]
  exact h₁.mul h₂

theorem kernel (ha : 0 < a) (h : IsSquare (a * b)) :
    ∃ d u, a = d * u ^ 2 ∧ d ∣ a ∧ d ∣ b ∧ Squarefree d := by
  obtain ⟨u,d,he,hf⟩ := exists_sq_mul_squarefree a
  have hu : 0 < u := Nat.pos_of_ne_zero fun e => by rw [e] at he; simp at he; omega
  have hd : IsSquare (d * b) := by
    rw [← he,mul_assoc] at h
    exact (cancel hu).mp h
  exact ⟨d,u,by rw [mul_comm]; exact he.symm,he ▸ dvd_mul_left d (u ^ 2),
    hf.dvd_of_isSquare_mul hd,hf⟩

theorem coprime_left (ha : 0 < a) (h : IsSquare (a * b)) (hc : a.Coprime b) :
    IsSquare a := by
  obtain ⟨d,u,he,hd,hd',_⟩ := kernel ha h
  have h₁ := Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd hd')
  exact ⟨u,by rw [he,h₁,one_mul,sq]⟩

theorem odd_kernel (ha : a % 2 = 1) (h : IsSquare (a * b))
    (hd : ∀ p : ℕ, p.Prime → 3 < p → p ∣ a → ¬p ∣ b) :
    ∃ u, a = u ^ 2 ∨ a = 3 * u ^ 2 := by
  obtain ⟨d,u,he,h₁,h₂,h₃⟩ := kernel (by omega : 0 < a) h
  have only (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) : p = 3 := by
    have hpa := hpd.trans h₁
    have hne : p ≠ 2 := by rintro rfl; omega
    have hle := le_of_not_gt fun hl => hd p hp hl hpa (hpd.trans h₂)
    have := hp.two_le
    omega
  refine ⟨u,?_⟩
  by_cases hone : d = 1
  · exact Or.inl (by rwa [hone,one_mul] at he)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hone
  have hp₃ := only p hp hpd
  subst p
  obtain ⟨v,hv⟩ := hpd
  have h₄ : v = 1 := by
    by_contra hn
    obtain ⟨q,hq,hqv⟩ := Nat.exists_prime_and_dvd hn
    have hq₃ := only q hq (hqv.trans (hv.symm ▸ dvd_mul_left v 3))
    subst q
    have hu : IsUnit (3 : ℕ) := h₃ 3 (hv.symm ▸ Nat.mul_dvd_mul_left 3 hqv)
    exact Nat.prime_three.ne_one (Nat.isUnit_iff.mp hu)
  right
  rw [h₄,mul_one] at hv
  rwa [hv] at he

theorem far (hp : 3 < p) (ha : p ∣ a) (hn : a ≠ b)
    (h₁ : a ≤ b + 3) (h₂ : b ≤ a + 3) : ¬p ∣ b := by
  intro hb
  rcases lt_or_gt_of_ne hn with h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub ha hb)
    omega

theorem odd_four (ha : a % 2 = 1) (he : d = 3 ∨ d = 6)
    (h : IsSquare (d * (a * b * u * v)))
    (hb : a ≠ b ∧ a ≤ b + 3 ∧ b ≤ a + 3)
    (hu : a ≠ u ∧ a ≤ u + 3 ∧ u ≤ a + 3)
    (hv : a ≠ v ∧ a ≤ v + 3 ∧ v ≤ a + 3) :
    ∃ x, a = x ^ 2 ∨ a = 3 * x ^ 2 := by
  rw [show d * (a * b * u * v) = a * (d * (b * (u * v))) by ring] at h
  refine odd_kernel ha h ?_
  intro p hp ht hd
  have hn : ¬p ∣ d := by
    rcases he with rfl | rfl
    · intro hd
      have := Nat.le_of_dvd (by norm_num : 0 < 3) hd
      omega
    · rw [show 6 = 2 * 3 by rfl,hp.dvd_mul]
      rintro (h₂|h₃)
      · have := Nat.le_of_dvd (by norm_num : 0 < 2) h₂
        omega
      · have := Nat.le_of_dvd (by norm_num : 0 < 3) h₃
        omega
  simp only [hp.dvd_mul]
  exact fun h' => h'.elim hn fun h'' => h''.elim (far ht hd hb.1 hb.2.1 hb.2.2)
    fun h''' => h'''.elim (far ht hd hu.1 hu.2.1 hu.2.2) (far ht hd hv.1 hv.2.1 hv.2.2)

end Erdos677.SquareKernel
