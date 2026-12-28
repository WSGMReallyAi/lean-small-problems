module

public import LeanSmallProblems.Erdos677.PeakSlope

/-!
# 幂次方向的约分与分离

取 t / k 的既约分数 s / e。若 ξ 是周期方向，则 (ξ ^ t) ^ e = (b / a) ^ s。
精确重合时，e 整除数域次数与每一处净赋值的乘积。
-/

@[expose] public section
namespace Erdos677.PeakPower
open Module PeakSlope
variable {a b k t s e p : ℕ} {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]

theorem orders {x : E} (ha : 0 < a) (hb : 0 < b) (hc : e.Coprime s)
    (hp : p.Prime) (hv : a.factorization p ≤ b.factorization p)
    (he : (a : E) ^ s * x ^ e = (b : E) ^ s) :
    e ∣ finrank ℚ E * (b.factorization p - a.factorization p) := by
  have he' : ((a ^ s : ℕ) : E) * x ^ e = ((b ^ s : ℕ) : E) := by simpa using he
  have hn := norm_order (pow_pos ha s) (pow_pos hb s) hp he'
  rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul] at hn
  apply hc.dvd_of_dvd_mul_left
  apply Int.natCast_dvd_natCast.mp
  refine ⟨padicValRat p (Algebra.norm ℚ x), ?_⟩
  rw [hn, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hv, Nat.cast_mul, Nat.cast_mul]
  ring

theorem obstruction {x : E} (ha : 0 < a) (hb : a < b) (hd : b ∣ Nat.lcmUpto k)
    (hc : e.Coprime s) (he : (a : E) ^ s * x ^ e = (b : E) ^ s) :
    e ≤ finrank ℚ E * Nat.log 2 k := by
  obtain ⟨p,hp,hv,hb'⟩ := witness ha hb hd
  exact (Nat.le_of_dvd (Nat.mul_pos finrank_pos (Nat.sub_pos_of_lt hv))
    (orders ha (ha.trans hb) hc hp hv.le he)).trans
    (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hb'))

theorem reduce (hk : 0 < k) (t : ℕ) :
    (k / k.gcd t).Coprime (t / k.gcd t) ∧ t * (k / k.gcd t) = k * (t / k.gcd t) := by
  have hg := Nat.gcd_pos_of_pos_left t hk
  refine ⟨Nat.coprime_div_gcd_div_gcd hg, Nat.eq_of_mul_eq_mul_left hg ?_⟩
  rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    mul_left_comm (k.gcd t), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), mul_comm]

theorem translate {y : ℂ} (hy : (a : ℂ) * y ^ k = b) (ht : t * e = k * s) :
    (a : ℂ) ^ s * (y ^ t) ^ e = (b : ℂ) ^ s := by
  rw [← pow_mul, ht, pow_mul, ← mul_pow, hy]

theorem relative {x y : ℂ} (hy : 1 ≤ ‖y‖) (hh : ‖x - y‖ ≤ 1) (e : ℕ) :
    ‖(x / y) ^ e - 1‖ ≤ 10 ^ e * ‖x - y‖ := by
  have hn : y ≠ 0 := by intro h; norm_num [h] at hy
  have ha : ‖x / y - 1‖ ≤ ‖x - y‖ := by
    rw [div_sub_one hn, norm_div]
    exact div_le_self (norm_nonneg _) hy
  have hx : ‖x / y‖ ≤ 5 := by
    have h := norm_add_le (x / y - 1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith
  simpa using (amplify hx (show ‖(1 : ℂ)‖ ≤ 5 by norm_num) e).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))

/-- 把任意幂次的近似送到一次幂商。放大倍数取决于约分后的分母。 -/
theorem transfer {x y : ℂ} (ha : 0 < a) (hy : (a : ℂ) * y ^ k = b) (hu : 1 ≤ ‖y‖)
    (ht : t * e = k * s) (hh : ‖x - y ^ t‖ ≤ 1) :
    ‖(a : ℂ) ^ s * x ^ e / (b : ℂ) ^ s - 1‖ ≤ 10 ^ e * ‖x - y ^ t‖ := by
  have hs : (a : ℂ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
  rw [← translate hy ht, mul_div_mul_left _ _ hs, ← div_pow]
  exact relative (by rw [norm_pow]; exact one_le_pow₀ hu) hh e

end Erdos677.PeakPower
