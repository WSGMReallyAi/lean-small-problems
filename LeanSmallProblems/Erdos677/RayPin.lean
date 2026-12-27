module

public import LeanSmallProblems.Erdos677.RayResidue

/-!
# 短区间内从一次逼近恢复互补平方

S ∣ x(x−R)，0 < x ≤ U，|d x−c| ≤ V。
以小乘数 a 将 d R−c 约为很小的有符号剩余 b，
则 S ∣ x(a(d x−c)−b)。当上界足够小时得到精确的一次等式。
-/

@[expose] public section
namespace Erdos677.Ray

variable {S U V x L : ℕ} {a b R d c : ℤ}

theorem small_multiple (z : ℤ) (hS : 0 < S) (hU : 0 < U) :
    ∃ a b : ℤ, 0 < a ∧ a ≤ (U : ℤ) ∧ a * z ≡ b [ZMOD (S : ℤ)] ∧
      |b| * (↑U + 1) ≤ (S : ℤ) := by
  obtain ⟨j,a,ha,hA,h⟩ := Real.exists_int_int_abs_mul_sub_le ((z : ℝ) / S) hU
  refine ⟨a, a * z - j * S, ha, hA, ?_, ?_⟩
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-j, by ring⟩
  · have hs : (0 : ℝ) < S := by positivity
    rw [← mul_div_assoc, div_sub' hs.ne', mul_comm (S : ℝ) (j : ℝ), abs_div, abs_of_pos hs,
      div_le_div_iff₀ hs (by positivity), one_mul] at h
    exact_mod_cast h

theorem pin_dvd (hx : residueHit S R x) (ha : a * (d * R - c) ≡ b [ZMOD (S : ℤ)]) :
    (S : ℤ) ∣ x * (a * (d * (x : ℤ) - c) - b) := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp ha
  refine ⟨a*d*j - x*i, ?_⟩
  linear_combination a*d*hj - (x : ℤ)*hi

theorem pin_exact (hx : residueHit S R x) (hx₀ : 0 < x) (hx₁ : x ≤ U)
    (hx₂ : |d * (x : ℤ) - c| ≤ V) (ha : a * (d * R - c) ≡ b [ZMOD (S : ℤ)])
    (hs : (U : ℤ) * (|a| * V + |b|) < S) :
    a * d * x = a * c + b := by
  have ht : |a * (d * (x : ℤ) - c) - b| ≤ |a| * V + |b| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hx₂ (abs_nonneg a)) _
  have hl : |(x : ℤ) * (a * (d * (x : ℤ) - c) - b)| < S := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg x)]
    exact lt_of_le_of_lt (mul_le_mul (by exact_mod_cast hx₁) ht (abs_nonneg _)
      (Int.natCast_nonneg U)) hs
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (pin_dvd hx ha) (by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg (Int.natCast_nonneg S)]
    exact hl)
  have hz := (mul_eq_zero.mp he).resolve_left (by positivity)
  linarith only [hz]

/-- 给定任意中心和斜率，总能在此范围内找到一张一次等式证书。 -/
theorem pin_exists (R d c : ℤ) (hS : 0 < S) (hU : 0 < U) (ht : 4 * U ^ 2 * V ≤ S) :
    ∃ a b : ℤ, 0 < a ∧ a ≤ 2 * (U : ℤ) ∧ a * (d * R - c) ≡ b [ZMOD (S : ℤ)] ∧
      (U : ℤ) * (|a| * V + |b|) < S := by
  obtain ⟨a,b,ha,hA,hmod,hb⟩ := small_multiple (d * R - c) hS (by positivity : 0 < 2 * U)
  push_cast at hA hb
  refine ⟨a,b,ha,hA,hmod,?_⟩
  rw [abs_of_pos ha]
  have hx : 4 * (U : ℤ)^2 * V ≤ S := by exact_mod_cast ht
  have h₁ : 2 * (U : ℤ) * |b| < S := by
    rcases (abs_nonneg b).eq_or_lt with he|he
    · rw [← he, mul_zero]
      positivity
    · linarith only [hb,he]
  nlinarith only [h₁, hx, mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (U : ℤ) * V)]

end Erdos677.Ray
