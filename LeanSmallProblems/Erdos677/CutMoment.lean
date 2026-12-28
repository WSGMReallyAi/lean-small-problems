module

public import LeanSmallProblems.Erdos677.PeakPower

/-!
# 行列幂和给出的整数障碍

令 r 为两侧至少一个幂和第一次不消失的阶数。将 t/k 约分的方法用于 r/k，
从有理数域上的精确次数障碍得到实数读数的下界。不需要估计代数数的全部共轭。
-/

@[expose] public section
namespace Erdos677.CutMoment
variable {k a b e s r : ℕ} {C D : ℤ} {ξ M : ℝ}

theorem nonzero (ha : 0 < a) (hb : a < b) (hd : b ∣ Nat.lcmUpto k)
    (hc : e.Coprime s) (he : Nat.log 2 k < e) (h : C ≠ 0 ∨ D ≠ 0) :
    (a : ℤ) ^ s * C ^ e - (b : ℤ) ^ s * D ^ e ≠ 0 := by
  have he' : 0 < e := by omega
  by_cases hz : D = 0
  · have hx := h.resolve_right (not_not.mpr hz)
    rw [hz, zero_pow he'.ne', mul_zero, sub_zero]
    exact mul_ne_zero (by positivity) (pow_ne_zero _ hx)
  intro h₀
  have h₁ : (a : ℚ) ^ s * ((C : ℚ) / D) ^ e = (b : ℚ) ^ s := by
    rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero e (by exact_mod_cast hz : (D : ℚ) ≠ 0))]
    exact_mod_cast sub_eq_zero.mp h₀
  exact he.not_ge (by simpa using PeakPower.obstruction ha hb hd hc h₁)

theorem lipschitz {x y : ℝ} (hM : 1 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) (l : ℕ) :
    |x ^ l - y ^ l| ≤ (2 * M) ^ l * |x - y| := by
  have hp : 0 < M := by linarith
  induction l with
  | zero => simp
  | succ l ih =>
    have hy' : |y ^ l| ≤ (2 * M) ^ l := by
      rw [abs_pow]
      gcongr
      linarith
    calc
      _ = |x * (x ^ l - y ^ l) + (x - y) * y ^ l| := by congr 1; ring
      _ ≤ |x| * |x ^ l - y ^ l| + |x - y| * |y ^ l| := by
        simpa only [abs_mul] using abs_add_le (x * (x ^ l - y ^ l)) ((x - y) * y ^ l)
      _ ≤ M * ((2 * M) ^ l * |x - y|) + |x - y| * (2 * M) ^ l := by gcongr
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr hM)
          (show 0 ≤ (2 * M) ^ l * |x - y| by positivity)]

theorem gap (ha : 0 < a) (hb : a < b) (hd : b ∣ Nat.lcmUpto k)
    (hc : e.Coprime s) (he : Nat.log 2 k < e) (h : C ≠ 0 ∨ D ≠ 0)
    (hy : (a : ℝ) * ξ ^ k = b) (ht : r * e = k * s)
    (hM : 1 ≤ M) (hx : |(C : ℝ)| ≤ M) (hz : |ξ ^ r * D| ≤ M) :
    1 ≤ (a : ℝ) ^ s * (2 * M) ^ e * |(C : ℝ) - ξ ^ r * D| := by
  have hw : (a : ℝ) ^ s * (ξ ^ r) ^ e = (b : ℝ) ^ s := by
    rw [← pow_mul, ht, pow_mul, ← mul_pow, hy]
  have hu := Int.one_le_abs (nonzero ha hb hd hc he h)
  calc
    (1 : ℝ) ≤ |(a : ℝ) ^ s * (C : ℝ) ^ e - (b : ℝ) ^ s * (D : ℝ) ^ e| := by exact_mod_cast hu
    _ = (a : ℝ) ^ s * |(C : ℝ) ^ e - (ξ ^ r * D) ^ e| := by
      rw [← hw, mul_assoc, ← mul_pow, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (a : ℝ) ^ s)]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (lipschitz hM hx hz e) (by positivity)

end Erdos677.CutMoment
