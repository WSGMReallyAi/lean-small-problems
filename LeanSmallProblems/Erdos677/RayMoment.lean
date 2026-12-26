module

public import LeanSmallProblems.Erdos677.RayBudget

/-!
# 用约化首项与平方偏移矩读取中心尺度

从 G−F 和 F(p²−q²) 中提出同一公因数 r。对 J = (G−F)/r，N=w²，
有 gcd(J,N²) = N gcd(H,N)，其中 H 只依赖于 k。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {m n k p q g F G N J E H c r A B : ℕ}

def strippedDiff (k A B p q : ℕ) :=
  residual k A B p q / budgetContent k A B p q

def strippedSlope (k A B p q : ℕ) :=
  (A * p ^ (k % 2) * sqGap p q) / budgetContent k A B p q

/-- 先约公共因子 r，保留 N² 的全部精度，不要求 r 与 N 互素。 -/
theorem divided_digit (hp : q ≤ p) (hfg : F < G)
    (he : centeredProduct k g p * F = centeredProduct k g q * G)
    (hd : G - F = r * J) (hR : F * sqGap p q = r * E) :
    sqScale g k ^ 2 ∣ sqUnit g k * J + sqScale g k * E * offsetMoment k := by
  have hr : 0 < r := Nat.pos_of_mul_pos_right (hd ▸ Nat.sub_pos_of_lt hfg : 0 < r * J)
  have hh := centered_raw hp he
  have ht : (G : ℤ) - F = (r : ℤ) * J := by
    rw [← Nat.cast_sub hfg.le, hd, Nat.cast_mul]
  have hv : sqScale g k ^ 2 * r ∣ sqScale g k * (sqScale g k * sqGap p q) * F := by
    refine ⟨E, ?_⟩
    rw [mul_assoc (sqScale g k ^ 2), ← hR]
    ring
  have hh' := (show (↑(sqScale g k ^ 2 * r : ℕ) : ℤ) ∣
      ↑(sqScale g k * (sqScale g k * sqGap p q) * F : ℕ) by exact_mod_cast hv).trans hh
  have hR' := congrArg (Nat.cast : ℕ → ℤ) hR
  push_cast at hR'
  rw [ht, correction] at hh'
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_pow]
  apply ((centered_coprime k g q).pow_left (m := 2)).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_right (show (r : ℤ) ≠ 0 by positivity)).mp
  convert hh' using 1
  · simp only [Nat.cast_mul, Nat.cast_pow, sqScale]
  · push_cast
    unfold sqScale at *
    push_cast
    linarith only [congrArg (· * (centeredProduct k g q * (reducedScale g k : ℤ) ^ 2 *
      (offsetMoment k : ℤ))) hR']

private theorem gcd_from_sum (h : N ^ 2 ∣ c * J + N * E * H)
    (hc : N.Coprime c) (he : J.Coprime E) :
    J.gcd (N ^ 2) = N * H.gcd N := by
  have h₁ : N ∣ J := by
    apply hc.dvd_of_dvd_mul_left
    exact (Nat.dvd_add_left ((dvd_mul_right N E).mul_right H)).mp
      ((dvd_pow_self N (by decide : 2 ≠ 0)).trans h)
  have h₂ : (c * J).gcd (N ^ 2) = (N * E * H).gcd (N ^ 2) := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
      exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_left _ _)).mpr ((Nat.gcd_dvd_right _ _).trans h)
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left _ _)).mp ((Nat.gcd_dvd_right _ _).trans h)
  have h₃ := (Nat.Coprime.of_dvd_left h₁ he).symm.pow_right 2
  rw [(hc.symm.pow_right 2).gcd_mul_left_cancel, mul_comm N E,
    mul_assoc, h₃.gcd_mul_left_cancel, sq, Nat.gcd_mul_left] at h₂
  rwa [sq]

theorem moment_test (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    sqScale g k ^ 2 ∣ sqUnit g k * strippedDiff k A B p q +
      sqScale g k * strippedSlope k A B p q * offsetMoment k := by
  have hp : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  have hh := centered_pairs hx hy (paired_from_product hx hy ((exact_ratio m n k).mp he))
  apply divided_digit hp (budget_power_gap hk hm he hx hy (by omega)) hh
    (r := budgetContent k (coef n m k) (coef m n k) p q)
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm

/-- 未知尺度的平方和四次方同时受到一个只含方向与周期系数的整数 J 约束。 -/
theorem moment_exact (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    (strippedDiff k (coef n m k) (coef m n k) p q).gcd (sqScale g k ^ 2) =
      sqScale g k * (offsetMoment k).gcd (sqScale g k) := by
  apply gcd_from_sum (moment_test hk hm he hx hy) (((scale_coprime g k).pow_left 2).pow_right 2)
  have h₀ : 0 < residual k (coef n m k) (coef m n k) p q :=
    Nat.sub_pos_of_lt (budget_power_gap hk hm he hx hy (by omega))
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h₀)

end Erdos677.Ray
