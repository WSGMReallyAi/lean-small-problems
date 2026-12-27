module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Radical.NatInt
public import LeanSmallProblems.Erdos677.MovingRadical

/-!
# 有理迹的两个固定标记和一个移动标记

直接调用 Mathlib 的 Chebyshev 多项式恒等式及根基乘积整除。
-/

@[expose] public section
namespace Erdos677.MovingTrace

open Polynomial UniqueFactorizationMonoid MovingRadical

/-- 这里的 C 和 S 使用自变量为 2 cos θ 的约定。 -/
theorem trace_square (n : ℤ) :
    Chebyshev.C ℚ n ^ 2 - 4 = (X ^ 2 - 4) * Chebyshev.S ℚ (n - 1) ^ 2 := by
  have h := Chebyshev.S_sq_add_S_sq ℚ (n - 1)
  rw [sub_add_cancel] at h
  rw [Chebyshev.C_eq_S_sub_X_mul_S]
  linear_combination 4 * h

/-- 已经清分母的整数 M、W 满足同一平方类关系。 -/
theorem clear_square (n : ℤ) {u v M N W : ℤ} (hv : v ≠ 0)
    (hm : (M : ℚ) = N * (Chebyshev.C ℚ n).eval (u / (v : ℚ)))
    (hw : (v : ℚ) * W = N * (Chebyshev.S ℚ (n - 1)).eval (u / (v : ℚ))) :
    M ^ 2 - 4 * N ^ 2 = (u ^ 2 - 4 * v ^ 2) * W ^ 2 := by
  have h := congrArg (Polynomial.eval (u / (v : ℚ))) (trace_square n)
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  have ht : (M : ℚ) ^ 2 - 4 * N ^ 2 = ((u : ℚ) ^ 2 - 4 * v ^ 2) * W ^ 2 := by
    rw [hm]
    field_simp at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hv')
    linear_combination (N : ℚ) ^ 2 * h -
      ((u : ℚ) ^ 2 - 4 * v ^ 2)
        * ((v : ℚ) * W + N * (Chebyshev.S ℚ (n - 1)).eval (u / (v : ℚ))) * hw
  exact_mod_cast ht

/-- 对任意移动标记的剩余因子 L，一次性给出完整截断计数上界。 -/
theorem trace_radical {v M N D W L : ℤ} {k : ℕ} (hk : 0 < k)
    (hn : N = v ^ k) (hs : M ^ 2 - 4 * N ^ 2 = D * W ^ 2) :
    rad (N * (M ^ 2 - 4 * N ^ 2) * L).natAbs ≤ (v * D * W * L).natAbs := by
  rw [hs, hn]
  by_cases he : (v ^ k * (D * W ^ 2) * L).natAbs = 0
  · simp [he,rad]
  simp only [Int.natAbs_mul, Int.natAbs_pow] at he ⊢
  rw [rad, ite_eq_right he, ← Nat.radical_eq_prod_primeFactors]
  have hd : radical (v.natAbs ^ k * (D.natAbs * W.natAbs ^ 2) * L.natAbs) ∣
      radical (v.natAbs ^ k) * (radical D.natAbs * radical (W.natAbs ^ 2)) * radical L.natAbs :=
    radical_mul_dvd.trans (mul_dvd_mul
      (radical_mul_dvd.trans (mul_dvd_mul dvd_rfl radical_mul_dvd)) dvd_rfl)
  rw [radical_pow _ hk.ne', radical_pow _ (by decide : (2 : ℕ) ≠ 0)] at hd
  rw [mul_assoc v.natAbs]
  apply Nat.le_of_dvd _ (hd.trans (mul_dvd_mul
    (mul_dvd_mul radical_dvd_self (mul_dvd_mul radical_dvd_self radical_dvd_self))
        radical_dvd_self))
  rw [Nat.pos_iff_ne_zero]
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff hk.ne',
        pow_eq_zero_iff (by decide : 2 ≠ 0)] at he ⊢
  exact he

end Erdos677.MovingTrace
