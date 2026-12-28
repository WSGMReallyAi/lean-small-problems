module

public import LeanSmallProblems.Erdos677.PrimalTrace

/-!
# 两条短行成比例时的共同核

约分中心后，核方向有三个平方坐标。第四个坐标的整性
再要求系数包含一个去掉公共因子的二次量。
-/

@[expose] public section
namespace Erdos677.PrimalPlane
open PrimalAxis PrimalTrace
variable {p q g z u j h C d n a b c N L : ℤ}

theorem kernel (hg : g ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsCoprime p q)
    (hl : u * (g * q) = j * (g * p)) (hr : j * (g * q) = h * (g * p)) :
    ∃ z : ℤ, u = z * p ^ 2 ∧ j = z * p * q ∧ h = z * q ^ 2 := by
  have hx : u * q = j * p := mul_left_cancel₀ hg (by linear_combination hl)
  have hy : j * q = h * p := mul_left_cancel₀ hg (by linear_combination hr)
  have hj : p ∣ j := hc.dvd_of_dvd_mul_right (by rw [hy]; exact dvd_mul_left _ _)
  have hk : q ∣ j := hc.symm.dvd_of_dvd_mul_right (by rw [← hx]; exact dvd_mul_left _ _)
  obtain ⟨w,hw⟩ := hj
  rw [hw] at hk
  obtain ⟨z,hz⟩ := hc.symm.dvd_of_dvd_mul_left hk
  rw [hz] at hw
  refine ⟨z,mul_right_cancel₀ hq ?_,by rw [hw]; ring,mul_right_cancel₀ hp ?_⟩
  · rw [hx,hw]; ring
  · rw [← hy,hw]; ring

theorem factor (p q z t : ℝ) :
    defect (z * p ^ 2) (z * p * q) (z * q ^ 2) t = z * (p - t * q) * (t * p - q) := by
  unfold defect
  ring

theorem restriction (hp : p ≠ 0) (hq : q ≠ 0)
    (hN : N = a * (g * p) ^ 2 + b * (g * p) * (g * q) + c * (g * q) ^ 2)
    (hl : first C d n a b c N (g * p) (g * q) = 0)
    (hr : second C d n a b c N (g * p) (g * q) = 0)
    (hj : mid C d b = z * p * q)
    (hL : L = 3 * ((g * p) ^ 2 + (g * q) ^ 2) - 2 * C) :
    L ∣ (n - d) * z * ((g * p) ^ 2 - (g * q) ^ 2) ^ 2 := by
  have hc := compatible hN hl hr
  rw [hj] at hc
  refine ⟨-(2 * d * n * g ^ 2 * N),mul_left_cancel₀ (mul_ne_zero hp hq) ?_⟩
  rw [hL]
  linear_combination -hc

theorem bezout {D B : ℤ} (h : L ∣ B * D) : L ∣ B * (Int.gcd L D : ℤ) := by
  rw [Int.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc B]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left h _)

theorem lower {D B : ℤ} (hL : 0 < L) (hB : B ≠ 0) (h : L ∣ B * D) :
    L ≤ |B| * (Int.gcd L D : ℤ) := by
  have hp : 0 < (Int.gcd L D : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_left D hL.ne'
  have ht := bezout h
  have h₀ := mul_pos (abs_pos.mpr hB) hp
  apply Int.le_of_dvd h₀
  rcases abs_choice B with he|he
  · rwa [he]
  · rwa [he,neg_mul,dvd_neg]

theorem combine {r s v w : ℤ} (hr : r ≠ 0 ∨ s ≠ 0) (he : r * w - s * v = 0) :
    ∃ A B : ℤ, (A ≠ 0 ∨ B ≠ 0) ∧ A * r + B * v = 0 ∧ A * s + B * w = 0 ∧
      (A = v ∧ B = -r ∨ A = w ∧ B = -s) := by
  rcases hr with h|h
  · exact ⟨v,-r,Or.inr (neg_ne_zero.mpr h),by ring,by linear_combination -he,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨w,-s,Or.inr (neg_ne_zero.mpr h),by linear_combination he,by ring,Or.inr ⟨rfl,rfl⟩⟩

end Erdos677.PrimalPlane
