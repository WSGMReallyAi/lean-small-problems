module

public import Mathlib

/-!
# 两个互素系数的共同近似可以同时消去
-/

@[expose] public section
namespace Erdos677.BandPeel

variable {a b n m : ℤ} {α e f T : ℝ}

theorem cancel (ha : 0 < a) (hb : 0 < b) (hc : IsCoprime a b)
    (hn : |(a : ℝ) * α - n| ≤ e) (hm : |(b : ℝ) * α - m| ≤ f)
    (hs : b * e + a * f < 1) :
    ∃ z : ℤ, n = a * z ∧ m = b * z ∧ a * |α - z| ≤ e ∧ b * |α - z| ≤ f := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ht : |b * n - a * m| < (1 : ℤ) := by
    have h₁ := mul_le_mul_of_nonneg_left hn hb'.le
    have h₂ := mul_le_mul_of_nonneg_left hm ha'.le
    rw [← abs_of_pos hb', ← abs_mul] at h₁
    rw [← abs_of_pos ha', ← abs_mul] at h₂
    simp only [abs_of_pos ha',abs_of_pos hb',abs_le] at h₁ h₂
    have h : |(b : ℝ) * n - a * m| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact_mod_cast h
  have he : b * n = a * m := by rw [abs_lt] at ht; omega
  obtain ⟨z,hz⟩ := hc.dvd_of_dvd_mul_left (show a ∣ b * n from ⟨m,he⟩)
  have hw : m = b * z := mul_left_cancel₀ ha.ne' (by rw [← he,hz]; ring)
  refine ⟨z,hz,hw,?_,?_⟩
  · rw [hz,Int.cast_mul,← mul_sub,abs_mul,abs_of_pos ha'] at hn
    exact hn
  rw [hw,Int.cast_mul,← mul_sub,abs_mul,abs_of_pos hb'] at hm
  exact hm

theorem peel (hT : 0 < T) (ha : T < a) (ha' : (a : ℝ) ≤ 2 * T)
    (hb : T < b) (hb' : (b : ℝ) ≤ 2 * T) (hc : IsCoprime a b)
    (hn : |(a : ℝ) * α - n| ≤ e) (hm : |(b : ℝ) * α - m| ≤ e)
    (hs : 4 * T * e < 1) :
    ∃ z : ℤ, n = a * z ∧ m = b * z ∧ T * |α - z| ≤ e := by
  have he := (abs_nonneg _).trans hn
  have hl : b * e + a * e < 1 := by nlinarith
  obtain ⟨z,h₁,h₂,h₃,_⟩ := cancel (by exact_mod_cast hT.trans ha)
    (by exact_mod_cast hT.trans hb) hc hn hm hl
  exact ⟨z,h₁,h₂,(mul_le_mul_of_nonneg_right ha.le (abs_nonneg _)).trans h₃⟩

end Erdos677.BandPeel
