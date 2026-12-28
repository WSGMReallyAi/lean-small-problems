module

public import LeanSmallProblems.Erdos677.PrimalTrace

/-!
# 同模长共轭根上的非消失

三个互异且模长都大于一的根在 z + 1/z 下仍互异。
对整数系数，取两方向平方和即可排除零多项式。
-/

@[expose] public section
namespace Erdos677.PrimalOrbit
open PrimalTrace

variable {R : Type*} [Field R] {B D E a b c : R}

theorem divide (ha : a ≠ 0) (he : reciprocal B D E a = 0) :
    lower B D E (a + a⁻¹) = 0 := by
  rw [degree_two B D E a (a + a⁻¹) (by rw [mul_add,mul_inv_cancel₀ ha,sq])] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)

theorem line (hne : a ≠ b) (ha : lower B D E a = 0) (hb : lower B D E b = 0) :
    B * (a + b) + 6 * D * E = 0 := by
  unfold lower at ha hb
  apply (mul_eq_zero.mp (show (a - b) * (B * (a + b) + 6 * D * E) = 0 by
    linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr hne)

theorem three (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : lower B D E a = 0) (hb : lower B D E b = 0) (hc : lower B D E c = 0) :
    6 * (D ^ 2 + E ^ 2) = 0 := by
  have hl := line hab ha hb
  have hr := line hac ha hc
  have hz : B * (b - c) = 0 := by linear_combination hl - hr
  have hB := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hbc)
  rw [hB] at hl
  unfold lower at ha
  rw [hB] at ha
  linear_combination a * hl - ha

theorem nonzero {z : ℂ} (h : 1 < ‖z‖) : z ≠ 0 :=
  fun he => by rw [he,norm_zero] at h; linarith

theorem distinct {z w : ℂ} (hz : 1 < ‖z‖) (hw : 1 < ‖w‖) (hne : z ≠ w) :
    z + z⁻¹ ≠ w + w⁻¹ := by
  intro he
  have hh : (z - w) * (z * w - 1) = 0 := by
    linear_combination z * w * he - w * mul_inv_cancel₀ (nonzero hz) +
      z * mul_inv_cancel₀ (nonzero hw)
  have hp := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne))
  have h₁ := one_lt_mul_of_lt_of_le hz hw.le
  rw [← norm_mul,hp,norm_one] at h₁
  exact lt_irrefl _ h₁

theorem obstruction {B D E : ℤ} (he : ¬(D = 0 ∧ E = 0))
    {u v w : ℂ} (hu : 1 < ‖u‖) (hv : 1 < ‖v‖) (hw : 1 < ‖w‖)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h₁ : reciprocal (B : ℂ) D E u = 0)
    (h₂ : reciprocal (B : ℂ) D E v = 0)
    (h₃ : reciprocal (B : ℂ) D E w = 0) : False := by
  have h := three (distinct hu hv huv) (distinct hu hw huw) (distinct hv hw hvw)
    (divide (nonzero hu) h₁) (divide (nonzero hv) h₂) (divide (nonzero hw) h₃)
  have hi : 6 * (D ^ 2 + E ^ 2) = 0 := by exact_mod_cast h
  exact he ⟨by nlinarith [sq_nonneg E],by nlinarith [sq_nonneg D]⟩

end Erdos677.PrimalOrbit
