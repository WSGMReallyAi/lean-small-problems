module

public import Mathlib

/-!
# 用幂和同时读取各个子模数上的指定坐标

在一个固定模数下，只要除指定位置以外的项都有一层整除，
任意正次幂之和与相同总次数的加权和就都按总次数提升精度。
-/

@[expose] public section
namespace Erdos677.PowerSelector

variable {ι : Type*}

/-- 总次数为 h+1 的幂和。 -/
def power (s : Finset ι) (r : ι → ℤ) (h : ℕ) : ℤ :=
  ∑ j ∈ s, r j ^ (h + 1)

/-- 把幂和中的一个因子换成另一列整数。 -/
def weight (s : Finset ι) (r w : ι → ℤ) (h : ℕ) : ℤ :=
  ∑ j ∈ s, w j * r j ^ h

variable {s : Finset ι} {i : ι} {r w : ι → ℤ} {q a b : ℤ}

theorem power_modEq (h : ℕ) (hi : i ∈ s) (hr : ∀ j ∈ s, j ≠ i → q ∣ r j) :
    power s r h ≡ r i ^ (h + 1) [ZMOD q ^ (h + 1)] := by
  unfold power
  exact Int.sum_modEq_single (fun hni => (hni hi).elim)
    fun j hj hne => Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (hr j hj hne) _)

theorem weight_modEq (h : ℕ) (hi : i ∈ s) (hr : ∀ j ∈ s, j ≠ i → q ∣ r j)
    (hw : ∀ j ∈ s, j ≠ i → q ∣ w j) :
    weight s r w h ≡ w i * r i ^ h [ZMOD q ^ (h + 1)] := by
  unfold weight
  apply Int.sum_modEq_single (fun hni => (hni hi).elim)
  intro j hj hne
  rw [Int.modEq_zero_iff_dvd, pow_succ']
  exact mul_dvd_mul (hw j hj hne) (pow_dvd_pow_of_dvd (hr j hj hne) h)

private theorem lift_coprime {x y z : ℤ} (h : x ≡ y [ZMOD z]) (hc : IsCoprime z y) :
    IsCoprime z x := by
  obtain ⟨w, hw⟩ := h.symm.dvd
  rw [show x = y + w * z by linear_combination hw]
  exact hc.add_mul_right_right w

theorem power_coprime (h : ℕ) (hi : i ∈ s) (hr : ∀ j ∈ s, j ≠ i → q ∣ r j)
    (hri : IsCoprime q (r i)) : IsCoprime (q ^ (h + 1)) (power s r h) :=
  lift_coprime (power_modEq h hi hr) hri.pow

theorem weight_coprime (h : ℕ) (hi : i ∈ s) (hr : ∀ j ∈ s, j ≠ i → q ∣ r j)
    (hw : ∀ j ∈ s, j ≠ i → q ∣ w j) (hri : IsCoprime q (r i)) (hwi : IsCoprime q (w i)) :
    IsCoprime (q ^ (h + 1)) (weight s r w h) :=
  lift_coprime (weight_modEq h hi hr hw) (hwi.mul_right hri.pow_right).pow_left

/-- 同一位置的比例关系提升至与总次数相同的精度，不需要除法或互素性。 -/
theorem transfer (h : ℕ) (hi : i ∈ s) (hr : ∀ j ∈ s, j ≠ i → q ∣ r j)
    (hw : ∀ j ∈ s, j ≠ i → q ∣ w j) (heq : b * r i = a * w i) :
    b * power s r h ≡ a * weight s r w h [ZMOD q ^ (h + 1)] := by
  apply ((power_modEq h hi hr).mul_left b).trans
  rw [pow_succ' (r i), ← mul_assoc, heq, mul_assoc]
  exact ((weight_modEq h hi hr hw).mul_left a).symm

end Erdos677.PowerSelector
