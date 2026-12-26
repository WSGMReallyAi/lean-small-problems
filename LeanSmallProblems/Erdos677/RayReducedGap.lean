module

public import LeanSmallProblems.Erdos677.RayReduced
public import LeanSmallProblems.Erdos677.GapDet

/-!
# 中心约化同余的缺额预检

用两侧互素缺额 U、V 将连续乘积的比写成 AU、BV 的精确等式。
对同时整除 w² 与 |U−V| 的任意模数，U、V 代表同一个可逆元。
当 k ≥ 2 时，第一项偏移 k−1 已保证 w 整除反向中心 R。
因此只要 R² 整除 |U−V|，就能推出完整的中心约化同余。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap Alignment.Sieve Auxiliary

variable {m n k p q g N : ℕ}

private lemma mod_dist {a b : ℕ} : a ≡ b [MOD N] ↔ N ∣ Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

/-- 任何公因数都保留相应精度，无需先假定最小公倍数相等。 -/
theorem reduced_mod_of_gap_dvd (hx : center m k = p * g) (hy : center n k = q * g)
    (hw : N ∣ reducedScale g k ^ 2) (hd : N ∣ Nat.dist (gap n m k) (gap m n k)) :
    coef n m k * p ^ (k % 2) ≡ coef m n k * q ^ (k % 2) [MOD N] := by
  have he : prodI m k * (coef n m k * gap n m k) =
      prodI n k * (coef m n k * gap m n k) := by
    rw [gap_product m n k, gap_product n m k, Nat.gcd_comm (loss n k),
      show common n m k = common m n k from Nat.gcd_comm _ _]
    ring
  have h := (reduced_mod_of_product hx hy he).of_dvd hw
  have hc : N.Coprime (gap n m k) := Nat.Coprime.of_dvd_left hd
    (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) (gap_prod_coprime_dist n m k)).symm
  apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
  rw [mul_comm (coef n m k), mul_comm (coef m n k), mul_assoc, mul_assoc] at h
  exact h.trans ((mod_dist.mpr hd).symm.mul_right _)

theorem reduced_mod_of_gap (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : reducedScale g k ^ 2 ∣ Nat.dist (gap n m k) (gap m n k)) :
    coef n m k * p ^ (k % 2) ≡ coef m n k * q ^ (k % 2) [MOD reducedScale g k ^ 2] :=
  reduced_mod_of_gap_dvd hx hy dvd_rfl hd

/-- 利用 (k−1)z = xz − (m+1)·2z 同时处理奇偶两种情形。 -/
theorem reducedScale_dvd_of_twice {z : ℕ} (hk : 2 ≤ k) (hx : center m k = p * g)
    (hz : g ∣ 2 * z) : reducedScale g k ∣ z := by
  have ht : k - 1 ∣ offsetLcm k := by
    have hi : 1 ∈ Ioc 0 (k / 2) := mem_Ioc.mpr (by omega)
    rw [show k - 1 = k + 1 - 2 * 1 by omega]
    exact Finset.dvd_lcm (f := fun i ↦ k + 1 - 2 * i) hi
  apply (Packets.outside_iff (offsetLcm_pos k)).mpr
  have h : g ∣ center m k * z := by rw [hx]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : center m k * z = (k - 1) * z + (m + 1) * (2 * z) := by
    rw [show center m k = k - 1 + (m + 1) * 2 by unfold center; omega]
    ring
  rw [he] at h
  exact ((Nat.dvd_add_iff_left (hz.mul_left (m + 1))).mpr h).trans (Nat.mul_dvd_mul ht (dvd_refl z))

theorem reducedScale_dvd_reverse (hk : 2 ≤ k) (hx : center m k = p * g)
    (hy : center n k = q * g) : reducedScale g k ∣ m + n + k + 1 := by
  apply reducedScale_dvd_of_twice hk hx
  rw [show 2 * (m + n + k + 1) = center m k + center n k by unfold center; ring, hx, hy]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)

theorem reduced_mod_of_reverse (hk : 2 ≤ k) (hx : center m k = p * g)
    (hy : center n k = q * g) (hd : (m + n + k + 1) ^ 2 ∣ Nat.dist (gap m n k) (gap n m k)) :
    coef n m k * p ^ (k % 2) ≡ coef m n k * q ^ (k % 2) [MOD reducedScale g k ^ 2] := by
  apply reduced_mod_of_gap hx hy
  rw [Nat.dist_comm]
  exact (pow_dvd_pow_of_dvd (reducedScale_dvd_reverse hk hx hy) 2).trans hd

/-- 式 (5) 的绝对差形式，两侧任意次序均适用。 -/
theorem offset_dvd_of_reverse (hk : 2 ≤ k) (hx : center m k = p * g)
    (hy : center n k = q * g) (hd : (m + n + k + 1) ^ 2 ∣ Nat.dist (gap m n k) (gap n m k)) :
    g ^ 2 ∣ offsetLcm k ^ 2 * Nat.dist (coef m n k * q ^ (k % 2)) (coef n m k * p ^ (k % 2)) := by
  have hh := mod_dist.mp (reduced_mod_of_reverse hk hx hy hd).symm
  have h := Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right g (offsetLcm k)) 2) hh
  rwa [← mul_pow, reducedScale, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at h

end Erdos677.Ray
