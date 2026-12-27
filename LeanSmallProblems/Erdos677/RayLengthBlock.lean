module

public import LeanSmallProblems.Erdos677.RayZeroScale
public import LeanSmallProblems.Erdos677.RaySecant

/-!
# 由长度、真实中心尺度和偏移因子确定整个单位分支

在零分支整除式中保留任意乘数 z。两端对 z 的整除条件等价，
所以除尽最大公因数后，约化模数本身相等。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k m n p q g t N H K D : ℕ}

/-- 零侧约除对任意自然数有效，不要求被检验的量是平方数。 -/
theorem zero_cancel_mul (hn : 0 < N) (hv : K.gcd N = H.gcd N) (hd : D.Coprime H)
    (x : ℕ) :
    reducedMod N K * D ^ 2 ∣ x ↔ N * D ^ 2 ∣ x * H := by
  let δ := H.gcd N
  have hδ : 0 < δ := Nat.gcd_pos_of_pos_right _ hn
  have hz : δ * (reducedMod N K * D ^ 2) = N * D ^ 2 := by
    rw [← mul_assoc, reducedMod, hv, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have he : H.gcd (N * D ^ 2) = δ := by
    rw [Nat.gcd_comm, (hd.pow_left 2).gcd_mul_right_cancel, Nat.gcd_comm]
  rw [← Nat.mul_dvd_mul_iff_left hδ, hz, mul_comm δ]
  constructor
  · intro h
    exact h.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _))
  · intro h
    rw [← he, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h (dvd_mul_left _ _)

theorem joint_zero_mul_iff (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D)
    (ht : 0 < t) (hgt : g * t = spanCap k (coef n m k) (coef m n k) p q) (z : ℕ) :
    jointMod k (coef n m k) (coef m n k) p q D ∣ t ^ 2 * z ↔
      (g * D) ^ 2 ∣ offsetLcm k ^ 2 * offsetMoment k * z := by
  let A := coef n m k
  let B := coef m n k
  have hG : 0 < spanCap k A B p q :=
    unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
  have hv := (unitCap_spec (I := A * B) (by omega : 2 ≤ k) (spanBudget_dvd k A B p q)
    (stripped_pos hk hm he hx hy)).1.1.2
  apply (zero_cancel_mul (pow_pos (reducedScale_pos _ hG) _) (coeff_profile hG hv)
    (moment_coprime (by omega) hd.1) (t ^ 2 * z)).trans
  rw [mul_assoc, mul_comm z, mul_assoc (offsetLcm k ^ 2)]
  exact zero_length_iff hG ht hgt hd.2.2

def lengthBlock (k g D : ℕ) : ℕ :=
  (g * D) ^ 2 / ((g * D) ^ 2).gcd (offsetLcm k ^ 2 * offsetMoment k)

private theorem cancel_block {M : ℕ} (hm : 0 < M) (w z : ℕ) :
    M ∣ w * z ↔ M / M.gcd w ∣ z := by
  have hh := cancel_secant hm (z : ℤ) (w : ℤ)
  rwa [mul_comm, ← Nat.cast_mul, Int.natCast_dvd_natCast, Int.natAbs_natCast,
    Int.natCast_dvd_natCast] at hh

/-- 单位侧的精确模数。右侧不使用方向、周期系数或上限 G。 -/
theorem joint_block_eq (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D)
    (ht : 0 < t) (hgt : g * t = spanCap k (coef n m k) (coef m n k) p q) :
    let S := jointMod k (coef n m k) (coef m n k) p q D
    S / S.gcd (t ^ 2) = lengthBlock k g D := by
  intro S
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hs : 0 < S := jointMod_pos (hgt ▸ Nat.mul_pos hg ht) hd.1
  have hgd := pow_pos (Nat.mul_pos hg (Nat.pos_of_ne_zero hd.1.1.ne_zero)) 2
  have hh (z : ℕ) : S / S.gcd (t ^ 2) ∣ z ↔ lengthBlock k g D ∣ z := by
    rw [← cancel_block hs, lengthBlock, ← cancel_block hgd]
    exact joint_zero_mul_iff hk hm he hx hy hd ht hgt z
  exact Nat.dvd_antisymm ((hh _).mpr (dvd_refl _)) ((hh _).mp (dvd_refl _))

end Erdos677.Ray
