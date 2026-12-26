module

public import LeanSmallProblems.Erdos677.CenterProbe

/-!
# 从比值的双侧幂界到二次近似

只需一个有相对误差界的近似比 W/Z。误差的两侧可不对称。
在每个高度带内，分母上界取 16 N²，得到与高度无关的整数偏差界。
-/

@[expose] public section
namespace Erdos677.RatioGap

variable {k A B Z W H F r s T N Y : ℕ}

/-- W/Z 从下方逼近 (B/A)^(1/k)，相对误差不超过 F/H。 -/
theorem ratio_probe (hk : 0 < k) (ha : 0 < A)
    (hl : A * W ^ k ≤ B * Z ^ k)
    (hu : B * (Z * H) ^ k ≤ A * (W * (H + F)) ^ k)
    (hr : approx k A B T r s) :
    s * (T+1) * W ≤ (r * (T+1) + 1) * Z ∧
    r * (T+1) * Z * H ≤ s * (T+1) * W * (H + F) + Z * H := by
  obtain ⟨_,_,h₁,h₂⟩ := hr
  constructor
  · apply (Nat.pow_le_pow_iff_left hk.ne').mp
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = (A * W ^ k) * (s * (T+1)) ^ k := by rw [mul_pow]; ring
      _ ≤ (B * Z ^ k) * (s * (T+1)) ^ k := Nat.mul_le_mul_right _ hl
      _ = B * (s * (T+1)) ^ k * Z ^ k := by ring
      _ ≤ A * (r * (T+1) + 1) ^ k * Z ^ k := Nat.mul_le_mul_right _ h₂
      _ = _ := by rw [mul_pow _ Z]; ring
  have h : (r * (T+1) - 1) * (Z * H) ≤ s * (T+1) * (W * (H + F)) := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = (A * (r * (T+1) - 1) ^ k) * (Z * H) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ B * (s * (T+1)) ^ k * (Z * H) ^ k := Nat.mul_le_mul_right _ h₁
      _ = B * (Z * H) ^ k * (s * (T+1)) ^ k := by ring
      _ ≤ A * (W * (H + F)) ^ k * (s * (T+1)) ^ k := Nat.mul_le_mul_right _ hu
      _ = _ := by rw [mul_pow (s * _)]; ring
  linarith only [h, Nat.mul_le_mul_right (Z * H)
    (show r*(T+1) ≤ (r*(T+1) - 1) + 1 by omega)]

theorem square_budget (hk : 2 ≤ k) (hy : k * N ≤ Y) (hy' : Y ≤ 2 * k * N)
    (hz : Z ≤ 3 * Y ^ 2) (hw : W ≤ 48 * Y ^ 2) (hb : 9 * Y ^ 4 ≤ 4 * H)
    (hh : 0 < H) (hs : s ≤ 16 * N ^ 2)
    (hl : s * (16 * N ^ 2 + 1) * W ≤ (r * (16 * N ^ 2 + 1) + 1) * Z)
    (hu : r * (16 * N ^ 2 + 1) * Z * H ≤ s * (16 * N ^ 2 + 1) * W * (H + (k - 1) ^ 4) + Z * H) :
    s * W < r * Z + (k ^ 2 - 1) ∧ r * Z < s * W + 343 * k ^ 2 := by
  have hk' : 4 ≤ k ^ 2 := by nlinarith
  have hz' : Z < (16 * N ^ 2 + 1)*(k ^ 2 - 1) := by
    have h : 12 * k ^ 2 ≤ 16 * (k ^ 2 - 1) := by omega
    linarith only [hz,Nat.pow_le_pow_left hy' 2,Nat.mul_le_mul_left (N^2) h,
      show 0 < k ^ 2 - 1 by omega]
  refine ⟨Nat.lt_of_mul_lt_mul_left (a := 16 * N ^ 2 + 1) (by linarith only [hl,hz']),?_⟩
  have bound : s * W * (k - 1) ^ 4 ≤ 342 * k ^ 2 * H := by
    calc
      _ ≤ 16 * N^2 * (48 * Y^2) * k^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul hs hw) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = 768 * (k*N)^2 * Y^2 * k ^ 2 := by ring
      _ ≤ 768 * Y^2 * Y^2 * k ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _)))
      _ ≤ _ := by linarith only [Nat.mul_le_mul_right (k ^ 2) hb,Nat.zero_le (k ^ 2 * H)]
  apply Nat.lt_of_mul_lt_mul_right (a := H)
  apply Nat.lt_of_mul_lt_mul_left (a := 16 * N ^ 2 + 1)
  have ht := Nat.mul_lt_mul_of_pos_right
    (hz'.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) hh
  linarith only [ht,hu,Nat.mul_le_mul_left (16 * N ^ 2 + 1) bound]

theorem quadratic_band (hk : 2 ≤ k) (ha : 0 < A)
    (hy : k * N ≤ Y) (hy' : Y ≤ 2 * k * N)
    (hz : Z ≤ 3 * Y ^ 2) (hw : W ≤ 48 * Y ^ 2) (hb : 9 * Y ^ 4 ≤ 4 * H)
    (hh : 0 < H) (hl : A * W ^ k ≤ B * Z ^ k)
    (hu : B * (Z * H) ^ k ≤ A * (W * (H + (k - 1) ^ 4)) ^ k)
    (hr : approx k A B (16 * N ^ 2) r s) :
    s * W < r * Z + (k ^ 2 - 1) ∧ r * Z < s * W + 343 * k ^ 2 :=
  (ratio_probe (by omega) ha hl hu hr).elim (square_budget hk hy hy' hz hw hb hh hr.2.1)

end Erdos677.RatioGap
