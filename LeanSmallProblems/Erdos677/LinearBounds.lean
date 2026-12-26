module

public import LeanSmallProblems.Erdos677.BandTest

/-!
# 只用中心幂界即可推出全部一次近似的窄带

本文件不需要连续乘积等式。分子分母的两侧幂界可以各自交叉相乘。
-/

@[expose] public section
namespace Erdos677.RatioGap

variable {k A B X Y N u v : ℕ}

theorem cross_power {x y z t : ℕ} (hk : 0 < k) (ha : 0 < A)
    (h : A * x ^ k ≤ B * y ^ k) (h' : B * z ^ k ≤ A * t ^ k) : x*z ≤ y*t := by
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [mul_pow,mul_pow,mul_comm (y ^ k),← mul_assoc,← mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ h')

theorem approx_square (hk : 0 < k) (ha : 0 < A) (hb : B ^ 2 ≤ 16 ^ k * A ^ 2)
    (h : SquareBounds X Y (A ^ 2) (B ^ 2) k) (hp : approx k A B N u v) :
    v * (N+1) * X ≤ (u * (N+1) + 1) * Y ∧
    u * (N+1) - 1 ≤ 4 * (v * (N+1)) ∧
    (u * (N+1) - 1)^2 * (Y^2 - (k-1)^2) ≤ (v * (N+1) * X)^2 := by
  have h₁ := Nat.pow_le_pow_left hp.2.2.1 2
  have h₂ := Nat.pow_le_pow_left hp.2.2.2 2
  have hs (a b : ℕ) : (a * b ^ k)^2 = a^2 * (b^2)^k := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm k]
  rw [hs,hs] at h₁ h₂
  have ht := cross_power hk (Nat.pow_pos ha) h.1 h₂
  have hu := cross_power hk (Nat.pow_pos ha) h₁ h.2
  have hw := h₁.trans (Nat.mul_le_mul_right _ hb)
  refine ⟨?_,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow _ X,mul_pow _ Y,mul_comm _ (X^2),mul_comm _ (Y^2)]
    exact ht
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < A ^ 2 from Nat.pow_pos ha)
    rw [mul_pow 4,show 4^2 = (16 : ℕ) by norm_num,mul_pow 16]
    exact hw.trans_eq (by ac_rfl)
  · rwa [mul_pow _ X]

theorem band_of_powers (hk : 0 < k) (ha : 0 < A) (hb : B ^ 2 ≤ 16 ^ k * A ^ 2)
    (h : SquareBounds X Y (A ^ 2) (B ^ 2) k) (hp : approx k A B N u v)
    (hy : 0 < Y) (hl : k * N ≤ Y) (hu : Y ≤ 2 * k * N) :
    v * X < u * Y + 2 * k ∧ u * Y < v * X + 5 * k := by
  obtain ⟨h₁,h₂,h₃⟩ := approx_square hk ha hb h hp
  let R := u * (N+1) - 1
  let S := v * (N+1)
  have hr : R * Y^2 ≤ S * X * Y + R * (k-1)^2 := by
    rcases le_or_gt (R * Y) (S * X) with hle|hlt
    · rw [sq,← mul_assoc]
      exact (Nat.mul_le_mul_right _ hle).trans (Nat.le_add_right _ _)
    have hr : 0 < R := Nat.pos_of_mul_pos_right hlt.bot_lt
    apply Nat.le_of_mul_le_mul_left _ hr
    have hu' : R^2 * Y^2 ≤ (S*X)^2 + R^2 * (k-1)^2 := by
      change R^2 * (Y^2 - (k-1)^2) ≤ (S*X)^2 at h₃
      rw [Nat.mul_sub] at h₃
      omega
    linarith only [hu',Nat.mul_le_mul_left (S * X) hlt.le]
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := N+1)
    linarith only [hu,h₁,hk]
  · have ht := band_convex hk hy hl (hu.trans (by nlinarith)) hp.2.1
    apply Nat.lt_of_mul_lt_mul_right (a := Y * (N + 1))
    have h₀ := Nat.mul_le_mul_right (Y^2) (show u*(N+1) ≤ R+1 by unfold R; omega)
    unfold S R at *
    linarith only [hr,h₀,Nat.mul_le_mul_right ((k-1)^2) h₂,ht]

end Erdos677.RatioGap
