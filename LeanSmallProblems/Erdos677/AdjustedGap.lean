module

public import LeanSmallProblems.Erdos677.UniversalProbe
public import LeanSmallProblems.Erdos677.WindowCover

/-!
# 由二次修正界约束真实缺额差

两组幂界共用中心修正项。取周期系数与实际乘积，消去中心修正项和公共权重。
对所得平方比使用整数形式的切线下界，避免开方及舍入误差。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period WindowCover

variable {m n k A B C D H F U V : ℕ}

/-- 一对位置、两组系数。约去正的中心幂后，只保留两组系数的交叉乘积。 -/
theorem adjusted_weights (hk : 0 < k) (h : AdjustedBounds m n k A B)
    (h' : AdjustedBounds m n k C D) :
    A * D * (4 * floorSq n k ^ 2) ^ k ≤
      B * C * (4 * floorSq n k ^ 2 + (k - 1) ^ 4) ^ k := by
  have hp : 0 < adj m k ^ k * adj n k ^ k := by
    rw [adj_eq m hk,adj_eq n hk]
    positivity
  apply Nat.le_of_mul_le_mul_right _ hp
  have ht := Nat.mul_le_mul h.1 h'.2
  rw [mul_pow (adj n k),mul_pow (adj m k)] at ht
  linarith only [ht]

/-- 两个方向均成立，无须假定碰撞。 -/
theorem envelope_ratio (hk : 0 < k) (hm : n + k ≤ m) (h : envelope m n k) :
    let H := 4 * floorSq n k ^ 2
    let F := (k - 1) ^ 4
    let U := Alignment.Sieve.gap n m k
    let V := Alignment.Sieve.gap m n k
    V ^ 2 * H ^ k ≤ U ^ 2 * (H + F) ^ k ∧ U ^ 2 * H ^ k ≤ V ^ 2 * (H + F) ^ k := by
  have ht := adjusted_of_ratio hk (by omega : n ≤ m) (mul_comm (prodI m k) (prodI n k))
  have hp := pow_pos (weight_pos m n k) 2
  dsimp only
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow,← weight_left,← weight_right,
      mul_pow (prodI m k),mul_pow (prodI n k),mul_comm (prodI m k ^ 2),mul_comm (prodI n k ^ 2)]
    exact adjusted_weights hk h.2 ht
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow,← weight_left,← weight_right,
      mul_pow (prodI m k),mul_pow (prodI n k)]
    exact adjusted_weights hk ht h.2

private lemma tangent_step (hk : 1 ≤ k) (H F : ℕ) :
    (2 * (H + F) - (k + 1) * F) ^ 2 * (H + F) ≤ (2 * (H + F) - k * F) ^ 2 * H := by
  by_cases h : (k + 1) * F ≤ 2 * (H + F)
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega : 2 * (H + F) ≤ (k + 1) * F)]
    simp
  rw [Nat.succ_mul k F] at h ⊢
  let a := 2 * (H + F) - k * F
  have ha : a + k * F = 2 * (H + F) := by unfold a; omega
  have hb : F ≤ a := by unfold a; omega
  have hc : H + F ≤ k*a := by
    have := Nat.mul_le_mul_left k hb
    have := Nat.le_mul_of_pos_left a hk
    omega
  change _ ≤ a ^ 2 * H
  have he : 2 * (H + F) - (k * F+F) + F = a := by unfold a; omega
  zify at he ha hc ⊢
  rw [eq_sub_of_add_eq he]
  linarith only [congrArg (fun x : ℤ ↦ x * F * a) ha,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ (F : ℤ) ^ 2 by positivity)]

/-- 当 k ≥ 2 时，（1−t）^(k/2) 在 t=0 处的切线是下界。
将负的切线值截为零后，在自然数中平方并清除分母。 -/
theorem tangent_power (H F : ℕ) (hk : 2 ≤ k) :
    (2 * (H + F) - k * F) ^ 2 * (H + F) ^ k ≤ (2 * (H + F)) ^ 2 * H ^ k := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [show 2 * (H + F) - 2*F = 2*H by omega]
    exact le_of_eq (by ring)
  | succ k hk ih =>
    rw [pow_succ (H + F) k,pow_succ H k]
    linarith only [Nat.mul_le_mul_right ((H + F)^k) (tangent_step (by omega : 1 ≤ k) H F),
      Nat.mul_le_mul_right H ih]

private lemma tangent_mul (hk : 2 ≤ k ∨ F = 0) (hy : 0 < H + F)
    (h : V ^ 2 * H ^ k ≤ U ^ 2 * (H + F) ^ k) :
    (2 * (H + F) - k * F) * V ≤ 2 * (H + F) * U := by
  have ht : (2 * (H + F) - k * F) ^ 2 * (H + F) ^ k ≤ (2 * (H + F)) ^ 2 * H ^ k := by
    rcases hk with hk|rfl
    · exact tangent_power H F hk
    · simp
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hy k)
  rw [mul_pow,mul_pow (2 * (H + F)) U]
  linarith only [Nat.mul_le_mul_right (V^2) ht,Nat.mul_le_mul_left ((2 * (H + F)) ^ 2) h]

theorem ratio_dist (hk : 2 ≤ k ∨ F = 0) (hy : 0 < H + F)
    (h : V ^ 2 * H ^ k ≤ U ^ 2 * (H + F) ^ k) (h' : U ^ 2 * H ^ k ≤ V ^ 2 * (H + F) ^ k) :
    2 * (H + F) * Nat.dist V U ≤ k * F * max V U := by
  have h₁ := tangent_mul hk hy h
  have h₂ := tangent_mul hk hy h'
  rw [Nat.sub_mul] at h₁ h₂
  rcases le_total V U with hu|hu
  · rw [Nat.dist_eq_sub_of_le hu,max_eq_right hu,Nat.mul_sub]
    omega
  · rw [Nat.dist_eq_sub_of_le_right hu,max_eq_left hu,Nat.mul_sub]
    omega

theorem envelope_gap_double (hk : 0 < k) (hm : n + k ≤ m) (h : envelope m n k) :
    2 * (4 * floorSq n k ^ 2 + (k - 1) ^ 4) *
        Nat.dist (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) ≤
      k * (k - 1) ^ 4 * max (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) := by
  have ht := envelope_ratio hk hm h
  apply ratio_dist _ _ ht.1 ht.2
  · by_cases h₂ : 2 ≤ k
    · exact Or.inl h₂
    · right; rw [show k = 1 by omega]; simp
  · rw [floorSq_eq n hk]; positivity

theorem envelope_gap_plus (hk : 0 < k) (hm : n + k ≤ m) (h : envelope m n k) :
    (4 * floorSq n k ^ 2 + (k - 1) ^ 4) *
        Nat.dist (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) ≤
      k * (k - 1) ^ 4 * max (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans
    (envelope_gap_double hk hm h)

theorem envelope_gap (hk : 0 < k) (hm : n + k ≤ m) (h : envelope m n k) :
    4 * floorSq n k ^ 2 * Nat.dist (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) ≤
      k * (k - 1) ^ 4 * max (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) :=
  (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (envelope_gap_plus hk hm h)

end Erdos677.RatioGap
