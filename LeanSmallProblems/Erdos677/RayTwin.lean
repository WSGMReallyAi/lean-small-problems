module

public import LeanSmallProblems.Erdos677.RayCover

/-!
# 在恢复缺额的循环配对中选择两处

事先任给非零循环位移。允许根据整排行积和列积选择配对时，某个循环配对里
同时有一对相隔该位移的行与列，两侧乘积都达到各自几何平均的平方。
-/

@[expose] public section
namespace Erdos677.RayTwin
open Finset RayCover

variable {k : ℕ} [NeZero k]

lemma peak (R : Fin k → ℕ) (hr : ∀ i, 0 < R i) (t : Fin k) :
    ∃ i, (∏ j, R j) ^ 2 ≤ (R i * R (i + t)) ^ k := by
  by_contra! h
  have hl : (∏ i, (R i * R (i + t)) ^ k) < ∏ _i : Fin k, (∏ j, R j) ^ 2 :=
    prod_lt_prod_of_nonempty₀ (fun i _ => pow_pos (Nat.mul_pos (hr _) (hr _)) _)
      (fun i _ => h i) univ_nonempty
  have he : (∏ i, R (i + t)) = ∏ i, R i := Equiv.prod_comp (Equiv.addRight t) R
  rw [prod_pow,prod_mul_distrib,he,prod_const,card_univ,Fintype.card_fin,sq] at hl
  exact lt_irrefl _ hl

theorem simultaneous (R S : Fin k → ℕ) (hr : ∀ i, 0 < R i) (hs : ∀ i, 0 < S i)
    (t : Fin k) (ht : t ≠ 0) :
    ∃ d i : Fin k, i ≠ i + t ∧
      (∏ j, R j) ^ 2 ≤ (R i * R (i + t)) ^ k ∧
      (∏ j, S j) ^ 2 ≤ (S ((cyclic d).2 i) * S ((cyclic d).2 (i + t))) ^ k := by
  obtain ⟨i,hi⟩ := peak R hr t
  obtain ⟨j,hj⟩ := peak S hs t
  refine ⟨j - i,i,fun h => ht (add_left_cancel ((add_zero i).trans h).symm),hi,?_⟩
  change _ ≤ (S (i + (j - i)) * S (i + t + (j - i))) ^ k
  rw [add_right_comm i t,add_comm i (j - i),sub_add_cancel]
  exact hj

/-- 用整数幂表达高度门槛。约束作用在两项的完整行积与完整列积上。 -/
theorem threshold (R S : Fin k → ℕ) (hr : ∀ i, 0 < R i) (hs : ∀ i, 0 < S i)
    (t : Fin k) (ht : t ≠ 0) {N : ℕ}
    (hR : N < (∏ j, R j) ^ 2) (hS : N < (∏ j, S j) ^ 2) :
    ∃ d i : Fin k, i ≠ i + t ∧ N < (R i * R (i + t)) ^ k ∧
      N < (S ((cyclic d).2 i) * S ((cyclic d).2 (i + t))) ^ k := by
  obtain ⟨d,i,h,ha,hb⟩ := simultaneous R S hr hs t ht
  exact ⟨d,i,h,hR.trans_le ha,hS.trans_le hb⟩

omit [NeZero k] in
/-- 相同的两个互素读数若乘积超过高度，候选起点在该高度内唯一。 -/
theorem unique {x y a b N : ℕ} (hc : a.Coprime b)
    (hx : x ^ k ≤ N) (hy : y ^ k ≤ N) (hab : N < (a * b) ^ k)
    (ha : x ≡ y [MOD a]) (hb : x ≡ y [MOD b]) : x = y := by
  have h₁ : x < a * b := lt_of_not_ge fun h =>
    (hx.trans_lt hab).not_ge (Nat.pow_le_pow_left h _)
  have h₂ : y < a * b := lt_of_not_ge fun h =>
    (hy.trans_lt hab).not_ge (Nat.pow_le_pow_left h _)
  exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨ha,hb⟩).eq_of_lt_of_lt h₁ h₂

end Erdos677.RayTwin
