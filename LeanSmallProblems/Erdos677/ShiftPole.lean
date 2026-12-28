module

public import LeanSmallProblems.Erdos677.ShiftRatio

/-!
# 间距至少两倍长度时，实根不在极点块或零点块内部

先在整个实区间 [-k,-1] 上证明乘积的绝对值至多 (k-1)!，
再与中央二项式系数的下界比较。通过反射同时处理零点块。
-/

@[expose] public section
namespace Erdos677.ShiftPole
open Period
noncomputable section

variable {k n d : ℕ} {x y : ℝ}

def P (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (x + k + 1) * P x k

theorem first (x : ℝ) (k : ℕ) : P x (k + 1) = (x + 1) * P (x + 1) k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P,ih,P]
    push_cast
    ring

theorem reflect (x : ℝ) (k : ℕ) : |P (-x - k - 1) k| = |P x k| := by
  induction k generalizing x with
  | zero => simp [P]
  | succ k ih =>
    rw [P,first x k,abs_mul,abs_mul]
    push_cast
    rw [show -x - (↑k + 1) - 1 + ↑k + 1 = -(x + 1) by ring,
      show -x - (↑k + 1) - 1 = -(x + 1) - ↑k - 1 by ring,abs_neg,ih]

theorem inside (hk : 2 ≤ k) (hl : -(k : ℝ) ≤ x) (hr : x ≤ -1) :
    |P x k| ≤ ((k - 1).factorial : ℝ) := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    norm_num [P] at *
    simpa using mul_le_mul (abs_le.mpr (by constructor <;> linarith : -1 ≤ x + 1 + 1 ∧
      x + 1 + 1 ≤ 1)) (abs_le.mpr (by constructor <;> linarith : -1 ≤ x + 1 ∧ x + 1 ≤ 1))
      (abs_nonneg _) (by norm_num)
  | succ k hk ih =>
    push_cast at hl
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have he : (((k + 1 - 1).factorial : ℕ) : ℝ) = k * ((k - 1).factorial : ℝ) := by
      have ht : k.factorial = k * (k - 1).factorial := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using Nat.factorial_succ (k - 1)
      rw [Nat.add_sub_cancel,ht,Nat.cast_mul]
    rw [he]
    rcases le_total (-(k : ℝ)) x with h|h
    · rw [P,abs_mul]
      exact mul_le_mul (abs_le.mpr (by constructor <;> linarith)) (ih h hr) (abs_nonneg _)
        (by positivity)
    rw [first,abs_mul]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith))
      (ih (by linarith) (by linarith)) (abs_nonneg _) (by positivity)

theorem outside (h : (n : ℝ) ≤ y) (k : ℕ) : (prodI n k : ℝ) ≤ |P y k| := by
  induction k with
  | zero => simp [prodI,P]
  | succ k ih =>
    rw [prodI,Nat.cast_mul,P,abs_mul]
    refine mul_le_mul ?_ ih (by positivity) (abs_nonneg _)
    push_cast
    exact le_trans (by linarith) (le_abs_self _)

theorem lower (hk : 4 ≤ k) : 4 ^ k * (k - 1).factorial < prodI k k := by
  have hf : k.factorial = k * (k - 1).factorial := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using Nat.factorial_succ (k - 1)
  rw [prodI_eq_factorial_mul_choose,hf,mul_right_comm k,← two_mul]
  exact Nat.mul_lt_mul_of_pos_right (Nat.four_pow_lt_mul_centralBinom k hk)
    (Nat.factorial_pos _)

theorem band (hk : 4 ≤ k) (hd : 2 * k ≤ d) (hl : -(k : ℝ) ≤ x) (hr : x ≤ -1) :
    4 ^ k * |P x k| < |P (x + d) k| := by
  have hd' : 2 * (k : ℝ) ≤ d := by exact_mod_cast hd
  apply lt_of_lt_of_le _ (outside (n := k) (by linarith) k)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (inside (by omega) hl hr) (by positivity))
  exact_mod_cast lower hk

theorem reverse (hk : 4 ≤ k) (hd : 2 * k ≤ d)
    (hl : -(k : ℝ) ≤ x + d) (hr : x + d ≤ -1) :
    4 ^ k * |P (x + d) k| < |P x k| := by
  have ht := band (x := -(x + d) - k - 1) hk hd (by linarith) (by linarith)
  rwa [reflect,show -(x + d) - k - 1 + d = -x - k - 1 by ring,reflect] at ht

theorem exclude (hk : 4 ≤ k) (hd : 2 * k ≤ d) (n : ℕ)
    (ht : (-(k : ℝ) ≤ x ∧ x ≤ -1) ∨ (-(k : ℝ) ≤ x + d ∧ x + d ≤ -1)) :
    (coef n (n + d) k : ℝ) * P (x + d) k ≠ (coef (n + d) n k : ℝ) * P x k := by
  intro he
  have hp : (1 : ℝ) ≤ coef n (n + d) k := by exact_mod_cast coef_pos _ _ _
  have hq : (1 : ℝ) ≤ coef (n + d) n k := by exact_mod_cast coef_pos _ _ _
  have hh : (coef n (n + d) k : ℝ) * coef (n + d) n k ≤ 4 ^ k := by
    have hb := Nat.le_of_dvd (ShiftRatio.positive k d)
      (ShiftRatio.squeeze n k (by omega : 0 < d) (by omega))
    exact_mod_cast hb.trans ((Nat.div_le_self _ _).trans (lcmUpto_le_four_pow k))
  have hv := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < (coef n (n + d) k : ℝ) by linarith),
    abs_of_pos (show 0 < (coef (n + d) n k : ℝ) by linarith)] at hv
  rcases ht with ⟨hl,hr⟩|⟨hl,hr⟩
  · have h₁ := le_trans (le_mul_of_one_le_left (by linarith) hp) hh
    linarith only [hv,band hk hd hl hr,mul_le_mul_of_nonneg_right h₁ (abs_nonneg (P x k)),
      le_mul_of_one_le_left (abs_nonneg (P (x + d) k)) hp]
  · have h₁ := le_trans (le_mul_of_one_le_right (by linarith) hq) hh
    linarith only [hv,reverse hk hd hl hr,
      mul_le_mul_of_nonneg_right h₁ (abs_nonneg (P (x + d) k)),
      le_mul_of_one_le_left (abs_nonneg (P x k)) hq]

end
end Erdos677.ShiftPole
