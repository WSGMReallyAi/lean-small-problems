module

public import LeanSmallProblems.Erdos677.Period

/-!
# Erdős 677 的两项递推状态

在一个方向上保存任意相邻两项即可确定公共系数。使用周期系数时，
任一方向的终值都能判定原等式。
-/

@[expose] public section
namespace Erdos677.State
open Recurrence Period

private lemma nonzero {k : ℕ} {d x : ℤ} (hd : (k : ℤ) ≤ d) (hx : 0 < x)
    {j : ℕ} (hj : j ≤ k) : f (k : ℤ) (-d) x j ≠ 0 := by
  have h : 0 < (-1 : ℤ) ^ j * f (k : ℤ) (-d) x j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [f]
    | one =>
      simp only [f,pow_one,neg_one_mul]
      have := mul_nonneg (Nat.cast_nonneg (α := ℤ) k) (show 0 ≤ d by omega)
      linarith
    | more j h₁ h₂ =>
      have hw : 0 < ((k : ℤ) ^ 2 - ((j : ℤ) + 1) ^ 2) * (d ^ 2 - ((j : ℤ) + 1) ^ 2) := by
        rw [sq_sub_sq,sq_sub_sq]
        exact mul_pos (mul_pos (by omega) (by omega)) (mul_pos (by omega) (by omega))
      have hc : 0 < (2 * (j : ℤ) + 3) * x := mul_pos (by omega) hx
      convert add_pos (mul_pos hw (h₁ (by omega))) (mul_pos hc (h₂ (by omega))) using 1
      rw [f,pow_succ,pow_succ]
      ring
  exact right_ne_zero_of_mul h.ne'

/-- 递推在 k 以前无信息损失。 -/
theorem pair_injective {k j : ℕ} {d x A B C D : ℤ} (hk : 0 < k) (hd : (k : ℤ) ≤ d)
    (hj : j < k)
    (h₁ : err (k : ℤ) d x A B j = err (k : ℤ) d x C D j)
    (h₂ : err (k : ℤ) d x A B (j + 1) = err (k : ℤ) d x C D (j + 1)) :
    A = C ∧ B = D := by
  induction j with
  | zero =>
    simp only [err,f,mul_one] at h₁ h₂
    have h : (2 : ℤ) * k * d * (A - C) = 0 := by
      linear_combination h₂ - ((k : ℤ) * d - x) * h₁
    have hn : 2 * (k : ℤ) * d ≠ 0 := by
      have : 0 < d := by omega
      positivity
    have := (mul_eq_zero.mp h).resolve_left hn
    omega
  | succ j ih =>
    rw [step,step,h₁] at h₂
    have hw : 0 < ((k : ℤ) ^ 2 - ((j : ℤ) + 1) ^ 2) * (d ^ 2 - ((j : ℤ) + 1) ^ 2) := by
      rw [sq_sub_sq,sq_sub_sq]
      exact mul_pos (mul_pos (by omega) (by omega)) (mul_pos (by omega) (by omega))
    exact ih (by omega) (mul_left_cancel₀ hw.ne' (sub_left_inj.mp h₂)) h₁

/-- 两个方向只在中心、间距与奇偶符号上有区别。 -/
def value (rev : Bool) (m n k A B j : ℕ) : ℤ :=
  if rev then Reflect.F m n k A B j else E m n k A B j

private lemma prod_pos (a k : ℕ) : 0 < (prodI a k : ℤ) := by
  rw [← prod_Ioc_eq_prodI]
  exact_mod_cast prod_Ioc_pos a k

private theorem test {a b P Q v w : ℤ} (hp : P ≠ 0) (hw : w ≠ 0)
    (hh : P * v - Q * w = 0) : b * v - a * w = 0 ↔ P * a = Q * b := by
  have h : P * (b * v - a * w) = w * (Q * b - P * a) := by linear_combination b * hh
  rw [← mul_eq_zero_iff_left hp,h,mul_eq_zero_iff_left hw,sub_eq_zero,eq_comm]

theorem terminal_iff {m n k A B : ℕ} (hm : n + k < m) (rev : Bool) :
    value rev m n k A B k = 0 ↔ prodI m k * A = prodI n k * B := by
  have hp := (prod_pos m k).ne'
  have he : prodI m k * prodI n k = prodI n k * prodI m k := mul_comm _ _
  have hd : (k : ℤ) ≤ (m : ℤ) - n := by omega
  have hx : (k : ℤ) < center m n k := by unfold center; omega
  cases rev with
  | false =>
    have h := last_zero he
    unfold E err at h
    have hn := nonzero hd (by omega : 0 < center m n k) (le_refl k)
    simpa only [value,Bool.false_eq_true,ite_false,E,err,Int.natCast_inj,← Nat.cast_mul]
      using (test (a := (A : ℤ)) (b := (B : ℤ)) hp hn h)
  | true =>
    have h := Reflect.last_zero hm he
    unfold Reflect.F err at h
    rw [mul_assoc ((-1 : ℤ) ^ k),mul_left_comm ((-1 : ℤ) ^ k)] at h
    have hn := nonzero hx.le (by omega : 0 < (m : ℤ) - n) (le_refl k)
    have hw := mul_ne_zero (show (-1 : ℤ) ^ k ≠ 0 by simp) hn
    simp only [value,ite_true,Reflect.F,err,mul_assoc ((-1 : ℤ) ^ k),
      mul_left_comm ((-1 : ℤ) ^ k)]
    rw [test hp hw h]
    norm_cast

/-- 周期损耗把任一终值条件变成原题的充要条件。 -/
theorem collision_iff {m n k : ℕ} (hm : n + k < m) (rev : Bool) :
    lcmInterval m k = lcmInterval n k ↔
      value rev m n k (coef n m k) (coef m n k) k = 0 :=
  (exact_ratio m n k).trans (terminal_iff hm rev).symm

/-- 对任意步同时确定两列。 -/
theorem recover_pair {m n k j A B C D : ℕ} (hm : n + k ≤ m) (hj : j < k) (rev : Bool)
    (h₁ : value rev m n k A B j = value rev m n k C D j)
    (h₂ : value rev m n k A B (j + 1) = value rev m n k C D (j + 1)) :
    A = C ∧ B = D := by
  cases rev with
  | false =>
    simp only [value,Bool.false_eq_true,ite_false,E] at h₁ h₂
    exact_mod_cast pair_injective (by omega) (by omega) hj h₁ h₂
  | true =>
    simp only [value,ite_true,Reflect.F] at h₁ h₂
    obtain ⟨ha,hb⟩ := pair_injective (by omega) (by unfold center; omega) hj h₁ h₂
    exact_mod_cast And.intro (mul_left_cancel₀ (by simp) ha) hb

/-- 任何能整除首项的正因子都可保留在高度界中。 -/
theorem height_factor {m n k d X r : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hk : 0 < k) (hd : k ≤ d) (he : lcmInterval m k = lcmInterval n k)
    (hr : r ∣ coef m n k - coef n m k) :
    r ^ 2 * X ^ 2 ≤ (r ^ 2 + 4 * budget k d X) * (k * d) ^ 2 := by
  let A := coef n m k
  let B := coef m n k
  have hab : A < B := strict hk (by omega) he
  have hw : A * B ≤ budget k d X :=
    Nat.le_of_dvd (budget_pos _ _ _) (squeeze hm hx (by omega) hk)
  have ha := (exact_ratio m n k).mp he
  have h₁ : 0 ≤ E m n k A B 1 := by
    by_cases h : k = 1
    · rw [← h]; exact (last_zero ha).ge
    exact (positive (by omega) hab ha (by omega : 1 < k)).le
  have hb : (B - A) * X ≤ (B + A) * (k * d) := by
    zify [hab.le]
    simp only [E,err,f,center] at h₁
    rw [show (d : ℤ) = (m : ℤ) - n by omega,show (X : ℤ) = m + (n : ℤ) + k + 1 by omega]
    linear_combination h₁
  have hid : (B + A) ^ 2 = (B - A) ^ 2 + 4 * (A * B) := by zify [hab.le]; ring
  have hs := Nat.pow_le_pow_left hb 2
  rw [mul_pow,mul_pow,hid,add_mul] at hs
  have hr' : r ≤ B - A := Nat.le_of_dvd (by omega) hr
  rcases le_total X (k * d) with h | h
  · exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left h _)
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hr' 2) (le_refl (X ^ 2 - (k * d) ^ 2))
  rw [Nat.mul_sub,Nat.mul_sub] at hh
  have hu := Nat.mul_le_mul_right ((k * d) ^ 2) (Nat.mul_le_mul_left 4 hw)
  rw [add_mul]
  omega

theorem height {m n k d X : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hk : 0 < k) (hd : k ≤ d) (he : lcmInterval m k = lcmInterval n k) :
    X ^ 2 ≤ (1 + 4 * budget k d X) * (k * d) ^ 2 := by
  simpa only [one_pow,one_mul] using height_factor hm hx hk hd he (one_dvd _)

end Erdos677.State
