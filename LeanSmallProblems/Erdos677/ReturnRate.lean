module

public import LeanSmallProblems.Erdos677.ReturnFirst
public import LeanSmallProblems.Erdos677.ShiftSharp

/-!
# 第一次不增长的尺度

在 x 与 x+d 间作比较。最大损耗比由长度和间距决定，且每个周期都取到。
本文件只用自然数乘法与幂比较，不用实根舍入。
-/

@[expose] public section
namespace Erdos677.ReturnRate
open Period ShiftRatio

variable {k d e x n p q : ℕ}

theorem bound (hk : 0 < k) (hd : 0 < d) (x : ℕ) :
    loss (x + d) k ≤ allowance k d * loss x k := by
  have hp := Nat.mul_pos (positive k d) (loss_pos x k)
  apply Nat.le_of_dvd hp
  rw [← Nat.factorization_prime_le_iff_dvd (loss_pos _ _).ne' hp.ne']
  intro l hl
  have hh := (le_abs_self _).trans (ShiftSharp.abs_bound hl hk hd x)
  rw [amount] at hh
  rw [Nat.factorization_mul (positive _ _).ne' (loss_pos _ _).ne',Finsupp.add_apply]
  omega

theorem peak (hk : 0 < k) (hd : 0 < d) (n : ℕ) :
    ∃ x, n ≤ x ∧ x < n + Nat.lcmUpto (k - 1) ∧
      loss (x + d) k = allowance k d * loss x k := by
  obtain ⟨a,ha,hf⟩ := ShiftSharp.sharp hk hd n
  let T := Nat.lcmUpto (k - 1)
  have he : n + (a-n)%T ≡ a [MOD T] := by
    simpa only [Nat.add_sub_of_le ha] using (Nat.mod_modEq (a-n) T).add_left n
  exact ⟨_,Nat.le_add_right n _,Nat.add_lt_add_left (Nat.mod_lt _ (Nat.lcmUpto_pos _)) _,
    by rw [periodic (k := k) (he.add_right d),periodic (k := k) he,hf]⟩

theorem periodic_max (hk : 0 < k) (hd : 0 < d) (he : 0 < e)
    (h : d ≡ e [MOD Nat.lcmUpto (k - 1)]) : allowance k d = allowance k e := by
  have one {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
      (hh : i ≡ j [MOD Nat.lcmUpto (k - 1)]) : allowance k i ≤ allowance k j := by
    obtain ⟨x,_,_,hx⟩ := peak hk hi 0
    rw [periodic (k := k) (hh.add_left x)] at hx
    exact Nat.le_of_mul_le_mul_right (hx.ge.trans (bound hk hj x)) (loss_pos x k)
  exact Nat.le_antisymm (one hd he h) (one he hd h.symm)

theorem rising_product (h : q * (x + k) ≤ p * d) :
    (p + q) ^ k * prodI x k ≤ p ^ k * prodI (x + d) k := by
  induction k with
  | zero => simp [prodI]
  | succ k ih =>
    have h₀ := ih ((Nat.mul_le_mul_left _ (by omega : x+k ≤ x+(k+1))).trans h)
    have h₁ : (p + q) * (x+k+1) ≤ p * (x+d+k+1) := by nlinarith only [h]
    rw [pow_succ',pow_succ',prodI,prodI,mul_mul_mul_comm,mul_mul_mul_comm p (p ^ k)]
    exact Nat.mul_le_mul h₁ h₀

theorem falling_product (hk : 0 < k) (h : p * d < q * (x + 1)) :
    p ^ k * prodI (x + d) k < (p + q) ^ k * prodI x k := by
  have h₀ (n : ℕ) : p * (x+d+n+1) < (p + q) * (x+n+1) := by
    nlinarith only [h,Nat.zero_le (q*n)]
  induction k, hk using Nat.le_induction with
  | base => simpa [prodI] using h₀ 0
  | succ k _ ih =>
    rw [pow_succ',pow_succ',prodI,prodI,mul_mul_mul_comm,mul_mul_mul_comm (p + q) ((p + q) ^ k)]
    exact Nat.mul_lt_mul_of_lt_of_lt (h₀ k) ih

theorem rise (hk : 0 < k) (hd : 0 < d) (h : q * (x + k) ≤ p * d)
    (hr : allowance k d * p ^ k < (p + q) ^ k) :
    lcmInterval x k < lcmInterval (x + d) k := by
  have hp : 0 < prodI x k := by
    rw [← recover]
    exact Nat.mul_pos (loss_pos _ _) (lcmInterval_pos _ _)
  have hi := (Nat.mul_lt_mul_of_pos_right hr hp).trans_le (rising_product h)
  rw [mul_comm (allowance k d),mul_assoc] at hi
  have ht := lt_of_mul_lt_mul_left' hi
  rw [← recover,← recover,← mul_assoc] at ht
  exact lt_of_not_ge fun hx => ht.not_ge (Nat.mul_le_mul (bound hk hd x) hx)

theorem fall (hk : 0 < k) (h : p * d < q * (x + 1))
    (hr : (p + q) ^ k ≤ allowance k d * p ^ k)
    (he : loss (x + d) k = allowance k d * loss x k) :
    lcmInterval (x + d) k < lcmInterval x k := by
  have hi := (falling_product hk h).trans_le (Nat.mul_le_mul_right _ hr)
  rw [mul_comm (allowance k d),mul_assoc] at hi
  have ht := lt_of_mul_lt_mul_left' hi
  rw [← recover,← recover,he,← mul_assoc (allowance k d)] at ht
  exact lt_of_not_ge fun hx => ht.not_ge (Nat.mul_le_mul_left _ hx)

/-- 越过分界线后任取一个周期，都有严格下降的位置。 -/
theorem next_drop (hk : 0 < k) (hd : 0 < d) (h : p * d < q * (n + 1))
    (hr : (p + q) ^ k ≤ allowance k d * p ^ k) :
    ∃ x, n ≤ x ∧ x < n + Nat.lcmUpto (k - 1) ∧ lcmInterval (x + d) k < lcmInterval x k := by
  obtain ⟨x,hx,hu,he⟩ := peak hk hd n
  exact ⟨x,hx,hu,fall hk (h.trans_le (Nat.mul_le_mul_left _ (by omega))) hr he⟩

/-- 对原起点和待查范围均长于一个周期的情形，下降发生在预算之内。 -/
theorem within (hk : 0 < k) (hd : 0 < d) (hq : 0 < q)
    (hx : Nat.lcmUpto (k - 1) ≤ x)
    (hw : q * Nat.lcmUpto (k - 1) ≤ p * d)
    (hr : (p + q) ^ k ≤ allowance k d * p ^ k) :
    ∃ t, q * t ≤ p * d ∧ lcmInterval (x + d + t) k < lcmInterval (x + t) k := by
  let T := Nat.lcmUpto (k - 1)
  let w := p*d/q
  have hl : T ≤ w := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hw)
  let n := x + w - T
  have ht : w ≤ n := by change T ≤ x at hx; unfold n; omega
  have he : p*d < q*(n+1) := by
    rw [mul_comm q]
    exact (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_of_le ht)
  obtain ⟨y,hy,hu,hv⟩ := next_drop hk hd he hr
  change y < n + T at hu
  have hm : x ≤ y := by unfold n at hy; omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨t,?_,by rwa [add_right_comm x d t]⟩
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hq).mp (show t ≤ w by unfold n at hu; omega)

end Erdos677.ReturnRate
