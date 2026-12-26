module

public import LeanSmallProblems.Erdos677.RatioGap

/-!
# 周期类内的间距

同一系数比下，两组碰撞的中心分数行列式有严格上界。起点分别同余时
行列式带有相应的整数因子，因而两组起点在任意高度都必须相隔足够远。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period

variable {m n m' n' k q : ℕ}

theorem cross_of_ratio (he : lcmInterval m k = lcmInterval n k)
    (he' : lcmInterval m' k = lcmInterval n' k)
    (hr : coef m n k * coef n' m' k = coef m' n' k * coef n m k) :
    prodI m k * prodI n' k = prodI m' k * prodI n k := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (coef_pos n m k) (coef_pos n' m' k))
  calc
    _ = (prodI m k * coef n m k) * (prodI n' k * coef n' m' k) := by ring
    _ = prodI n k * prodI n' k * (coef m n k * coef n' m' k) := by
      rw [(exact_ratio _ _ _).mp he]; ring
    _ = (prodI m' k * coef n' m' k) * (prodI n k * coef n m k) := by
      rw [hr,(exact_ratio _ _ _).mp he']; ring
    _ = _ := by ring

/-- 任何给定的行列式整除量，都能直接转为高度比的下界。 -/
theorem separation (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (he : prodI m k * prodI n' k = prodI m' k * prodI n k)
    (hq : q ∣ center m' k * center n k - center m k * center n' k) :
    q * (n + 1) < center n' k * (k - 1) ^ 2 := by
  obtain ⟨hs,hb⟩ := strong_gap hk hm hm' hn he
  have hq' := Nat.le_of_dvd (Nat.sub_pos_of_lt hs) hq
  have hc := center_le_four (by omega) hm hd
  have hl : 2 * (n+1) * center n k ≤ center n k ^ 2 - (k-1)^2 := by
    have ht : k - 1 + 1 = k := by omega
    apply Nat.le_sub_of_add_le
    unfold center
    nlinarith only [congrArg (· ^ 2) ht, ht, Nat.zero_le ((k-1) * n),
      congrArg (· * n) ht]
  apply Nat.lt_of_mul_lt_mul_left (a := 4 * center n k)
  calc
    _ = 2 * q * (2*(n+1)*center n k) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq') hl
    _ < _ := hb
    _ ≤ 4 * center n k * center n' k * (k-1)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by ring

/-- 中心分数行列式含有两组中心各自的公因子之积。 -/
theorem centers_gap (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (he : lcmInterval m k = lcmInterval n k) (he' : lcmInterval m' k = lcmInterval n' k)
    (hr : coef m n k * coef n' m' k = coef m' n' k * coef n m k) :
    (center m k).gcd (center n k) * (center m' k).gcd (center n' k) * (n + 1) <
      center n' k * (k - 1) ^ 2 := by
  apply separation hk hm hm' hn he.dvd (cross_of_ratio he he' hr)
  apply Nat.dvd_sub
  · rw [mul_comm (center m' k)]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem residue_gap (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (he : lcmInterval m k = lcmInterval n k) (he' : lcmInterval m' k = lcmInterval n' k)
    (hr : coef m n k * coef n' m' k = coef m' n' k * coef n m k)
    (hmq : m ≡ m' [MOD q]) (hnq : n ≡ n' [MOD q]) :
    2 * q * (n + 1) < center n' k * (k - 1) ^ 2 := by
  have hp := cross_of_ratio he he' hr
  apply separation hk hm hm' hn he.dvd hp
  apply (Nat.modEq_iff_dvd' (strict hk hm hm' hn hp).le).mp
  exact (((hmq.mul_left' 2).add_right k).add_right 1).mul
    (((hnq.symm.mul_left' 2).add_right k).add_right 1)

/-- 任意周期和任意高度。 -/
theorem period_gap (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (he : lcmInterval m k = lcmInterval n k) (he' : lcmInterval m' k = lcmInterval n' k)
    (hq : 0 < q) (hp : Nat.lcmUpto k ∣ k.lcm q)
    (hmq : m ≡ m' [MOD q]) (hnq : n ≡ n' [MOD q]) :
    2 * q * (n + 1) < center n' k * (k - 1) ^ 2 := by
  have per := (exact_period (by omega : 0 < k) hq).mpr hp
  have aux (x y : ℕ) (hx : x ≡ y [MOD q]) : loss x k = loss y k := by
    have step (a r : ℕ) : loss (a + r*q) k = loss a k := by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.succ_mul,← add_assoc,per,ih]
    have h (a : ℕ) : loss a k = loss (a % q) k := by
      have ht := step (a%q) (a/q)
      rwa [mul_comm (a/q),Nat.mod_add_div] at ht
    rw [h x,h y,show x % q = y % q from hx]
  apply residue_gap hk hm hm' hn he he' _ hmq hnq
  simp only [coef,aux m m' hmq,aux n n' hnq]

theorem exponential_gap (hk : 7 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (he : lcmInterval m k = lcmInterval n k) (he' : lcmInterval m' k = lcmInterval n' k)
    (hmq : m ≡ m' [MOD Nat.lcmUpto k]) (hnq : n ≡ n' [MOD Nat.lcmUpto k]) :
    2 ^ k * (n + 1) < (n' + k) * (k - 1) ^ 2 := by
  have hg := period_gap (by omega) hm hm' hn he he' (Nat.lcmUpto_pos _)
    (Nat.dvd_lcm_right _ _) hmq hnq
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  rw [← mul_assoc,← mul_assoc]
  exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Chebyshev.two_pow_le_lcmUpto hk))).trans_lt
    hg).trans_le (Nat.mul_le_mul_right _ (by unfold center; omega))

end Erdos677.RatioGap
