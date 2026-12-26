module

public import LeanSmallProblems.Erdos677.PrecisionSaving
public import LeanSmallProblems.Erdos677.AdjustedGap

/-!
# 用较短平移区间的最小公倍数控制缺额差

以 k! 为公因子先控制两个方向的缺额。二次修正幂界进一步省下首项。
-/

@[expose] public section
namespace Erdos677.ThinSize
open PrecisionSaving Auxiliary
open Alignment.Sieve (gap)
open RatioGap (envelope envelope_four envelope_gap_double center floorSq floorSq_eq)
open scoped Nat

variable {m n k b : ℕ}

theorem factorial_max (hm : n ≤ m) :
    k ! * max (gap m n k) (gap n m k) ≤ prodI m k := by
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
  exact max_le (gap_factorial _ _ _) ((gap_factorial _ _ _).trans (prodI_mono hm _))

private lemma prod_bound (hk : 0 < k) (b : ℕ) :
    prodI b k ≤ (k-1)! * lcmInterval b k := by
  rw [← prod_Ioc_eq_prodI]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos _ _))
    (prod_dvd_factorial_mul_lcmInterval' hk b)

/-- 整个 k 项窗口可以从 m 或任意更大的起点开始。 -/
theorem strict_from (hk : 0 < k) (hm : n ≤ m) (hb : m ≤ b) :
    Nat.dist (gap m n k) (gap n m k) < lcmInterval b k := by
  have ht : Nat.dist (gap m n k) (gap n m k) < max (gap m n k) (gap n m k) := by
    have h₁ := gap_pos m n k
    have h₂ := gap_pos n m k
    unfold Nat.dist
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := k !)
  calc
    _ < _ := Nat.mul_lt_mul_of_pos_left ht (Nat.factorial_pos _)
    _ ≤ prodI m k := factorial_max hm
    _ ≤ prodI b k := prodI_mono hb k
    _ ≤ _ := (prod_bound hk b).trans (Nat.mul_le_mul_right _
      (Nat.factorial_le (Nat.sub_le _ _)))

theorem strict_shift (hk : 0 < k) (hm : n + k ≤ m) (b : ℕ) :
    Nat.dist (gap m n k) (gap n m k) < lcmInterval (m + (n+b) + 2) k :=
  strict_from hk (by omega) (by omega)

theorem strict (hk : 0 < k) (hm : n + k ≤ m) :
    Nat.dist (gap m n k) (gap n m k) < lcmInterval (m+n+2) k :=
  strict_shift hk hm 0

private lemma split (m r : ℕ) : prodI m (r+1) = (m+1) * prodI (m+1) r := by
  induction r with
  | zero => simp [prodI]
  | succ r ih =>
    rw [prodI, ih, show prodI (m+1) (r+1) = (m+1+r+1)*prodI (m+1) r from by rw [prodI],
      show m+(r+1)+1 = m+1+r+1 by omega,mul_left_comm]

/-- 用左中心的四次误差预算支付被删去的首项。 -/
theorem head_price (hk : 0 < k) (h : envelope m n k) :
    (m + 1) * (k - 1) ^ 3 < 2 * width n k := by
  have hx := envelope_four hk h
  have ha : 2 * (m+1) + (k-1) ≤ 4 * center n k := by unfold center at *; omega
  have hb : floorSq n k + (k-1)^2 = center n k ^ 2 :=
    Nat.sub_add_cancel (Nat.pow_le_pow_left (by unfold center; omega) _)
  have hc : 2 * (k-1) * center n k ≤ floorSq n k + 2 * (k-1)^2 := by
    nlinarith only [hb,sq_nonneg ((center n k : ℤ) - ↑(k-1 : ℕ))]
  have hd : 2 * floorSq n k * (k-1)^2 ≤ floorSq n k ^ 2 + (k-1)^4 := by
    nlinarith only [sq_nonneg ((floorSq n k : ℤ) - (↑(k-1 : ℕ))^2)]
  have hp : 0 < floorSq n k ^ 2 := by rw [floorSq_eq n hk]; positivity
  unfold width
  linarith only [Nat.mul_le_mul_right ((k-1)^3) ha,Nat.mul_le_mul_right ((k-1)^2) hc,hd,hp]

theorem strict_pred_from (hk : 2 ≤ k) (hm : n + k ≤ m) (h : envelope m n k) (hb : m < b) :
    Nat.dist (gap m n k) (gap n m k) < lcmInterval b (k - 1) := by
  let d := Nat.dist (gap m n k) (gap n m k)
  let u := max (gap m n k) (gap n m k)
  let M := lcmInterval b (k-1)
  have h₀ : 0 < k := by omega
  have ht : (k-1)+1 = k := by omega
  have ht' : (k-1-1)+1 = k-1 := by omega
  have hp : prodI m k ≤ (m+1) * ((k-1-1)! * M) := by
    calc
      _ = (m+1) * prodI (m+1) (k-1) := by rw [← split,ht]
      _ ≤ _ := Nat.mul_le_mul_left _ ((prodI_mono hb _).trans (prod_bound (by omega) b))
  have hf : k ! = k * (k-1) * (k-1-1)! := by
    have h₁ := Nat.factorial_succ (k-1)
    have h₂ := Nat.factorial_succ (k-1-1)
    rw [ht] at h₁
    rw [ht'] at h₂
    rw [h₁,h₂,mul_assoc]
  have hW : 2 * width n k * d ≤ k * (k-1)^4 * u := envelope_gap_double h₀ hm h
  have hQ : 0 < k * (k-1) * ((k-1-1)! * M) := by
    have : 0 < M := lcmInterval_pos _ _
    have : 0 < k-1 := by omega
    positivity
  apply Nat.lt_of_mul_lt_mul_left (a := k ! * (2 * width n k))
  calc
    _ = k ! * (2 * width n k * d) := by ring
    _ ≤ k ! * (k * (k-1)^4 * u) := Nat.mul_le_mul_left _ hW
    _ = k * (k-1)^4 * (k ! * u) := by ring
    _ ≤ k * (k-1)^4 * ((m+1) * ((k-1-1)! * M)) :=
      Nat.mul_le_mul_left _ ((factorial_max (by omega : n ≤ m)).trans hp)
    _ = (k * (k-1) * ((k-1-1)! * M)) * ((m+1) * (k-1)^3) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (head_price h₀ h) hQ
    _ = _ := by rw [hf]; unfold M; ring

theorem strict_pred (hk : 2 ≤ k) (hm : n + k ≤ m) (h : envelope m n k) (b : ℕ) :
    Nat.dist (gap m n k) (gap n m k) < lcmInterval (m + (n+b) + 2) (k - 1) :=
  strict_pred_from hk hm h (by omega)

end Erdos677.ThinSize
