module

public import LeanSmallProblems.Erdos677.UniversalProbe
public import LeanSmallProblems.Erdos677.WindowCover

/-!
# 中心二次修正后的四层精度节省

保留随 k 变化的阶乘和误差预算，供更强的取值范围复用。
-/

@[expose] public section
namespace Erdos677.PrecisionSaving
open RatioGap Alignment.Sieve Auxiliary
open scoped Nat

variable {m n k : ℕ}

theorem gap_factorial (m n k : ℕ) : k ! * gap m n k ≤ prodI m k := by
  have hp : 0 < common m n k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  have hd : Nat.lcmUpto k ∣ common m n k :=
    Nat.dvd_gcd (Signal.base_dvd _ _) (Signal.base_dvd _ _)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = k ! * lcmInterval m k := by rw [mul_left_comm,gap_recover]
    _ ≤ Nat.lcmUpto k * prodI m k := by
      rw [prodI_eq_factorial_mul_choose,mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd
        (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) (interval_dvd m k))
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_of_dvd hp hd)

theorem factorial_budget (hk : 10 ≤ k) : 50 * k * (k - 1)^4 ≤ k ! := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have h₁ : 16 * k^4 ≤ 81 * (k-1)^4 := by
      simpa only [mul_pow, show 2^4 = (16:ℕ) by norm_num, show 3^4 = (81:ℕ) by norm_num]
        using Nat.pow_le_pow_left (show 2*k ≤ 3*(k-1) by omega) 4
    have h₂ : k^4 ≤ k * (k-1)^4 := by
      linarith only [h₁,Nat.mul_le_mul_right ((k-1)^4) hk,Nat.zero_le ((k-1)^4)]
    rw [Nat.factorial_succ,Nat.add_sub_cancel]
    calc
      _ ≤ 50 * (k+1) * (k * (k-1)^4) := Nat.mul_le_mul_left _ h₂
      _ = (k+1) * (50*k*(k-1)^4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih

def width (n k : ℕ) := 4 * floorSq n k ^ 2 + (k - 1) ^ 4

theorem width_bound (hk : 0 < k) (h : envelope m n k) :
    (m+n+k+1)^4 ≤ 50 * width n k := by
  have hc := envelope_four hk h
  have hd : 2 * (m+n+k+1) ≤ 5 * center n k := by unfold center at *; omega
  have ht : floorSq n k + (k-1)^2 = center n k ^ 2 :=
    Nat.sub_add_cancel (Nat.pow_le_pow_left (by unfold center; omega) _)
  have hl : 4 * center n k ^ 4 ≤ 5 * width n k := by
    unfold width
    nlinarith only [congrArg (· ^ 2) ht,
      sq_nonneg ((4 : ℤ) * floorSq n k - ((↑(k-1 : ℕ) : ℤ))^2)]
  have hu : 16 * (m+n+k+1)^4 ≤ 625 * center n k ^ 4 := by
    simpa only [mul_pow, show 2^4 = (16:ℕ) by norm_num, show 5^4 = (625:ℕ) by norm_num]
      using Nat.pow_le_pow_left hd 4
  omega

theorem saving (hk : 10 ≤ k) (hm : n + k ≤ m) (h : envelope m n k)
    (he : width n k * Nat.dist (gap m n k) (gap n m k) ≤
      k * (k - 1) ^ 4 * max (gap m n k) (gap n m k)) :
    Nat.dist (gap m n k) (gap n m k) < (m+n+k+1)^(k-4) := by
  let X := m+n+k+1
  let W := max (gap m n k) (gap n m k)
  have hu : k ! * W < X ^ k := by
    unfold W
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
    apply max_lt
    · exact ((gap_factorial m n k).trans (prodI_le_pow _ _)).trans_lt
        (Nat.pow_lt_pow_left (by unfold X; omega) (by omega))
    · exact ((gap_factorial n m k).trans (prodI_le_pow _ _)).trans_lt
        (Nat.pow_lt_pow_left (by unfold X; omega) (by omega))
  have hp : 0 < X := by unfold X; omega
  apply Nat.lt_of_mul_lt_mul_left (a := X^4)
  calc
    _ ≤ 50 * width n k * Nat.dist (gap m n k) (gap n m k) :=
      Nat.mul_le_mul_right _ (width_bound (by omega) h)
    _ ≤ 50 * (k * (k-1)^4 * W) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ he
    _ = (50*k*(k-1)^4) * W := by ring
    _ ≤ k ! * W := Nat.mul_le_mul_right _ (factorial_budget hk)
    _ < X^k := hu
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : 4 ≤ k)]

end Erdos677.PrecisionSaving
