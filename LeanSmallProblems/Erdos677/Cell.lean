module

public import LeanSmallProblems.Erdos677.Failure
public import LeanSmallProblems.Erdos677.Gcd

/-!
# Erdős 677 不依赖全表下界的单格检验

当行列索引奇偶相反时，带符号的差成为两个正数的和。保留格子归一化所除的因子。
-/

@[expose] public section
namespace Erdos677.Signal
open Finset Packets Readout Period

/-- 即使两区间不相交，也不能无条件要求每行有失败格。 -/
theorem left_zero {m k i j : ℕ} (hj : j ∈ Ioc 0 k) : passes m 0 k i j := by
  obtain ⟨hj,hk⟩ := mem_Ioc.mp hj
  have hd : cell m 0 (i,j) ∣ Nat.lcmUpto k := by
    apply (Nat.gcd_dvd_right _ _).trans
    simpa using Erdos677.Cross.upto hj hk
  have hp : 0 < cell m 0 (i,j) := Nat.gcd_pos_of_pos_right _ (by simpa)
  unfold passes packet
  rw [Nat.gcd_eq_left hd,Nat.div_self hp,Nat.cast_one]
  exact Int.modEq_one

/-- 每个通过的格子给出整除式。保留原始公因数和约去小素数幂后的模数。 -/
theorem cell_dvd_difference {m n k i j : ℕ} (h : passes m n k i j) :
    (cell m n (i,j) : ℤ) * packet m n k (i,j) ∣
      (coef m n k : ℤ) * (Overlap.coeff k (i - 1) * ↑(n + j)) -
      (coef n m k : ℤ) * (Overlap.coeff k (j - 1) * ↑(m + i)) := by
  let R := raw m n k (i,j)
  let P := point m n k (i,j)
  let r : ℤ := R.1.gcd R.2
  have hr : (cell m n (i,j) : ℤ) ∣ r := by
    apply Int.dvd_coe_gcd
    · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _
    · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _
  have ha : r * P.1 = R.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have hb : r * P.2 = R.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hd := mul_dvd_mul hr (Int.ModEq.dvd h)
  change _ ∣ r * ((coef m n k : ℤ) * P.2 - (coef n m k : ℤ) * P.1) at hd
  rw [mul_sub,mul_left_comm r _ P.2,mul_left_comm r _ P.1,ha,hb] at hd
  exact hd

/-- 异奇偶格子的正整数整除条件。无需任何高度或全表假设。 -/
theorem odd_dvd {m n k i j : ℕ} (ho : Odd ((i - 1) + (j - 1))) (h : passes m n k i j) :
    cell m n (i,j) * packet m n k (i,j) ∣
      coef m n k * (k - 1).choose (i - 1) * (n + j) +
      coef n m k * (k - 1).choose (j - 1) * (m + i) := by
  have e : (-1 : ℤ) ^ (i - 1) * (-1 : ℤ) ^ (j - 1) = -1 := by
    rw [← pow_add,ho.neg_one_pow]
  have f : (-1 : ℤ) ^ (i - 1) * (-1 : ℤ) ^ (i - 1) = 1 := by rw [← mul_pow]; simp
  have hd := dvd_mul_of_dvd_left (cell_dvd_difference h) ((-1 : ℤ) ^ (i - 1))
  unfold Overlap.coeff at hd
  apply Int.natCast_dvd_natCast.mp
  push_cast at hd ⊢
  convert hd using 1
  linear_combination
    - (coef m n k : ℤ) * (k - 1).choose (i - 1) * ((n : ℤ) + j) * f +
      (coef n m k : ℤ) * (k - 1).choose (j - 1) * ((m : ℤ) + i) * e

/-- 由公因数的大小直接定位一个失败格。 -/
theorem odd_miss {m n k i j g : ℕ} (hm : n + k ≤ m)
    (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) (ho : Odd ((i - 1) + (j - 1)))
    (hx : g ∣ m + i) (hy : g ∣ n + j)
    (hg : (Nat.lcmUpto k) ^ 3 * (m + i + (n + j)) < g ^ 2) :
    ¬ passes m n k i j := by
  intro h
  obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
  obtain ⟨hj,hj'⟩ := mem_Ioc.mp hj
  let L := Nat.lcmUpto k
  have hab : coef n m k * coef m n k ∣ L := by
    apply (squeeze (show m = n + (m - n) by omega) rfl (by omega) (by omega : 0 < k)).trans
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have ha := Nat.le_of_dvd (Nat.lcmUpto_pos k) ((dvd_mul_right _ _).trans hab)
  have hb := Nat.le_of_dvd (Nat.lcmUpto_pos k) ((dvd_mul_left _ _).trans hab)
  have bi := Nat.le_of_dvd (Nat.lcmUpto_pos k)
    (Erdos677.Cross.coeff_dvd (show i - 1 ≤ k - 1 by omega))
  have bj := Nat.le_of_dvd (Nat.lcmUpto_pos k)
    (Erdos677.Cross.coeff_dvd (show j - 1 ≤ k - 1 by omega))
  have hd : g ∣ cell m n (i,j) := Nat.dvd_gcd hx hy
  have hn := Nat.mul_dvd_mul hd (hd.trans (cell_dvd m n k (i,j)))
  rw [mul_left_comm] at hn
  have ht := hn.trans (Nat.mul_dvd_mul_left L (odd_dvd ho h))
  have hp := coef_pos m n k
  have hq := Nat.choose_pos (show i - 1 ≤ k - 1 by omega)
  apply hg.not_ge
  rw [sq]
  refine (Nat.le_of_dvd (by unfold L; have := Nat.lcmUpto_pos k; positivity) ht).trans ?_
  calc
    _ ≤ L * (L * L * (n + j) + L * L * (m + i)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb bi))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha bj)))
    _ = _ := by unfold L; ring

/-- 任意指定一行，在任意高处都能构造不相交区间使这一行至少一格失败。 -/
theorem arbitrarily_high {k i : ℕ} (hk : 2 ≤ k) (hi : i ∈ Ioc 0 k) (N : ℕ) :
    ∃ m n : ℕ, N ≤ n ∧ n + k ≤ m ∧ ∃ j ∈ Ioc 0 k, ¬ passes m n k i j := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
  obtain ⟨j,hj,ho⟩ : ∃ j ∈ Ioc 0 k, Odd ((i - 1) + (j - 1)) := by
    by_cases h : i = k
    · exact ⟨i - 1,mem_Ioc.mpr (by omega),i - 2,by omega⟩
    · exact ⟨i + 1,mem_Ioc.mpr (by omega),i - 1,by omega⟩
  have hj' := mem_Ioc.mp hj
  let g := N + 2 * k + 3 * (Nat.lcmUpto k) ^ 3 + 1
  have hg : 3 * (Nat.lcmUpto k) ^ 3 < g := by unfold g; omega
  have hn : N + 2 * k ≤ g := by unfold g; omega
  have hx : 2 * g - i + i = 2 * g := by omega
  have hy : g - j + j = g := by omega
  refine ⟨2 * g - i,g - j,by omega,by omega,j,hj,odd_miss (g := g) (by omega) hi hj ho
    (by rw [hx]; exact dvd_mul_left _ _) (by rw [hy]) ?_⟩
  rw [hx,hy,show (Nat.lcmUpto k) ^ 3 * (2 * g + g) = 3 * (Nat.lcmUpto k) ^ 3 * g by ring,sq]
  exact Nat.mul_lt_mul_of_pos_right hg (by omega)

end Erdos677.Signal
