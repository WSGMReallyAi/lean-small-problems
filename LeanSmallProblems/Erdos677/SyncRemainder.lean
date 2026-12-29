module

public import LeanSmallProblems.Erdos677.SyncFactors
public import LeanSmallProblems.Erdos677.QuotientTwo

/-!
# 仅凭总积比恢复每个位置的整除和任意两位置的分母

不要求两份最小公倍数相等，也不要求等差排列。
-/

@[expose] public section
namespace Erdos677.SyncRemainder
open Finset SyncFactors QuotientSquare

def low (Z : ℕ → ℕ) (d i : ℕ) := Z i / (Z i).gcd d
def high (Z : ℕ → ℕ) (d i : ℕ) := low Z d i + diff Z d i

def ratio (S : Finset ℕ) (Z : ℕ → ℕ) (d A B : ℕ) :=
  (∏ i ∈ S, (Z i + d)) * A = (∏ i ∈ S, Z i) * B

variable {S : Finset ℕ} {Z : ℕ → ℕ} {d A B i j : ℕ}

lemma back (Z : ℕ → ℕ) (d i : ℕ) : (Z i).gcd d * low Z d i = Z i :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma forth (Z : ℕ → ℕ) (d i : ℕ) : (Z i).gcd d * high Z d i = Z i + d := by
  rw [high,mul_add,back,diff,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

lemma reduce (hd : 0 < d) (he : ratio S Z d A B) :
    (∏ i ∈ S, high Z d i) * A = (∏ i ∈ S, low Z d i) * B := by
  apply Nat.mul_left_cancel (prod_pos fun i (_ : i ∈ S) => Nat.gcd_pos_of_pos_right (Z i) hd)
  rw [← mul_assoc,← mul_assoc,← prod_mul_distrib,← prod_mul_distrib]
  simp only [back,forth]
  exact he

lemma divided (hd : 0 < d) (he : ratio S Z d A B) (hi : i ∈ S) :
    other S Z d i ∣ B * low Z d i - A * high Z d i := by
  have hp : (∏ j ∈ S.erase i, low Z d j).Coprime (other S Z d i) := by
    apply Nat.Coprime.prod_left
    intro j hj
    have hc : (low Z d j).Coprime (diff Z d j) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd)
    exact hc.of_dvd_right (support Z d (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm)
  have hh : (∏ j ∈ S.erase i, high Z d j) ≡ (∏ j ∈ S.erase i, low Z d j)
      [MOD other S Z d i] := by
    apply Nat.ModEq.prod
    intro j hj
    have hm := Nat.modEq_zero_iff_dvd.mpr
      (support Z d (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm)
    simpa [high] using hm.add_left (low Z d j)
  have hf := reduce hd he
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ _ hi] at hf
  have hl : A * high Z d i ≡ B * low Z d i [MOD other S Z d i] := by
    apply Nat.ModEq.cancel_left_of_coprime hp.symm.gcd_eq_one
    calc
      _ ≡ (∏ j ∈ S.erase i, high Z d j) * (A * high Z d i)
          [MOD other S Z d i] := hh.symm.mul_right _
      _ = (∏ j ∈ S.erase i, low Z d j) * (B * low Z d i) := by
        simpa only [mul_comm,mul_left_comm,mul_assoc] using hf
  rcases le_total (A * high Z d i) (B * low Z d i) with h|h
  · exact (Nat.modEq_iff_dvd' h).mp hl
  · rw [Nat.sub_eq_zero_of_le h]
    exact dvd_zero _

theorem row (hd : 0 < d) (he : ratio S Z d A B) (hi : i ∈ S) :
    (Z i).gcd d * other S Z d i ∣ gap A B d (Z i) := by
  have ht := Nat.mul_dvd_mul (dvd_refl ((Z i).gcd d)) (divided hd he hi)
  rwa [Nat.mul_sub,mul_left_comm _ B,mul_left_comm _ A,back,forth] at ht

theorem pair (hd : 0 < d) (he : ratio S Z d A B) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    d ^ 2 ∣ outside S Z d i j * (gap A B d (Z i) * gap A B d (Z j)) := by
  rw [sq,← scale Z d hi hj hne,mul_comm _ (outside S Z d i j)]
  exact Nat.mul_dvd_mul dvd_rfl (Nat.mul_dvd_mul (row hd he hi) (row hd he hj))

open Period

theorem limit {x k : ℕ} (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A) (hab : A < B)
    (he : prodI (x + d) k * A = prodI x k * B) (ht : k * B ∣ Nat.lcmUpto k)
    (hh : A.Coprime B) (hi : i ∈ Ioc x (x + k)) (hj : j ∈ Ioc x (x + k)) (hne : i ≠ j) :
    d ≤ QuotientTwo.limit k (outside (Ioc x (x + k)) id d i j) := by
  have hp : 0 < d := by omega
  have hf : ratio (Ioc x (x + k)) id d A B := by
    unfold ratio
    simp only [id_eq,translated,prod_Ioc_eq_prodI]
    exact he
  have hv : 0 < outside (Ioc x (x + k)) id d i j :=
    Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd (scale id d hi hj hne).dvd)
      (Nat.mul_pos hp hp)
  exact QuotientTwo.threshold hk hd ha hab he ht hh hi hj hv (pair hp hf hi hj hne)

theorem collision {x k : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (hc : lcmInterval (x + d) k = lcmInterval x k)
    (hi : i ∈ Ioc x (x + k)) (hj : j ∈ Ioc x (x + k)) (hne : i ≠ j) :
    d ≤ QuotientTwo.limit k (outside (Ioc x (x + k)) id d i j) := by
  have ht := QuotientGap.allocation (by omega) hd (one_dvd d) x
  have hb := (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right _ k) _).trans ht
  exact limit hk hd (coef_pos _ _ _) (Period.strict (by omega) (by omega) hc)
    ((exact_ratio _ _ _).mp hc) hb (Period.coprime _ _ _) hi hj hne

end Erdos677.SyncRemainder
