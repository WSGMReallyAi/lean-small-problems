module

public import LeanSmallProblems.Erdos677.QuotientSquare

/-!
# 分配到同一行的间距因子的全高度排除

乘积中剩余各项严格变大，给出正性。递推的第一项给出与起点无关的上界。
-/

@[expose] public section
namespace Erdos677.QuotientGap
open Finset QuotientSquare Period

variable {A B d q y n k : ℕ}

theorem increase (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A)
    (he : prodI (n + d) k * A = prodI n k * B)
    (hy : y ∈ Ioc n (n + k)) : A*(y+d) < B*y := by
  let S := (Ioc n (n+k)).erase y
  have hs : S.Nonempty := by
    unfold S
    rw [← card_pos,card_erase_of_mem hy,Nat.card_Ioc]
    omega
  have hp := (mem_Ioc.mp hy).1
  have ht : (∏ z ∈ S, z) < ∏ z ∈ S, (z+d) := by
    apply prod_lt_prod_of_nonempty₀ _ _ hs
    · intro z hz
      exact Nat.zero_lt_of_lt (mem_Ioc.mp (mem_erase.mp hz).2).1
    intros; omega
  rw [← translated,← prod_Ioc_eq_prodI,← mul_prod_erase _ _ hy,
    ← mul_prod_erase _ (fun z => z) hy] at he
  apply Nat.lt_of_mul_lt_mul_left (a := ∏ z ∈ S, z)
  apply (Nat.mul_lt_mul_of_pos_right ht (Nat.mul_pos ha (by omega : 0 < y+d))).trans_eq
  unfold S
  linear_combination he

theorem small (hk : 2 ≤ k) (hd : k ≤ d) (hab : A < B)
    (he : prodI (n + d) k * A = prodI n k * B)
    (hy : y ∈ Ioc n (n + k)) : gap A B d y < k * B * d := by
  have hh := Recurrence.positive (by omega) hab he (by omega : 1 < k)
  have hu := (mem_Ioc.mp hy).2
  have hz : (0 : ℤ) ≤ (n + (k : ℤ) - y) * (B - (A : ℤ)) := mul_nonneg (by omega) (by omega)
  have ht : (0 : ℤ) ≤ (d - (k : ℤ)) * (B - (A : ℤ)) := mul_nonneg (by omega) (by omega)
  have hr : (0 : ℤ) ≤ (k : ℤ) * d * (B - (A : ℤ)) := mul_nonneg (by positivity) (by omega)
  have hw : (0 : ℤ) ≤ (A : ℤ) * d := by positivity
  simp only [Recurrence.E,Recurrence.err,Recurrence.f,Recurrence.center,Nat.cast_add] at hh
  unfold gap
  rcases le_total (A*(y+d)) (B*y) with h|h
  · zify [h]
    linarith
  rw [Nat.sub_eq_zero_of_le h]
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem allocation (hk : 0 < k) (hd : k ≤ d) (hq : q ∣ d) (n : ℕ) :
    (q.gcd (Nat.lcmUpto (k-1))).lcm k * coef (n+d) n k ∣ Nat.lcmUpto k := by
  let X := n+d+n+k+1
  let L := Nat.lcmUpto k
  let W := q.gcd (Nat.lcmUpto (k-1))
  have hw : W ∣ L := (Nat.gcd_dvd_right _ _).trans (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le _ _))
  have ht : W ∣ d := (Nat.gcd_dvd_left _ _).trans hq
  have hh : W.lcm k ∣ L.gcd (cover k d X) :=
    Nat.dvd_gcd (Nat.lcm_dvd hw (Cross.upto hk le_rfl)) (Nat.lcm_dvd
      ((ht.trans (Nat.dvd_lcm_left d X)).trans (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_left _ _))
  have hb : coef (n+d) n k ∣ budget k d X :=
    (dvd_mul_left _ _).trans (squeeze rfl rfl (hk.trans_le hd) hk)
  have hu := mul_dvd_mul hh hb
  unfold budget at hu
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hu

theorem cost (hk : 0 < k) (hd : k ≤ d) (hq : q ∣ d) (n : ℕ) :
    q.gcd (Nat.lcmUpto (k-1)) * k * coef (n+d) n k ≤ q.gcd k * Nat.lcmUpto k := by
  rw [← Nat.gcd_mul_lcm _ k,mul_assoc]
  exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hk)
    (Nat.gcd_dvd_gcd_of_dvd_left k (Nat.gcd_dvd_left _ _)))
    (Nat.le_of_dvd (Nat.lcmUpto_pos _) (allocation hk hd hq n))

theorem packed (hk : 2 ≤ k) (hd : k ≤ d) (hc : lcmInterval (n + d) k = lcmInterval n k)
    (hq : q ∣ d) (hy : y ∈ Ioc n (n + k)) (ht : q.gcd (lcmInterval n k) ∣ y) :
    q^2 < q.gcd (coef (n+d) n k - coef n (n+d) k) * (q.gcd k * Nat.lcmUpto k) * d := by
  let A := coef n (n+d) k
  let B := coef (n+d) n k
  have hab : A < B := Period.strict (by omega) (by omega) hc
  have he := (exact_ratio _ _ _).mp hc
  have h₁ : 0 < gap A B d y :=
    Nat.sub_pos_of_lt (increase hk hd (coef_pos _ _ _) he hy)
  have h₂ := small hk hd hab he hy
  have hg := Nat.gcd_pos_of_pos_right q (Nat.sub_pos_of_lt hab)
  have hh := Nat.mul_pos hg (Nat.gcd_pos_of_pos_right q (Nat.lcmUpto_pos (k-1)))
  have hu := Nat.le_of_dvd (Nat.mul_pos hh h₁) (twice (by omega) hab he hq hy ht)
  apply (hu.trans_lt (Nat.mul_lt_mul_of_pos_left h₂ hh)).trans_le
  calc
    _ = q.gcd (B-A) * (q.gcd (Nat.lcmUpto (k-1)) * k * B) * d := by ring
    _ ≤ _ := Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ (cost (by omega) hd hq n))

end Erdos677.QuotientGap
