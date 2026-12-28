module

public import LeanSmallProblems.Erdos677.ContactModel

/-!
# 连续两行排除有界加法宽度

相邻行的小因子不同。即使所有权重同时允许近乎相等的格子，
两条真实的行积等式已迫使上下端点拉开。
-/

@[expose] public section
namespace Erdos677.ContactSpread
open Finset Packets
variable {m n k T U : ℕ}

lemma adjacent (hk : 2 ≤ k) (m : ℕ) :
    (m+1).gcd (Nat.lcmUpto k) ≠ (m+2).gcd (Nat.lcmUpto k) := by
  intro h
  have hd : 2 ∣ Nat.lcmUpto k := Cross.upto (by decide) hk
  rcases (show 2 ∣ m+1 ∨ 2 ∣ m+2 by omega) with he|he
  · have ht := Nat.dvd_gcd he hd
    rw [h] at ht
    have : 2 ∣ m+2 := ht.trans (Nat.gcd_dvd_left _ _)
    omega
  have ht := Nat.dvd_gcd he hd
  rw [← h] at ht
  have : 2 ∣ m+1 := ht.trans (Nat.gcd_dvd_left _ _)
  omega

lemma compare {a b L X Y : ℕ} (hab : a < b) (ha : a ≤ L)
    (h : b * X ≤ a * Y + 1) (hxy : X ≤ Y) : X ≤ L * (Y - X) + 1 := by
  have hh := (Nat.mul_le_mul_right X (show a + 1 ≤ b from hab)).trans h
  rw [add_mul,one_mul,← Nat.sub_add_cancel hxy,mul_add] at hh
  have hl := Nat.mul_le_mul_right (Y - X) ha
  omega

theorem spread (hk : 2 ≤ k) (he : lcmInterval m k = lcmInterval n k)
    (htu : T ≤ U) (hu : ∀ z ∈ grid k, T ≤ packet m n k z ∧ packet m n k z ≤ U) :
    T ^ k ≤ Nat.lcmUpto k * (U ^ k - T ^ k) + 1 := by
  have side (i : ℕ) (hi : i ∈ Ioc 0 k) :
      (m+i).gcd (Nat.lcmUpto k) * T ^ k ≤ m+i ∧ m+i ≤ (m+i).gcd (Nat.lcmUpto k) * U^k := by
    have hl : (∏ _ ∈ Ioc 0 k, T) ≤ Height.rows m n k i :=
      prod_le_prod fun j hj => (hu (i,j) (mem_product.mpr ⟨hi,hj⟩)).1
    have hr : Height.rows m n k i ≤ ∏ _ ∈ Ioc 0 k, U :=
      prod_le_prod fun j hj => (hu (i,j) (mem_product.mpr ⟨hi,hj⟩)).2
    rw [prod_const,Nat.card_Ioc,Nat.sub_zero] at hl hr
    exact ⟨(Nat.mul_le_mul_left _ hl).trans (Height.edges he hi).1.ge,
      (Height.edges he hi).1.le.trans (Nat.mul_le_mul_left _ hr)⟩
  obtain ⟨h₁,h₂⟩ := side 1 (mem_Ioc.mpr (by omega))
  obtain ⟨h₃,h₄⟩ := side 2 (mem_Ioc.mpr (by omega))
  rcases lt_or_gt_of_ne (adjacent hk m) with h|h
  · exact compare h (Nat.gcd_le_right _ (Nat.lcmUpto_pos _)) (by omega)
      (Nat.pow_le_pow_left htu k)
  exact compare h (Nat.gcd_le_right _ (Nat.lcmUpto_pos _)) (by omega)
    (Nat.pow_le_pow_left htu k)

lemma diff (T D k : ℕ) :
    T * (T + D) ^ k ≤ T * T ^ k + k * D * (T + D) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (T+D) ih
    have hh := Nat.mul_le_mul_left (T*D) (Nat.pow_le_pow_left (Nat.le_add_right T D) k)
    rw [pow_succ,pow_succ]
    linarith only [h,hh,Nat.zero_le (D^2 * (T + D) ^ k)]

theorem width {D : ℕ} (hk : 2 ≤ k) (he : lcmInterval m k = lcmInterval n k)
    (hu : ∀ z ∈ grid k, T ≤ packet m n k z ∧ packet m n k z ≤ T + D) :
    T ≤ Nat.lcmUpto k * (k * D) * (1 + D) ^ k + 1 := by
  by_cases ht : T = 0
  · omega
  have hp : 0 < T := Nat.pos_of_ne_zero ht
  have hh := Nat.mul_le_mul_left T (spread hk he (Nat.le_add_right T D) hu)
  have hw : T * ((T + D) ^ k - T ^ k) ≤ k * D * (T + D) ^ k := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add'.mpr (diff T D k)
  have hv : (T + D) ^ k ≤ T ^ k * (1 + D) ^ k := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    rw [mul_add,mul_one]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hp) _
  have hl := Nat.mul_le_mul_left (Nat.lcmUpto k) (hw.trans (Nat.mul_le_mul_left _ hv))
  rw [mul_add,mul_left_comm T,mul_one] at hh
  have hx := Nat.le_self_pow (by omega : k ≠ 0) T
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp k)
  exact hh.trans ((Nat.add_le_add hl hx).trans (by apply le_of_eq; ring))

end Erdos677.ContactSpread
