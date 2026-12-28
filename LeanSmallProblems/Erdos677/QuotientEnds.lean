module

public import LeanSmallProblems.Erdos677.QuotientReal

/-!
# 用两端的比值夹住整个连续积的比值
-/

@[expose] public section
namespace Erdos677.QuotientEnds
open Finset Literature QuotientReal QuotientSquare QuotientGap

variable {n d k i A B : ℕ}

theorem edges (he : prodI (n + d) k * A = prodI n k * B) :
    B * (n + 1) ^ k ≤ A * (n + d + 1) ^ k ∧
    A * (n + d + k) ^ k ≤ B * (n + k) ^ k := by
  have hh {a b u v : ℕ} (h : ∀ j ∈ Ioc 0 k, u*(a+j) ≤ v*(b+j)) :
      u^k * prodI a k ≤ v^k * prodI b k := by
    have hp := Finset.prod_le_prod (s := Ioc 0 k) (f := fun j => u*(a+j))
      (g := fun j => v*(b+j)) h
    simpa only [prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero,consecutive] using hp
  have hp : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    have h := hh (a := n+d) (b := n) (u := n+1) (v := n+d+1) (fun j hj => by
      have := (mem_Ioc.mp hj).1
      nlinarith)
    rw [mul_comm _ (prodI n k),← mul_assoc,← he]
    convert Nat.mul_le_mul_right A h using 1 <;> ring
  apply Nat.le_of_mul_le_mul_right _ hp
  have h := hh (a := n) (b := n+d) (u := n+d+k) (v := n+k) (fun j hj => by
    nlinarith [Nat.mul_le_mul_left d (mem_Ioc.mp hj).2])
  rw [mul_right_comm B,mul_comm B,← he]
  convert Nat.mul_le_mul_right A h using 1 <;> ring

noncomputable def point (A B d y : ℕ) : ℝ := gap A B d y / (d : ℝ)

theorem linear (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A)
    (he : prodI (n + d) k * A = prodI n k * B) (hi : i ∈ Ioc n (n + k)) :
    point A B d i * d = (B - (A : ℝ)) * i - A*d := by
  have ht := increase hk hd ha he hi
  rw [point,div_mul_cancel₀ _ (by exact_mod_cast (by omega : d ≠ 0)),gap,Nat.cast_sub ht.le]
  push_cast
  ring

theorem balance (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A)
    (he : prodI (n + d) k * A = prodI n k * B) (hi : i ∈ Ioc n (n + k)) :
    h A B k (point A B d i) * (d : ℝ)^k =
    ((B : ℝ)-A)^k * (A * ((i : ℝ)+d)^k - B*(i : ℝ)^k) := by
  have hv := linear hk hd ha he hi
  have h₁ : (point A B d i + B)*d = (B-(A : ℝ))*(i+d : ℝ) := by
    rw [add_mul,hv]; ring
  have h₂ : (point A B d i + A)*d = (B-(A : ℝ))*i := by rw [add_mul,hv]; ring
  rw [h,sub_mul,mul_assoc,mul_assoc (B : ℝ),← mul_pow,← mul_pow,h₁,h₂,mul_pow,mul_pow]
  ring

theorem signs (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A) (hab : A < B)
    (he : prodI (n + d) k * A = prodI n k * B) :
    0 ≤ h A B k (point A B d (n+1)) ∧ h A B k (point A B d (n+k)) ≤ 0 := by
  have ht : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hz : 0 ≤ ((B : ℝ)-A)^k := pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hab.le)) _
  obtain ⟨h₁,h₂⟩ := edges he
  constructor
  · apply nonneg_of_mul_nonneg_left _ (pow_pos ht k)
    rw [balance hk hd ha he (mem_Ioc.mpr (by omega)),show ((n+1 : ℕ) : ℝ)+d =
      ((n+d+1 : ℕ) : ℝ) by push_cast; ring]
    exact mul_nonneg hz (sub_nonneg.mpr (by exact_mod_cast h₁))
  apply nonpos_of_mul_nonpos_left _ (pow_pos ht k)
  rw [balance hk hd ha he (mem_Ioc.mpr (by omega)),show ((n+k : ℕ) : ℝ)+d =
    ((n+d+k : ℕ) : ℝ) by push_cast; ring]
  exact mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr (by exact_mod_cast h₂))

end Erdos677.QuotientEnds
