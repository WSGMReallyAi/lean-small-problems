module

public import LeanSmallProblems.Erdos677.Scale

/-!
# 不等的首项总积与任意大小的余量

保留每行、每列的进位。首项总积不等时，模 k 的素数指数给出必要条件。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets Period MatrixLaw

variable {m n k Z : ℕ}

def low (m k i : ℕ) := (m + i).gcd (Nat.lcmUpto k)

def carry (m k Z i u r : ℕ) :=
  (low m k i * (u - Z * r) + (k - i)) / Z

lemma digit {i u r : ℕ} (hz : 0 < Z) (hi : i ∈ Ioc 0 k)
    (he : m + i = low m k i * u) (hr : Z * r ≤ u) :
    low m k i * r + carry m k Z i u r = (m + k) / Z := by
  have h : m + k = Z * (low m k i * r) + (low m k i * (u - Z * r) + (k - i)) := by
    rw [← add_assoc,mul_left_comm,← mul_add,Nat.add_sub_of_le hr,← he]
    have := mem_Ioc.mp hi
    omega
  rw [h,Nat.mul_add_div hz]
  rfl

theorem digits {r s : ℕ → ℕ} (hz : 0 < Z) (he : lcmInterval m k = lcmInterval n k)
    (hr : ∀ i ∈ Ioc 0 k, Z * r i ≤ rows m n k i)
    (hs : ∀ j ∈ Ioc 0 k, Z * s j ≤ cols m n k j) :
    (∏ i ∈ Ioc 0 k, ((m + k) / Z - carry m k Z i (rows m n k i) (r i))) *
      coef n m k * (∏ j ∈ Ioc 0 k, s j) =
    (∏ j ∈ Ioc 0 k, ((n + k) / Z - carry n k Z j (cols m n k j) (s j))) *
      coef m n k * (∏ i ∈ Ioc 0 k, r i) := by
  have h₁ (i) (hi : i ∈ Ioc 0 k) := Nat.eq_sub_of_add_eq
    (digit hz hi (edges he hi).1 (hr i hi))
  have h₂ (j) (hj : j ∈ Ioc 0 k) := Nat.eq_sub_of_add_eq
    (digit hz hj (edges he hj).2 (hs j hj))
  rw [← prod_congr rfl h₁,← prod_congr rfl h₂,prod_mul_distrib,prod_mul_distrib]
  have h := low_ratio he
  unfold small at h
  unfold low
  rw [mul_right_comm (∏ i ∈ Ioc 0 k, (m + i).gcd (Nat.lcmUpto k)),h]
  ring

/-- 任意首项总积，只要每侧各自的进位相同，就会出现有理数 k 次幂。 -/
theorem ratio_power {r s : ℕ → ℕ} {a b : ℕ}
    (hk : 0 < k) (hz : 0 < Z) (he : lcmInterval m k = lcmInterval n k)
    (hr : ∀ i ∈ Ioc 0 k, 0 < r i ∧ Z * r i ≤ rows m n k i ∧
      carry m k Z i (rows m n k i) (r i) = a)
    (hs : ∀ j ∈ Ioc 0 k, 0 < s j ∧ Z * s j ≤ cols m n k j ∧
      carry n k Z j (cols m n k j) (s j) = b) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ k * (coef n m k * ∏ j ∈ Ioc 0 k, s j) =
      y ^ k * (coef m n k * ∏ i ∈ Ioc 0 k, r i) := by
  have hi : 1 ∈ Ioc 0 k := mem_Ioc.mpr ⟨by decide,hk⟩
  have hx := digit hz hi (edges he hi).1 (hr 1 hi).2.1
  have hy := digit hz hi (edges he hi).2 (hs 1 hi).2.1
  rw [(hr 1 hi).2.2] at hx
  rw [(hs 1 hi).2.2] at hy
  refine ⟨(m + k) / Z - a,(n + k) / Z - b,?_,?_,?_⟩
  · rw [← hx,Nat.add_sub_cancel]
    exact Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)) (hr 1 hi).1
  · rw [← hy,Nat.add_sub_cancel]
    exact Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)) (hs 1 hi).1
  · have h := digits (r := r) (s := s) hz he (fun i hi ↦ (hr i hi).2.1)
      (fun i hi ↦ (hs i hi).2.1)
    rw [prod_congr rfl (fun i hi ↦ congrArg ((m + k) / Z - ·) (hr i hi).2.2),
      prod_congr rfl (fun j hj ↦ congrArg ((n + k) / Z - ·) (hs j hj).2.2),
      prod_const,prod_const,Nat.card_Ioc,Nat.sub_zero,mul_assoc,mul_assoc] at h
    exact h

lemma power_residue {x y A B : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < A) (hb : 0 < B) (h : x ^ k * A = y ^ k * B) (p : ℕ) :
    A.factorization p ≡ B.factorization p [MOD k] := by
  have hh := congrArg (fun t : ℕ ↦ t.factorization p) h
  simp only [Nat.factorization_mul (pow_pos hx k).ne' ha.ne',
    Nat.factorization_mul (pow_pos hy k).ne' hb.ne',Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hh
  unfold Nat.ModEq
  simpa only [Nat.mul_add_mod] using congrArg (· % k) hh

end Erdos677.Height
