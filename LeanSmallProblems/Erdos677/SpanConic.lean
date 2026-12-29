module

public import LeanSmallProblems.Erdos677.SpanBarrier

/-!
# 在同一跨度反例族上，一条二次关系已经足够

即使所有一次方向的数值上界同时容许全表大小，
真实的逐格公因数仍受同一二次式控制。
-/

@[expose] public section
namespace Erdos677.SpanConic
open Finset SpanBarrier Alignment.Sieve
open scoped Nat

variable {k t i j b : ℕ}

def value (k i j : ℕ) := (3 * (i : ℤ) - 2 * j) ^ 2 + 2 * k * i

theorem cell (k t i j : ℕ) :
    (late k t + j).gcd (early k t + i) ∣ (value k i j).natAbs := by
  let X : ℤ := ↑(early k t + i)
  let Y : ℤ := ↑(late k t + j)
  let d := (late k t + j).gcd (early k t + i)
  have hx : (d : ℤ) ∣ X := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hy : (d : ℤ) ∣ Y := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have he : value k i j =
      (3 * X - 2 * Y) * (3 * i - 2 * j + 2 * k * t) + 2 * k * X := by
    unfold value X Y early late
    push_cast
    ring
  rw [← Int.natCast_dvd,he]
  exact dvd_add (dvd_mul_of_dvd_left
    (dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)) _)
    (dvd_mul_of_dvd_right hx _)

theorem bound (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    0 < (value k i j).natAbs ∧ (value k i j).natAbs ≤ 11 * k ^ 2 := by
  have hi' := mem_Ioc.mp hi
  have hj' := mem_Ioc.mp hj
  have h₁ : 0 < value k i j := by
    have hp : 0 < i := hi'.1
    have hk : 0 < k := by omega
    unfold value
    positivity
  have h₂ : value k i j ≤ 11 * (k : ℤ)^2 := by
    have h : (3 * (i : ℤ) - 2 * j) ^ 2 ≤ (3 * (k : ℤ)) ^ 2 := by
      nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ 3 * k - (3 * i - 2 * j))
        (by omega : (0:ℤ) ≤ 3 * k + (3 * i - 2 * j))]
    unfold value
    nlinarith [mul_le_mul_of_nonneg_left (by omega : (i:ℤ) ≤ k) (Int.natCast_nonneg k)]
  have h₃ : value k i j ≤ ((11 * k ^ 2 : ℕ) : ℤ) := by push_cast; exact h₂
  omega

theorem actual (k t : ℕ) :
    common (late k t) (early k t) k ∣ Nat.lcmUpto (11 * k ^ 2) := by
  rw [common,← MatrixLaw.full (late k t) k,← MatrixLaw.full (early k t) k,
    ← MatrixLaw.rectangle _ _ (Subset.refl (Ioc 0 k)) (Subset.refl (Ioc 0 k))]
  apply Finset.lcm_dvd
  intro z hz
  obtain ⟨hj,hi⟩ := mem_product.mp hz
  obtain ⟨h₁,h₂⟩ := bound hi hj
  exact (cell k t z.2 z.1).trans (Cross.upto h₁ h₂)

theorem fails (hk : 0 < k) (ht : 2 ^ (11 * k) < t) :
    (k - 1)! * common (late k t) (early k t) k < prodI (late k t) k := by
  have ha := (Nat.le_of_dvd (Nat.lcmUpto_pos _) (actual k t)).trans
    (lcmUpto_le_four_pow _)
  have hb : common (late k t) (early k t) k < (t ^ 2) ^ k := by
    apply ha.trans_lt
    calc
      _ = ((2 ^ (11 * k)) ^ 2) ^ k := by
        rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
      _ < _ := Nat.pow_lt_pow_left (Nat.pow_lt_pow_left ht (by decide)) hk.ne'
  have h₁ := (Nat.factorial_le (Nat.sub_le k 1)).trans (Nat.factorial_le_pow k)
  apply (Nat.mul_le_mul_right _ h₁).trans_lt
  apply (Nat.mul_lt_mul_of_pos_left hb (pow_pos hk _)).trans_le
  rw [← mul_pow,← prod_Ioc_eq_prodI]
  calc
    _ = ∏ _i ∈ Ioc (late k t) (late k t + k), k * t ^ 2 := by
      rw [prod_const,Nat.card_Ioc,Nat.add_sub_cancel_left]
    _ ≤ _ := prod_le_prod fun i hi => by
      have h := (mem_Ioc.mp hi).1
      unfold late at h
      nlinarith [Nat.zero_le (k * t ^ 2)]

theorem separate (hk : 2 ≤ k) (hb : 2 ^ (11 * k) ≤ b) :
    let m := late k (64 * b)
    let n := early k (64 * b)
    n + k ≤ m ∧ (k - 1)! * common m n k < prodI m k ∧
      ∃ D : ℕ, Nat.lcmUpto k ∣ D ∧ prodI m k ≤ D ∧
        ∀ u v H : ℕ, 0 < v → Alignment.spans m n k u v H → D ∣ Nat.lcmUpto H := by
  have h : 11 * k < 2 ^ (11 * k) := Nat.lt_two_pow_self
  exact ⟨disjoint (by omega) _,fails (by omega) (by omega),joint hk (by omega)⟩

end Erdos677.SpanConic
