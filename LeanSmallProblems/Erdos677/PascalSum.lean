module

public import LeanSmallProblems.Erdos677.PascalPeak

/-!
# 倒数差分没有额外的公共因子

交错和给出一个方向，切开二项式乘积给出反方向。
-/

@[expose] public section
namespace Erdos677.PascalSum
open Finset PascalPeak

variable {a i r d G W : ℕ}

theorem member (h : lcmInterval a (r + 1) ∣ G) (hi : i ≤ r) : a + i + 1 ∣ G :=
  (dvd_lcmInterval (n := a) (k := r + 1) (by omega) (by omega)).trans h

theorem expand (h : lcmInterval a (r + 1) ∣ G) :
    (diff G a r : ℤ) =
      ∑ i ∈ range (r + 1), (-1 : ℤ)^i * (r.choose i : ℤ) * (G / (a + i + 1) : ℕ) := by
  induction r generalizing a with
  | zero => simp [diff, den]
  | succ r ih =>
    have h₁ : lcmInterval a (r + 1) ∣ G := by
      refine dvd_trans ?_ h
      apply Finset.lcm_dvd
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      exact dvd_lcmInterval (n := a) (k := r + 2) (i := i) hl (by omega)
    have h₂ : lcmInterval (a + 1) (r + 1) ∣ G := by
      refine dvd_trans ?_ h
      apply Finset.lcm_dvd
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      exact dvd_lcmInterval (n := a) (k := r + 2) (i := i) (by omega) (by omega)
    have e : (diff G a (r + 1) : ℤ) = (diff G a r : ℤ) - diff G (a + 1) r := by
      rw [step h, Nat.cast_add]; ring
    rw [e, ih h₁, ih h₂]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul, Finset.sum_add_distrib]
    have hs : (∑ i ∈ range (r + 1), (-1 : ℤ)^(i + 1) * (r.choose (i + 1) : ℤ) *
        (G / (a + (i + 1) + 1) : ℕ)) + (G / (a + 1) : ℕ) =
        ∑ i ∈ range (r + 1), (-1 : ℤ)^i * (r.choose i : ℤ) * (G / (a + i + 1) : ℕ) := by
      let f (i : ℕ) := (-1 : ℤ)^i * (r.choose i : ℤ) * (G / (a + i + 1) : ℕ)
      simpa [f] using (sum_range_succ' f (r + 1)).symm.trans (sum_range_succ f (r + 1))
    have ht : (∑ i ∈ range (r + 1), (-1 : ℤ)^(i + 1) * (r.choose i : ℤ) *
        (G / (a + (i + 1) + 1) : ℕ)) =
        -∑ i ∈ range (r + 1), (-1 : ℤ)^i * (r.choose i : ℤ) *
          (G / (a + 1 + i + 1) : ℕ) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [show a + (i + 1) + 1 = a + 1 + i + 1 by omega, pow_succ]
      ring
    rw [ht, add_assoc _ (∑ i ∈ range (r + 1), (-1 : ℤ)^(i + 1) * _ * _)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
    rw [hs]
    ring

theorem exact_divisor (h : lcmInterval a (r + 1) ∣ G) :
    d ∣ diff G a r ↔ ∀ i ≤ r, d ∣ r.choose i * (G / (a + i + 1)) := by
  constructor
  · intro hd i hi
    have hx := member h hi
    refine hd.trans (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < a + i + 1) ?_)
    rw [mul_left_comm, Nat.mul_div_cancel' hx]
    nth_rw 2 [← pay (r := r) h]
    rw [← mul_assoc,
      mul_comm (r.choose i)]
    exact Nat.mul_dvd_mul_right (entry a hi) _
  · intro hd
    rw [← Int.natCast_dvd_natCast, expand h]
    apply dvd_sum
    intro i hi
    rw [mul_assoc, ← Nat.cast_mul]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hd i (by simpa using hi))) _

theorem gcd_eq (h : lcmInterval a (r + 1) ∣ G) :
    diff G a r = (range (r + 1)).gcd (fun i => r.choose i * (G / (a + i + 1))) := by
  apply Nat.dvd_antisymm
  · exact Finset.dvd_gcd fun i hi => (exact_divisor h).mp dvd_rfl i (by simpa using hi)
  · exact (exact_divisor h).mpr fun i hi => Finset.gcd_dvd (mem_range.mpr (by omega))

theorem test : den a r ∣ W ↔ ∀ i ≤ r, a + i + 1 ∣ W * r.choose i := by
  constructor
  · exact fun hd i hi => (entry a hi).trans (Nat.mul_dvd_mul_right hd _)
  · intro hd
    let M := lcmInterval a (r + 1)
    have h : M ∣ diff M a r * W := by
      unfold diff
      rw [mul_comm, ← Nat.mul_div_assoc _ ((den_dvd a r) : den a r ∣ M)]
      exact (exact_divisor (dvd_mul_left M W)).mpr fun i hi => by
        have hx := member (dvd_refl (lcmInterval a (r + 1))) hi
        rw [Nat.mul_div_assoc _ hx, ← mul_assoc, mul_comm (r.choose i)]
        exact (Nat.mul_div_cancel' hx).symm.dvd.trans (Nat.mul_dvd_mul_right (hd i hi) _)
    apply Nat.dvd_of_mul_dvd_mul_left (top_pos a r)
    rw [full] at h
    rwa [mul_comm _ (den a r), split]

end Erdos677.PascalSum
