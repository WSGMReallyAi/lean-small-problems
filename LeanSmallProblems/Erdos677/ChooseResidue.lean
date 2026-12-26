module

public import LeanSmallProblems.Erdos677.Gcd

/-!
# 二项式系数的共同周期

对任意模数 d，平移 L_k d 的倍数保留每个下标不超过 k 的二项式系数的余数。
-/

@[expose] public section
namespace Erdos677.HeightProbe
open Finset

theorem choose_dvd {a k d j : ℕ} (h : Nat.lcmUpto k * d ∣ a) (hj : 0 < j)
    (hjk : j ≤ k) : d ∣ a.choose j := by
  obtain ⟨b,hb⟩ := (Nat.mul_dvd_mul_right (Cross.upto hj hjk) d).trans h
  rw [hb,show j*d*b = d*b*j by ring,Nat.choose_mul_right hj.ne']
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem choose_shift {a k d : ℕ} (h : Nat.lcmUpto k * d ∣ a) (b : ℕ) :
    (a+b).choose k ≡ b.choose k [MOD d] := by
  have hz : (0,k) ∈ antidiagonal k := mem_antidiagonal.mpr (zero_add k)
  rw [Nat.add_choose_eq,← sum_erase_add _ _ hz,Nat.choose_zero_right,one_mul]
  suffices d ∣ ∑ z ∈ (antidiagonal k).erase (0,k), a.choose z.1 * b.choose z.2 by
    simpa only [zero_add] using this.modEq_zero_nat.add_right (b.choose k)
  apply dvd_sum
  rintro ⟨i,j⟩ hij
  obtain ⟨hne,hh⟩ := mem_erase.mp hij
  have he : i+j = k := mem_antidiagonal.mp hh
  have hi : 0 < i := by
    by_contra! hu
    apply hne
    exact Prod.ext (by simpa using hu) (by simp; omega)
  exact dvd_mul_of_dvd_left (choose_dvd h hi (by omega)) _

theorem choose_residue {a k d : ℕ} (h : Nat.lcmUpto k * d ∣ a) :
    (a+k).choose k ≡ 1 [MOD d] := by simpa using choose_shift h k

end Erdos677.HeightProbe
