module

public import LeanSmallProblems.Erdos677.LeadCut

/-!
# 分割后两项的平方比与符号

给定两项在相等分支上的比例，提取本原平方根。根之差被 q 整除时，
两项约分后的非零差至少为 q(q+2)。根之和被 q 整除时不能照搬这个下界。
-/

@[expose] public section
namespace Erdos677.LeadSquare

variable {A B q r s : ℕ}

theorem ratio {K : Type*} [CommRing K] (a b X Y R S T U : K)
    (h : a * Y * S = b * X * R) :
    (a * R * Y * U ^ 2) * (T * S) ^ 2 =
      (b * S * X * T ^ 2) * (U * R) ^ 2 := by
  -- a,b 取损耗，X、Y 是含指定格因子的两个分块。
  linear_combination (T ^ 2 * U ^ 2 * R * S) * h

theorem recover (hr : 0 < r) (hc : r.Coprime s) (he : A * s ^ 2 = B * r ^ 2) :
    A = A.gcd B * r ^ 2 ∧ B = A.gcd B * s ^ 2 := by
  have hd := (hc.pow_left 2).pow_right 2
  obtain ⟨t,ht⟩ := hd.dvd_of_dvd_mul_right
    (show r ^ 2 ∣ A * s ^ 2 by rw [he]; exact dvd_mul_left _ _)
  have hu : B = s ^ 2 * t := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hr 2)
    rw [← he,ht]; ring
  rw [ht,hu,Nat.gcd_mul_right,hd.gcd_eq_one,one_mul,mul_comm t,mul_comm t]
  exact ⟨rfl,rfl⟩

lemma factor (r s : ℕ) : Nat.dist (r ^ 2) (s ^ 2) = Nat.dist r s * (r + s) := by
  rcases le_total r s with h|h
  · rw [Nat.dist,Nat.dist,Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2),
      Nat.sub_eq_zero_of_le h,zero_add,zero_add,Nat.sub_mul]
    have ht : s ^ 2 + r * (r + s) = r ^ 2 + s * (r + s) := by ring
    omega
  · rw [Nat.dist,Nat.dist,Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2),
      Nat.sub_eq_zero_of_le h,add_zero,add_zero,Nat.sub_mul]
    have ht : s ^ 2 + r * (r + s) = r ^ 2 + s * (r + s) := by ring
    omega

theorem exact (hr : 0 < r) (hc : r.Coprime s) (he : A * s ^ 2 = B * r ^ 2) :
    Nat.dist A B = A.gcd B * (Nat.dist r s * (r + s)) := by
  obtain ⟨ha,hb⟩ := recover hr hc he
  rw [← factor,← Nat.dist_mul_left,← ha,← hb]

theorem same (hr : 0 < r) (hs : 0 < s) (hc : r.Coprime s)
    (he : A * s ^ 2 = B * r ^ 2) (hd : q ∣ Nat.dist r s) (hn : A ≠ B) :
    A.gcd B * (q * (q + 2)) ≤ Nat.dist A B := by
  rw [exact hr hc he]
  have hp : 0 < Nat.dist r s := by
    by_contra! hx
    have hg := Nat.eq_of_dist_eq_zero (by omega : Nat.dist r s = 0)
    rw [← hg] at he
    exact hn (Nat.eq_of_mul_eq_mul_right (pow_pos hr 2) he)
  have h := Nat.le_of_dvd hp hd
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul h (by unfold Nat.dist at h; omega)

theorem opposite (hr : 0 < r) (hc : r.Coprime s)
    (he : A * s ^ 2 = B * r ^ 2) (hd : q ∣ r + s) : A.gcd B * q ∣ Nat.dist A B := by
  rw [exact hr hc he]
  exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hd _)

/-- 只保留和的整除，任意奇数模数 2n+1 都能在本原平方比上取到线性下界。 -/
theorem sharp (n : ℕ) :
    (n + 1).Coprime n ∧ 2 * n + 1 ∣ (n + 1) + n ∧
      Nat.dist ((n + 1) ^ 2) (n ^ 2) = 2 * n + 1 := by
  refine ⟨?_,dvd_of_eq (by omega),?_⟩
  · rw [Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  · rw [factor,show Nat.dist (n + 1) n = 1 by unfold Nat.dist; omega,one_mul]
    omega

end Erdos677.LeadSquare
