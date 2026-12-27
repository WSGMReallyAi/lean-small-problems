module

public import LeanSmallProblems.Erdos677.RayModJoin
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# 复合模数下的整数根提升

若已知整根 x 与 r 模 M 同余，取 d = gcd(F'(r), M)。即使导数不是单位，
也能用 F(r) 和导数的贝祖系数，把模数由 M 提高到 M * (M / d)。
-/

@[expose] public section
namespace Erdos677.Ray
open Polynomial

variable {F : Polynomial ℤ} {r x : ℤ} {M : ℕ}

noncomputable def liftDivisor (F : Polynomial ℤ) (r : ℤ) (M : ℕ) : ℕ :=
  Int.gcd (F.derivative.eval r) M

noncomputable def liftModulus (F : Polynomial ℤ) (r : ℤ) (M : ℕ) : ℕ :=
  M * (M / liftDivisor F r M)

noncomputable def liftResidue (F : Polynomial ℤ) (r : ℤ) (M : ℕ) : ℤ :=
  r - Int.gcdA (F.derivative.eval r) M * (F.eval r / liftDivisor F r M)

theorem liftDivisor_dvd (F : Polynomial ℤ) (r : ℤ) (M : ℕ) :
    liftDivisor F r M ∣ M :=
  Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)

theorem liftDivisor_pos (F : Polynomial ℤ) (r : ℤ) (hM : 0 < M) :
    0 < liftDivisor F r M :=
  Nat.pos_of_dvd_of_pos (liftDivisor_dvd _ _ _) hM

/-- 导数中不可逆的部分一方面提高必要整除精度，另一方面扣减提升后的模数。 -/
theorem root_lift_iff (hM : 0 < M) (h : (M : ℤ) ∣ x - r) :
    (M : ℤ) ^ 2 ∣ F.eval x ↔
    (M : ℤ) * liftDivisor F r M ∣ F.eval r ∧
      (liftModulus F r M : ℤ) ∣ x - liftResidue F r M := by
  let A := F.derivative.eval r
  let a := Int.gcdA A M
  let b := Int.gcdB A M
  let d := liftDivisor F r M
  have hd : 0 < d := liftDivisor_pos F r hM
  have hA : (d : ℤ) ∣ A := Int.gcd_dvd_left _ _
  have hB : (d : ℤ) ∣ M := Int.gcd_dvd_right _ _
  have he : (d : ℤ) = A * a + M * b := Int.gcd_eq_gcd_ab _ _
  have hm : (d : ℤ) * liftModulus F r M = (M : ℤ) ^ 2 := by
    rw [← Nat.cast_mul, liftModulus, mul_left_comm, Nat.mul_div_cancel' (liftDivisor_dvd _ _ _),
      Nat.cast_mul, sq]
  obtain ⟨c,hc⟩ := F.exists_mul_sq_add_linear_part_eq_eval_add r (x - r)
  rw [add_sub_cancel, add_assoc] at hc
  rw [← hc, dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) c)]
  change (M : ℤ) ^ 2 ∣ A * (x - r) + F.eval r ↔ _
  constructor
  · obtain ⟨z,hz⟩ := h
    rintro ⟨u,hu⟩
    rw [hz] at hu
    have hh : (M : ℤ) * d ∣ F.eval r := by
      rw [show F.eval r = (M : ℤ) * (M * u - A * z) by linear_combination hu]
      exact mul_dvd_mul_left _ (dvd_sub (dvd_mul_of_dvd_left hB _) (dvd_mul_of_dvd_left hA _))
    refine ⟨hh, ?_⟩
    have hf : (d : ℤ) * (F.eval r / d) = F.eval r :=
      Int.mul_ediv_cancel' ((dvd_mul_left _ _).trans hh)
    apply (mul_dvd_mul_iff_left (show (d : ℤ) ≠ 0 by positivity)).mp
    rw [hm]
    change (M : ℤ) ^ 2 ∣ d * (x - (r - a * (F.eval r / d)))
    rw [← sub_add, hz, mul_add, mul_left_comm (d : ℤ) a, hf]
    refine ⟨b * z + a * u, ?_⟩
    linear_combination ((M : ℤ) * z) * he + a * hu
  · rintro ⟨⟨u,hu⟩, ⟨k,hk⟩⟩
    have hf : F.eval r / (d : ℤ) = M * u := by
      apply Int.ediv_eq_of_eq_mul_right (by positivity)
      change F.eval r = (M : ℤ) * d * u at hu
      rw [hu, mul_comm (M : ℤ) d, mul_assoc]
    obtain ⟨v,hv⟩ := hA
    have hA' : A * ↑(liftModulus F r M) = (M : ℤ) ^ 2 * v := by
      rw [hv, mul_right_comm, hm]
    change x - (r - a * (F.eval r / d)) = (liftModulus F r M : ℤ) * k at hk
    rw [← sub_add, hf] at hk
    change F.eval r = (M : ℤ) * d * u at hu
    refine ⟨v * k + b * u, ?_⟩
    linear_combination hu + A * hk + k * hA' + ((M : ℤ) * u) * he

/-- 通过整除检验后，提升的整个剩余类都满足原始同余和平方模数下的方程。 -/
theorem liftResidue_class (hM : 0 < M)
    (hf : (M : ℤ) * liftDivisor F r M ∣ F.eval r) :
    ((M : ℤ) ∣ x - r ∧ (M : ℤ) ^ 2 ∣ F.eval x) ↔
      (liftModulus F r M : ℤ) ∣ x - liftResidue F r M := by
  constructor
  · rintro ⟨h,hx⟩
    exact ((root_lift_iff hM h).mp hx).2
  · intro hx
    have hv : (M : ℤ) ∣ x - liftResidue F r M :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right M _)).trans hx
    have hm : (M : ℤ) ∣ F.eval r / liftDivisor F r M := by
      obtain ⟨u,hu⟩ := hf
      refine ⟨u, Int.ediv_eq_of_eq_mul_right (Int.natCast_ne_zero.mpr
        (liftDivisor_pos F r hM).ne') ?_⟩
      rw [hu, mul_comm (M : ℤ) ↑(liftDivisor F r M), mul_assoc]
    rw [liftResidue, ← sub_add] at hv
    have h := (dvd_add_left (dvd_mul_of_dvd_right hm _)).mp hv
    exact ⟨h, (root_lift_iff hM h).mpr ⟨hf,hx⟩⟩

theorem exists_root_lift_iff (F : Polynomial ℤ) (r : ℤ) (hM : 0 < M) :
    (∃ x : ℤ, (M : ℤ) ∣ x - r ∧ (M : ℤ) ^ 2 ∣ F.eval x) ↔
      (M : ℤ) * liftDivisor F r M ∣ F.eval r := by
  constructor
  · rintro ⟨x,h,hx⟩
    exact ((root_lift_iff hM h).mp hx).1
  · intro hf
    exact ⟨liftResidue F r M, (liftResidue_class hM hf).mpr (by rw [sub_self]; exact dvd_zero _)⟩

theorem root_lift_step (hM : 0 < M) (h : (M : ℤ) ∣ x - r) (hx : F.eval x = 0) :
    (M : ℤ) * liftDivisor F r M ∣ F.eval r ∧
      (liftModulus F r M : ℤ) ∣ x - liftResidue F r M :=
  (root_lift_iff hM h).mp (hx ▸ dvd_zero _)

/-- 导数与模数的最大公因数只依赖输入的剩余类。 -/
theorem liftDivisor_congr (F : Polynomial ℤ) (h : (M : ℤ) ∣ x - r) :
    liftDivisor F x M = liftDivisor F r M := by
  obtain ⟨z,hz⟩ := h.trans (sub_dvd_eval_sub x r F.derivative)
  unfold liftDivisor
  rw [sub_eq_iff_eq_add'.mp hz, Int.gcd_add_mul_left_left]

/-- 从 M = d u 换到 d uⁿ 后，同一整数与新模数的最大公因数仍为 d。 -/
private theorem gcd_scaled_power (A : ℤ) (hM : 0 < M) (n : ℕ) :
    let d := A.gcd M
    A.gcd (↑(d * (M / d) ^ n) : ℤ) = d := by
  simp only [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  let d := A.natAbs.gcd M
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hM
  have hc : (A.natAbs / d).Coprime ((M / d) ^ n) :=
    (Nat.coprime_div_gcd_div_gcd hd).pow_right n
  calc
    _ = (d * (A.natAbs / d)).gcd (d * (M / d) ^ n) := by
      rw [Nat.mul_div_cancel' (show d ∣ A.natAbs from Nat.gcd_dvd_left _ _)]
    _ = d := by rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

/-- 迭代 n 次的模数。 -/
noncomputable def liftPower (F : Polynomial ℤ) (r : ℤ) (M n : ℕ) : ℕ :=
  let d := liftDivisor F r M
  d * (M / d) ^ (2 ^ n)

/-- 每一步都由前一步给出的整数算出，不需要知道根。 -/
noncomputable def liftIter (F : Polynomial ℤ) (r : ℤ) (M : ℕ) : ℕ → ℤ
  | 0 => r
  | n + 1 => liftResidue F (liftIter F r M n) (liftPower F r M n)

theorem liftPower_zero (F : Polynomial ℤ) (r : ℤ) (M : ℕ) : liftPower F r M 0 = M := by
  simp only [liftPower, pow_zero, pow_one, Nat.mul_div_cancel' (liftDivisor_dvd F r M)]

theorem liftPower_pos (F : Polynomial ℤ) (r : ℤ) (hM : 0 < M) (n : ℕ) :
    0 < liftPower F r M n := by
  have hd := liftDivisor_pos F r hM
  have hu := Nat.div_pos (Nat.le_of_dvd hM (liftDivisor_dvd F r M)) hd
  exact Nat.mul_pos hd (pow_pos hu _)

theorem root_lift_iterate (hM : 0 < M) (h : (M : ℤ) ∣ x - r) (hx : F.eval x = 0) (n : ℕ) :
    (liftPower F r M n : ℤ) ∣ x - liftIter F r M n := by
  induction n with
  | zero => rwa [liftPower_zero, liftIter]
  | succ n ih =>
    have hd : liftDivisor F (liftIter F r M n) (liftPower F r M n) = liftDivisor F r M := by
      rw [← liftDivisor_congr F ih, liftPower, ← liftDivisor_congr F h]
      exact gcd_scaled_power _ hM _
    have hm : liftModulus F (liftIter F r M n) (liftPower F r M n) = liftPower F r M (n+1) := by
      rw [liftModulus, hd, liftPower, liftPower]
      dsimp only
      rw [Nat.mul_div_cancel_left _ (liftDivisor_pos F r hM), pow_succ, pow_mul, sq, mul_assoc]
    have hl := (root_lift_step (liftPower_pos F r hM n) ih hx).2
    rwa [hm, ← liftIter] at hl

/-- 高度上界小于提升后的模数时，直接恢复非负整数根。 -/
theorem root_lift_decode (hM : 0 < M) (h : (M : ℤ) ∣ x - r) (hx : F.eval x = 0)
    (n : ℕ) (h₀ : 0 ≤ x) (h₁ : x < liftPower F r M n) :
    x = liftIter F r M n % (liftPower F r M n : ℤ) := by
  have he : liftIter F r M n % (liftPower F r M n : ℤ) = x % (liftPower F r M n : ℤ) :=
    Int.modEq_iff_dvd.mpr (root_lift_iterate hM h hx n)
  rw [he, Int.emod_eq_of_lt h₀ h₁]

/-- 只要 d < M，n 步后的模数至少有 2ⁿ 个二进制位。 -/
theorem liftPower_lower (hd : liftDivisor F r M < M) (n : ℕ) :
    2 ^ (2 ^ n) ≤ liftPower F r M n := by
  have hM := Nat.zero_lt_of_lt hd
  have hp := liftDivisor_pos F r hM
  have hu : 2 ≤ M / liftDivisor F r M := by
    have he := Nat.mul_div_cancel' (liftDivisor_dvd F r M)
    by_contra! hh
    have ht := Nat.mul_le_mul_left (liftDivisor F r M) (show M / liftDivisor F r M ≤ 1 by omega)
    rw [he, mul_one] at ht
    omega
  exact (Nat.pow_le_pow_left hu _).trans (Nat.le_mul_of_pos_left _ hp)

theorem liftPower_unbounded (hd : liftDivisor F r M < M) (B : ℕ) :
    ∃ n : ℕ, B < liftPower F r M n :=
  ⟨B, lt_of_lt_of_le (lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self) (liftPower_lower hd B)⟩

/-- 不预先固定高度。输入的一个剩余类里至多有一个整数根，可以是负数。 -/
theorem root_lift_unique {y : ℤ} (hd : liftDivisor F r M < M)
    (h : (M : ℤ) ∣ x - r) (hx : F.eval x = 0)
    (h' : (M : ℤ) ∣ y - r) (hy : F.eval y = 0) : x = y := by
  have hM := Nat.zero_lt_of_lt hd
  obtain ⟨n,hn⟩ := liftPower_unbounded hd (x - y).natAbs
  have hv := dvd_sub (root_lift_iterate hM h hx n) (root_lift_iterate hM h' hy n)
  rw [sub_sub_sub_cancel_right] at hv
  by_contra hne
  exact (not_le.mpr hn) (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
    (Int.natCast_dvd.mp hv))

end Erdos677.Ray
