module

public import LeanSmallProblems.Erdos677.RayDigit
public import LeanSmallProblems.Erdos677.GapDet

/-!
# 约化尺度的局部检验与真实缺额等价

无须先假设两段的最小公倍数相等。把奇数长度的正中项也并入周期系数，
约掉两侧的公因数，才能在全部允许模数上双向传递同余。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Alignment.Sieve Auxiliary

variable {m n k g p q D A B F G U V : ℕ}

private theorem digit_iff (hd : admissiblePower k g p q D)
    (hf : F.Coprime G) (hu : U.Coprime V)
    (he : sqUnit g k * F * U ≡ sqUnit g k * G * V +
      correction k g p q * F * U [MOD D]) :
    U ≡ V [MOD D] ↔ sqUnit g k * F ≡ sqUnit g k * G + correction k g p q * F [MOD D] := by
  constructor
  · intro h
    have hc : D.Coprime U := by
      apply Nat.coprime_of_dvd'
      intro r _ hr hr'
      exact (Nat.dvd_gcd hr' ((h.dvd_iff hr).mp hr')).trans hu.gcd_eq_one.dvd
    apply Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
    rw [add_mul]
    exact he.trans ((h.symm.mul_left _).add (Nat.ModEq.refl _))
  · intro h
    have hc : D.Coprime G := by
      apply Nat.coprime_of_dvd'
      intro r hpr hr hr'
      obtain ⟨j,hj⟩ := hd.2
      have hr₁ := hpr.dvd_of_dvd_pow (hr.trans hj)
      have hr₂ : r ∣ correction k g p q := (hr₁.mul_right _).mul_right _
      have hr₃ := (h.dvd_iff hr).mpr (dvd_add (hr'.mul_left _) (hr₂.mul_right _))
      have hr₄ := (Nat.Coprime.of_dvd_left hr (unit_coprime hd)).dvd_of_dvd_mul_left hr₃
      exact (Nat.dvd_gcd hr₄ hr').trans hf.gcd_eq_one.dvd
    apply Nat.ModEq.cancel_left_of_coprime ((unit_coprime hd).mul_right hc).gcd_eq_one
    have ht := (h.symm.mul_right U).trans he
    rw [add_mul] at ht
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) ht

def rayWeight (k A p : ℕ) := A * p ^ (k % 2)

def primitiveWeight (k A B p q : ℕ) :=
  rayWeight k A p / (rayWeight k A p).gcd (rayWeight k B q)

def digitTest (k A B p q g D : ℕ) : Prop :=
  let F := primitiveWeight k A B p q
  let G := primitiveWeight k B A q p
  sqUnit g k * F ≡ sqUnit g k * G + correction k g p q * F [MOD D]

theorem cancel_center {X Y : ℤ} (hf : 0 < rayWeight k A p)
    (he : X * ↑(A * U * p ^ (k % 2) : ℕ) = Y * ↑(B * V * q ^ (k % 2) : ℕ)) :
    X * ↑(primitiveWeight k A B p q * U : ℕ) =
    Y * ↑(primitiveWeight k B A q p * V : ℕ) := by
  let R := (rayWeight k A p).gcd (rayWeight k B q)
  have hr : 0 < R := Nat.gcd_pos_of_pos_left _ hf
  have hx : R * primitiveWeight k A B p q = rayWeight k A p :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : R * primitiveWeight k B A q p = rayWeight k B q := by
    unfold primitiveWeight
    rw [Nat.gcd_comm (rayWeight k B q)]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  apply mul_left_cancel₀ (show (R : ℤ) ≠ 0 by positivity)
  rw [mul_left_comm, mul_left_comm (R : ℤ) Y, ← Nat.cast_mul, ← Nat.cast_mul,
    ← mul_assoc, ← mul_assoc R, hx, hy, rayWeight, rayWeight,
    mul_right_comm A, mul_right_comm B]
  exact he

theorem gap_primitive (hx : center m k = p * g) (hy : center n k = q * g) :
    centeredProduct k g p * ↑(primitiveWeight k (coef n m k) (coef m n k) p q *
      gap n m k : ℕ) =
    centeredProduct k g q * ↑(primitiveWeight k (coef m n k) (coef n m k) q p *
      gap m n k : ℕ) := by
  have he : prodI m k * (coef n m k * gap n m k) =
      prodI n k * (coef m n k * gap m n k) := by
    rw [gap_product m n k, gap_product n m k, Nat.gcd_comm (loss n k),
      show common n m k = common m n k from Nat.gcd_comm _ _]
    ring
  have h₀ : 0 < p := Nat.pos_of_mul_pos_right (show 0 < p * g by
    rw [← hx]; unfold center; omega)
  have h₁ : 0 < rayWeight k (coef n m k) p :=
    Nat.mul_pos (coef_pos _ _ _) (pow_pos h₀ _)
  have h₂ := centered_pairs hx hy (paired_from_product hx hy he)
  exact cancel_center h₁ h₂

/-- 输入只有系数和中心表示。任何允许模数上的检验都与真实缺额同余等价。 -/
theorem digitTest_iff (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : q ≤ p) (hd : admissiblePower k g p q D) :
    digitTest k (coef n m k) (coef m n k) p q g D ↔ gap n m k ≡ gap m n k [MOD D] := by
  have h₃ := centered_digit hp hd (gap_primitive hx hy)
  rw [← mul_assoc, ← mul_assoc (sqUnit g k), ← mul_assoc (correction k g p q)] at h₃
  have h₀ : 0 < p := Nat.pos_of_mul_pos_right (show 0 < p * g by
    rw [← hx]; unfold center; omega)
  have h₁ : 0 < rayWeight k (coef n m k) p :=
    Nat.mul_pos (coef_pos _ _ _) (pow_pos h₀ _)
  have hc : (primitiveWeight k (coef n m k) (coef m n k) p q).Coprime
      (primitiveWeight k (coef m n k) (coef n m k) q p) := by
    unfold primitiveWeight
    rw [Nat.gcd_comm (rayWeight k (coef m n k) q)]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h₁)
  exact (digit_iff hd hc (gap_coprime n m k) h₃).symm

end Erdos677.Ray
