module

public import LeanSmallProblems.Erdos677.RayCap

/-!
# 用尺度的互补因子固定同余模数

G 是给定方向的尺度整除上界。对 g t = G，以 x = t² 为未知量，
把随 g 变化的矩同余等价改写成模数固定的二次同余。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k g G t x y J K B A p q m n C : ℕ}

def complementCoeff (k G J : ℕ) := offsetLcm k ^ 2 * J / G ^ 2

theorem scale_clear (k x : ℕ) (hg : 0 < g) :
    sqScale g k ∣ x ↔ g ^ 2 ∣ offsetLcm k ^ 2 * x := by
  let D := g.gcd (offsetLcm k)
  have hd : 0 < D := Nat.gcd_pos_of_pos_left _ hg
  have hw : D * reducedScale g k = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : D * offsetUnit g k = offsetLcm k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc := ((scale_coprime g k).pow_left 2).pow_right 2
  have hw₂ : D ^ 2 * reducedScale g k ^ 2 = g ^ 2 := by rw [← mul_pow, hw]
  rw [← hw₂, ← hv, mul_pow, mul_assoc, Nat.mul_dvd_mul_iff_left (pow_pos hd 2)]
  exact ⟨fun h ↦ dvd_mul_of_dvd_right h _, hc.dvd_of_dvd_mul_left⟩

theorem scale_transport (k x : ℕ) (hg : 0 < g) (ht : 0 < t) (he : g * t = G) :
    sqScale g k ∣ x ↔ sqScale G k ∣ t ^ 2 * x := by
  subst G
  rw [scale_clear _ _ hg, scale_clear _ _ (Nat.mul_pos hg ht), mul_pow,
    mul_comm (g ^ 2), mul_left_comm (offsetLcm k ^ 2) (t ^ 2),
    Nat.mul_dvd_mul_iff_left (pow_pos ht 2)]

theorem complement_clear (hg : 0 < g) (he : g * t = G)
    (hK : G ^ 2 * K = offsetLcm k ^ 2 * J) :
    sqUnit g k * J = sqScale g k * (K * t ^ 2) := by
  let D := g.gcd (offsetLcm k)
  have hd : 0 < D := Nat.gcd_pos_of_pos_left _ hg
  have hw : D * reducedScale g k = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : D * offsetUnit g k = offsetLcm k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  apply mul_left_cancel₀ (pow_pos hd 2).ne'
  unfold sqUnit sqScale
  rw [← mul_assoc, ← mul_pow, hv, ← hK, ← he,
    ← mul_assoc (D ^ 2) (reducedScale g k ^ 2), ← mul_pow D (reducedScale g k), hw]
  ring

/-- 右边的模数、一次项及二次项系数全部与未知尺度 g 无关。 -/
theorem complement_iff (hg : 0 < g) (ht : 0 < t) (he : g * t = G)
    (hK : G ^ 2 * K = offsetLcm k ^ 2 * J) (B : ℕ) :
    sqScale g k ^ 2 ∣ sqUnit g k * J + sqScale g k * B ↔
      sqScale G k ∣ t ^ 2 * (K * t ^ 2 + B) := by
  have hw : 0 < sqScale g k := pow_pos (reducedScale_pos _ hg) _
  rw [complement_clear hg he hK, ← mul_add, sq, Nat.mul_dvd_mul_iff_left hw]
  exact scale_transport _ _ hg ht he

theorem coeff_from_profile (hg : 0 < G)
    (hv : J.gcd (sqScale G k ^ 2) = sqScale G k * (offsetMoment k).gcd (sqScale G k)) :
    G ^ 2 * complementCoeff k G J = offsetLcm k ^ 2 * J := by
  apply Nat.mul_div_cancel'
  apply (scale_clear _ _ hg).mp
  have h := Nat.gcd_dvd_left J (sqScale G k ^ 2)
  rw [hv] at h
  exact (dvd_mul_right _ _).trans h

theorem coeff_profile (hg : 0 < G)
    (hv : J.gcd (sqScale G k ^ 2) = sqScale G k * (offsetMoment k).gcd (sqScale G k)) :
    (complementCoeff k G J).gcd (sqScale G k) = (offsetMoment k).gcd (sqScale G k) := by
  have hw : 0 < sqScale G k := pow_pos (reducedScale_pos _ hg) _
  have h₁ := complement_clear hg (mul_one G) (coeff_from_profile hg hv)
  rw [one_pow, mul_one] at h₁
  have hc : (sqUnit G k).Coprime (sqScale G k ^ 2) :=
    (((scale_coprime G k).symm.pow_left 2).pow_right 2).pow_right 2
  apply mul_left_cancel₀ hw.ne'
  rw [← Nat.gcd_mul_left, ← h₁, ← sq, hc.gcd_mul_left_cancel, hv]

/-- 原题碰撞与任意满足轮廓等式的整除上界。 -/
theorem collision_complement (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : 0 < t) (hgt : g * t = G)
    (hv : (strippedDiff k (coef n m k) (coef m n k) p q).gcd (sqScale G k ^ 2) =
      sqScale G k * (offsetMoment k).gcd (sqScale G k)) :
    let A := coef n m k
    let B := coef m n k
    sqScale G k ∣ t ^ 2 * (complementCoeff k G (strippedDiff k A B p q) * t ^ 2 +
      strippedSlope k A B p q * offsetMoment k) := by
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hG : 0 < G := hgt ▸ Nat.mul_pos hg ht
  intro A B
  apply (complement_iff hg ht hgt (coeff_from_profile hG hv) _).mp
  rw [← mul_assoc (sqScale g k)]
  exact moment_test hk hm he hx hy

end Erdos677.Ray
