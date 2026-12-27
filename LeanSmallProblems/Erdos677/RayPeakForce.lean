module

public import LeanSmallProblems.Erdos677.RayPairAuto

/-!
# 真实尺度达到最高偏移层时，联合模数必保留该素数

对任意偏移公因子 D，实际尺度的约化偏移分母与 D 互素，
恰好等价于 D 在上限 G 处可用且与互补因子 t 互素。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k m n p q g G t D l : ℕ}

/-- 增大尺度时，偏移分母所失去的因子全部来自倍率 t。 -/
theorem offsetUnit_transfer (hgt : g * t = G) (k : ℕ) :
    offsetUnit G k ∣ offsetUnit g k ∧ offsetUnit g k ∣ t * offsetUnit G k := by
  have hg : g ∣ G := ⟨t,hgt.symm⟩
  refine ⟨Nat.div_dvd_div_left (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_gcd_of_dvd_left _ hg),?_⟩
  have hd : G.gcd (offsetLcm k) ∣ t * g.gcd (offsetLcm k) := by
    rw [← Nat.gcd_mul_left, mul_comm t g, hgt]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))
  apply (Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right g (offsetLcm_pos k))).mp
  rw [offsetUnit, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), ← mul_assoc, mul_comm _ t]
  have he : G.gcd (offsetLcm k) * offsetUnit G k = offsetLcm k :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  exact he.symm.dvd.trans (Nat.mul_dvd_mul_right hd _)

/-- 同时适用于任意多个达到最高偏移层的素数。 -/
theorem peak_usable_iff (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) (hd : pairFactor k D)
    (hgt : g * t = spanCap k (coef n m k) (coef m n k) p q) :
    D.Coprime (offsetUnit g k) ↔
      usable k (coef n m k) (coef m n k) p q D ∧ D.Coprime t := by
  let A := coef n m k
  let B := coef m n k
  let G := spanCap k A B p q
  let J := strippedDiff k A B p q
  let K := jointCoeff k A B p q
  obtain ⟨hu,hv⟩ := offsetUnit_transfer hgt k
  constructor
  · intro hc
    have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
    have hG : 0 < G :=
      unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
    have hh := (unitCap_spec (I := A * B) (by omega : 2 ≤ k) (spanBudget_dvd k A B p q)
      (stripped_pos hk hm he hx hy)).1.1.2
    have hj : sqScale g k ∣ J := by
      apply Dvd.dvd.trans _ (Nat.gcd_dvd_left J (sqScale g k ^ 2))
      unfold J A B
      rw [moment_exact hk hm he hx hy]
      exact dvd_mul_right _ _
    have hk' : sqUnit g k * (J / sqScale g k) = K * t ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < sqScale g k from pow_pos (reducedScale_pos k hg) _)
      rw [mul_left_comm, Nat.mul_div_cancel' hj]
      exact complement_clear hg hgt (coeff_from_profile hG hh)
    have hc' : (J / sqScale g k).Coprime (D ^ 2) :=
      (ZMod.isUnit_iff_coprime _ _).mp (collision_unit_square hk hm hd hc he hx hy).2.1
    have hK : D.Coprime (K * t ^ 2) := by
      rw [← hk']
      exact (hc.pow_right 2).mul_right
        (hc'.symm.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)))
    exact ⟨⟨hd,hK.of_dvd_right (dvd_mul_right _ _),(hc.of_dvd_right hu).pow_right 2⟩,
      hK.of_dvd_right ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left _ _))⟩
  · rintro ⟨hu,ht⟩
    have hc := hu.2.2.of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
    exact (ht.mul_right hc).of_dvd_right hv

/-- 任何未进入最大可用因子的单峰素数，均不能在真实尺度上达到最高层。 -/
theorem peak_force (hk : 4 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hl : l.Prime) (hd : pairFactor k l) (hu : ¬ l ∣ offsetUnit g k) :
    l ∣ usableTop k (coef n m k) (coef m n k) p q := by
  have hk' : 3 ≤ k := by omega
  obtain ⟨t,hgt⟩ := (span_necessary hk' hm he hx hy).1
  exact (usable_iff_dvd_top hk).mp
    ((peak_usable_iff hk' hm he hx hy hd hgt.symm).mp (hl.coprime_iff_not_dvd.mpr hu)).1

end Erdos677.Ray
