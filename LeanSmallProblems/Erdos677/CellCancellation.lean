module

public import LeanSmallProblems.Erdos677.WindowCover

/-!
# 单格两端分别约分后的精确消去

若 xa = TU, yb = TV 且 U,V 互素，先独立约去 x,y 与 a,b 的公因数。
两组约分乘积的公共因子被第一组约分项之积吸收，因而不妨碍使用其和作为模数。
-/

@[expose] public section
namespace Erdos677.CellCancellation

variable {x y a b T U V q : ℕ}

private lemma mod_dist {a b q : ℕ} : a ≡ b [MOD q] ↔ q ∣ Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h,← Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem primitive_common (ha : a.Coprime b) : (x * a).gcd (y * b) ∣ x * y := by
  have h₁ : (x * a).gcd (y * b) ∣ x * y*a := by
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have h₂ : (x * a).gcd (y * b) ∣ x * y * b := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have ht := Nat.dvd_gcd h₁ h₂
  rwa [Nat.gcd_mul_left,ha.gcd_eq_one,mul_one] at ht

/-- 两组互素化后得到的公共因子与任一避开 xy 的模数互素。 -/
theorem primitive_mod (ha : a.Coprime b) (hc : U.Coprime V) (hq : q.Coprime (x * y))
    (h₁ : x * a = T * U) (h₂ : y * b = T * V) :
    x * a ≡ y * b [MOD q] ↔ q ∣ Nat.dist U V := by
  have h := primitive_common (x := x) (y := y) ha
  rw [h₁,h₂,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at h
  rw [mod_dist,h₁,h₂,Nat.dist_mul_left]
  exact ⟨(Nat.Coprime.of_dvd_right h hq).dvd_of_dvd_mul_left,fun hd ↦ dvd_mul_of_dvd_right hd _⟩

theorem primitive_sum (hx : x.Coprime y) (ha : a.Coprime b) (hc : U.Coprime V)
    (h₁ : x * a = T * U) (h₂ : y * b = T * V) (hq : q ∣ x + y) :
    q ∣ a + b ↔ q ∣ Nat.dist U V := by
  have hx' : q.Coprime x := Nat.Coprime.of_dvd_left hq (Nat.coprime_self_add_left.mpr hx.symm)
  have hy' : q.Coprime y := by
    rw [add_comm] at hq
    exact Nat.Coprime.of_dvd_left hq (Nat.coprime_self_add_left.mpr hx)
  have ht : y * b + x * b ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (by
    rw [← add_mul,add_comm y]
    exact dvd_mul_of_dvd_left hq _)
  rw [← primitive_mod ha hc (hx'.mul_right hy') h₁ h₂]
  constructor
  · intro h
    apply Nat.ModEq.add_right_cancel' (x * b)
    apply Nat.ModEq.trans _ ht.symm
    rw [← mul_add]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h x)
  · intro h
    apply hx'.dvd_of_dvd_mul_left
    rw [mul_add]
    exact Nat.modEq_zero_iff_dvd.mp (((h.add_right (x * b))).trans ht)

theorem reduce_products (hx : 0 < x) (ha : 0 < a)
    (h₁ : x * a = T * U) (h₂ : y * b = T * V) (hc : U.Coprime V) :
    ∃ w, x / x.gcd y * (a / a.gcd b) = w * U ∧ y / x.gcd y * (b / a.gcd b) = w * V := by
  let d := x.gcd y * a.gcd b
  have hd : 0 < d := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) (Nat.gcd_pos_of_pos_left _ ha)
  have hx' : d * (x / x.gcd y * (a / a.gcd b)) = T * U := by
    unfold d
    rw [mul_mul_mul_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),h₁]
  have hy' : d * (y / x.gcd y * (b / a.gcd b)) = T * V := by
    unfold d
    rw [mul_mul_mul_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),h₂]
  have ht := Nat.dvd_gcd (show d ∣ T * U from ⟨_,hx'.symm⟩) (show d ∣ T * V from ⟨_,hy'.symm⟩)
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at ht
  refine ⟨T/d,?_,?_⟩ <;> apply Nat.eq_of_mul_eq_mul_left hd
  · rw [hx',← mul_assoc,Nat.mul_div_cancel' ht]
  · rw [hy',← mul_assoc,Nat.mul_div_cancel' ht]

theorem factor_iff (hx : 0 < x) (ha : 0 < a) (hc : U.Coprime V)
    (h₁ : x * a = T * U) (h₂ : y * b = T * V) (hq : q ∣ (x + y) / x.gcd y) :
    q ∣ a / a.gcd b + b / a.gcd b ↔ q ∣ Nat.dist U V := by
  obtain ⟨w,hx',hy'⟩ := reduce_products hx ha h₁ h₂ hc
  rw [Nat.add_div_of_dvd_left (Nat.gcd_dvd_right _ _)] at hq
  exact primitive_sum (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hx))
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ ha)) hc hx' hy' hq

theorem cell_iff (hx : 0 < x) (_hy : 0 < y) (ha : 0 < a) (_hb : 0 < b)
    (_ht : 0 < T) (_hu : 0 < U) (_hv : 0 < V) (hc : U.Coprime V)
    (h₁ : x * a = T * U) (h₂ : y * b = T * V) :
    (x + y) / x.gcd y ∣ a / a.gcd b + b / a.gcd b ↔ (x + y) / x.gcd y ∣ Nat.dist U V :=
  factor_iff hx ha hc h₁ h₂ (dvd_refl _)

theorem cell_gcd (hx : 0 < x) (ha : 0 < a) (hc : U.Coprime V)
    (h₁ : x * a = T * U) (h₂ : y * b = T * V) :
    ((x + y) / x.gcd y).gcd (a / a.gcd b + b / a.gcd b) =
      ((x + y) / x.gcd y).gcd (Nat.dist U V) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((factor_iff hx ha hc h₁ h₂ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((factor_iff hx ha hc h₁ h₂ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))

section Signed
variable {A B : ℤ}

private lemma coprime_of_linear (hx : x.Coprime y) (hb : IsCoprime (q : ℤ) B)
    (hl : (q : ℤ) ∣ A * x + B * y) : q.Coprime x := by
  have hd := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q x)
  have h₁ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q x)
  have h₂ := (dvd_add_right (dvd_mul_of_dvd_right h₁ A)).mp (hd.trans hl)
  have hy := Int.natCast_dvd_natCast.mp
    ((hb.of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left h₂)
  exact ((Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ _) hx).eq_one_of_dvd hy)

theorem primitive_linear (hx : x.Coprime y) (ha : a.Coprime b) (hc : U.Coprime V)
    (h₁ : x * a = T * U) (h₂ : y * b = T * V)
    (hA : IsCoprime (q : ℤ) A) (hB : IsCoprime (q : ℤ) B)
    (hl : (q : ℤ) ∣ A * x + B * y) :
    (q : ℤ) ∣ B * a + A * b ↔ q ∣ Nat.dist U V := by
  have hx' := coprime_of_linear hx hB hl
  have hy' := coprime_of_linear hx.symm hA (show (q : ℤ) ∣ B * y + A * x by rwa [add_comm])
  rw [← primitive_mod ha hc (hx'.mul_right hy') h₁ h₂,
    show x * a ≡ y * b [MOD q] ↔ y * b ≡ x * a [MOD q] from
    ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩,
    Nat.modEq_iff_dvd]
  push_cast
  have he : (x : ℤ) * (B * a + A * b) =
      B * ((x : ℤ) * a - (y : ℤ) * b) + (A * x + B * y) * b := by ring
  have h := dvd_mul_of_dvd_left hl (b : ℤ)
  constructor
  · intro hd
    apply hB.dvd_of_dvd_mul_left
    rw [← dvd_add_left h,← he]
    exact dvd_mul_of_dvd_right hd _
  · intro hd
    apply hx'.isCoprime.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hd _) h

/-- 任意有符号权重。两权重分别与模数互素，模数可为线性组合的任意因子。 -/
theorem linear_iff (hx : 0 < x) (ha : 0 < a) (hc : U.Coprime V)
    (h₁ : x * a = T * U) (h₂ : y * b = T * V)
    (hA : IsCoprime (q : ℤ) A) (hB : IsCoprime (q : ℤ) B)
    (hl : (q : ℤ) ∣ A * ↑(x / x.gcd y) + B * ↑(y / x.gcd y)) :
    (q : ℤ) ∣ B * ↑(a / a.gcd b) + A * ↑(b / a.gcd b) ↔ q ∣ Nat.dist U V := by
  obtain ⟨w,hx',hy'⟩ := reduce_products hx ha h₁ h₂ hc
  exact primitive_linear (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hx))
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ ha)) hc hx' hy' hA hB hl

theorem difference_iff (hx : 0 < x) (ha : 0 < a) (hc : U.Coprime V)
    (h₁ : x * a = T * U) (h₂ : y * b = T * V)
    (hq : q ∣ Nat.dist (x / x.gcd y) (y / x.gcd y)) :
    q ∣ Nat.dist (a / a.gcd b) (b / a.gcd b) ↔ q ∣ Nat.dist U V := by
  have h := (mod_dist.mpr hq).symm
  rw [Nat.modEq_iff_dvd] at h
  have ht := linear_iff hx ha hc h₁ h₂
    (by rw [Int.isCoprime_iff_nat_coprime]; simp : IsCoprime (q : ℤ) 1)
    (by rw [Int.isCoprime_iff_nat_coprime]; simp : IsCoprime (q : ℤ) (-1))
    (by simpa only [one_mul,neg_one_mul,← sub_eq_add_neg] using h)
  rw [← mod_dist,Nat.modEq_iff_dvd]
  simpa only [one_mul,neg_one_mul,add_comm,sub_eq_add_neg] using ht

end Signed

end Erdos677.CellCancellation
