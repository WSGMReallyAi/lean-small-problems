module

public import LeanSmallProblems.Erdos677.RayTailExpand
public import LeanSmallProblems.Erdos677.RayTailNormalize
public import LeanSmallProblems.Erdos677.RayTailPrimitive

/-!
# 真实乘积多项式的联合模数分解

把每对偏移分别放大到统一分母。只用固定数据的正差与尺度条件，
在本原化之前便能分离出与模数互素的最高系数。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Polynomial

variable {k G p q A B D : ℕ}

private theorem rescale_pair {i : ℕ} (hi : i ∈ Ioc 0 (k / 2)) :
    C (sqUnit G k : ℤ) * scaledPair k G p i =
      C ((↑(k + 1 - 2 * i : ℕ) : ℤ) ^ 2) *
        (C (-(sqUnit G k : ℤ)) * X +
          C ((sqScale G k : ℤ) * (p : ℤ) ^ 2 * (offsetQuot k i : ℤ) ^ 2)) := by
  let T := G.gcd (offsetLcm k)
  have ht : (k + 1 - 2 * i) * offsetQuot k i = offsetLcm k :=
    Nat.mul_div_cancel' (Finset.dvd_lcm (f := fun j ↦ k + 1 - 2 * j) hi)
  have h₁ : T * reducedScale G k = G := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : T * offsetUnit G k = offsetLcm k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hv : offsetUnit G k * G = reducedScale G k * ((k + 1 - 2 * i) * offsetQuot k i) := by
    calc
      _ = offsetUnit G k * (T * reducedScale G k) := by rw [h₁]
      _ = reducedScale G k * (T * offsetUnit G k) := by ring
      _ = _ := by rw [ht,h₂]
  have ha : (sqUnit G k : ℤ) * ((p : ℤ) ^ 2 * (G : ℤ) ^ 2) =
      (↑(k + 1 - 2 * i : ℕ) : ℤ) ^ 2 *
        ((sqScale G k : ℤ) * (p : ℤ) ^ 2 * (offsetQuot k i : ℤ) ^ 2) := by
    rw [sqUnit, sqScale, Nat.cast_pow, Nat.cast_pow, mul_left_comm, ← mul_pow,
      ← Nat.cast_mul, hv]
    push_cast
    ring
  rw [scaledPair, mul_sub, ← map_mul, ha, map_mul, map_neg]
  ring

/-- 两边的乘积共享同一对固定放大因子。 -/
theorem rescale_prod (k G p : ℕ) :
    C ((sqUnit G k : ℤ) ^ (k / 2)) *
        (∏ i ∈ Ioc 0 (k / 2), scaledPair k G p i) =
      C (offsetProduct k : ℤ) * ∏ i ∈ Ioc 0 (k / 2),
        (C (-(sqUnit G k : ℤ)) * X +
          C ((sqScale G k : ℤ) * (p : ℤ) ^ 2 * (offsetQuot k i : ℤ) ^ 2)) := by
  have hc : C ((sqUnit G k : ℤ) ^ (k / 2)) =
      ∏ _i ∈ Ioc 0 (k / 2), (C (sqUnit G k : ℤ) : ℤ[X]) := by
    rw [prod_const, Nat.card_Ioc, Nat.sub_zero, map_pow]
  simp only [hc, offsetProduct, Nat.cast_prod, Nat.cast_pow, _root_.map_prod,
    ← prod_mul_distrib]
  exact prod_congr rfl fun _ hi ↦ rescale_pair hi

/-- 只需在首两项中约同一个因子，就可使用统一的余项定理。 -/
theorem tail_weights (hp : q ≤ p) (h : A * p ^ (k % 2) ≤ B * q ^ (k % 2)) :
    let α : ℤ := ↑(A * p ^ (k % 2) : ℕ)
    let β : ℤ := ↑(B * q ^ (k % 2) : ℕ)
    let r := budgetContent k A B p q
    β - α = (r : ℤ) * strippedDiff k A B p q ∧
    β * (q : ℤ) ^ 2 - α * (p : ℤ) ^ 2 = (r : ℤ) * signedSlope k A B p q := by
  intro α β r
  have h₀ : β - α = (r : ℤ) * strippedDiff k A B p q := by
    rw [← Nat.cast_mul, strippedDiff, Nat.mul_div_cancel'
      (show r ∣ residual k A B p q from Nat.gcd_dvd_left _ _),
      residual, Nat.cast_sub h]
  have h₁ : (r : ℤ) * strippedSlope k A B p q = α * ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) := by
    rw [← Nat.cast_mul, strippedSlope, Nat.mul_div_cancel'
      (show r ∣ A * p ^ (k % 2) * sqGap p q from Nat.gcd_dvd_right _ _),
      Nat.cast_mul, sqGap, Nat.cast_sub (Nat.pow_le_pow_left hp 2), Nat.cast_pow, Nat.cast_pow]
  exact ⟨h₀,by rw [signedSlope, mul_sub, ← mul_assoc, ← h₀, h₁]; ring⟩

/-- 一般的联合模数分解。只使用数论轮廓和不同位置的两两整除。 -/
theorem linearTail_of_profile (hk : 2 ≤ k) (hp : q ≤ p)
    (h : A * p ^ (k % 2) < B * q ^ (k % 2)) (hG : 0 < G)
    (hv : (strippedDiff k A B p q).gcd (sqScale G k ^ 2) =
      sqScale G k * (offsetMoment k).gcd (sqScale G k))
    (hd : ∀ i ∈ Ioc 0 (k / 2), ∀ j ∈ Ioc 0 (k / 2), i ≠ j →
      D ∣ offsetQuot k i * offsetQuot k j)
    (hc : D.Coprime (complementCoeff k G (strippedDiff k A B p q)))
    (hu : D.Coprime (sqUnit G k)) :
    let N := sqScale G k
    let K := complementCoeff k G (strippedDiff k A B p q)
    linearTail (scaledPoly k A B p q G) (reducedMod N K * D ^ 2)
      (pairRoot N K (offsetMoment k) D (signedSlope k A B p q)) := by
  intro N K
  let I := Ioc 0 (k / 2)
  let Y : ℤ[X] := C (-(sqUnit G k : ℤ)) * X
  let r := budgetContent k A B p q
  have hn : 0 < N := pow_pos (reducedScale_pos _ hG) _
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt h)
  have hI : I.Nonempty := ⟨1,mem_Ioc.mpr ⟨Nat.one_pos,by omega⟩⟩
  obtain ⟨h₀,h₁⟩ := tail_weights hp h.le
  obtain ⟨W,hw⟩ := weighted_tail_expand (N := N) Y hI hd h₀ h₁
  have ht := complement_clear hG (mul_one G) (coeff_from_profile hG hv)
  rw [one_pow, mul_one] at ht
  have hh : K.gcd N ∣ offsetMoment k :=
    (coeff_profile hG hv).dvd.trans (Nat.gcd_dvd_left _ _)
  have hco : N.Coprime (sqUnit G k) := ((scale_coprime G k).pow_left 2).pow_right 2
  obtain ⟨Q,hq,he⟩ := tail_normalize hn ht hco hu hc hh (signedSlope k A B p q) (I.card - 1) W
  have hδ : 0 < K.gcd N := Nat.gcd_pos_of_pos_right _ hn
  have ho := offsetProduct_pos k
  apply linearTail_of_proportional (a := (sqUnit G k : ℤ) ^ (k / 2))
    (b := (offsetProduct k : ℤ) * r * (N * (K.gcd N : ℤ))) (by positivity) _ hq
  unfold scaledRaw
  rw [mul_sub, mul_left_comm, rescale_prod, mul_left_comm (C (_ ^ _)), rescale_prod,
    mul_left_comm _ (C (offsetProduct k : ℤ)), mul_left_comm _ (C (offsetProduct k : ℤ)),
    ← mul_sub, hw]
  erw [he]
  simp only [map_mul, mul_assoc]
  rfl

/-- 固定方向与系数下直接验证，无需假定已有碰撞。 -/
theorem scaled_linearTail (hk : 2 ≤ k) (hp : q ≤ p)
    (h : A * p ^ (k % 2) < B * q ^ (k % 2)) (hd : usable k A B p q D) :
    linearTail (scaledPoly k A B p q (spanCap k A B p q))
      (jointMod k A B p q D) (jointRoot k A B p q D) := by
  have hr : 0 < residual k A B p q := Nat.sub_pos_of_lt h
  have hj : 0 < strippedDiff k A B p q :=
    Nat.div_pos (Nat.gcd_le_left _ hr) (Nat.gcd_pos_of_pos_left _ hr)
  have hG : 0 < spanCap k A B p q :=
    unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
  have hv := (unitCap_spec (I := A * B) hk (spanBudget_dvd k A B p q) hj).1.1.2
  exact linearTail_of_profile hk hp h hG hv hd.1.2 hd.2.1 hd.2.2

end Erdos677.Ray
