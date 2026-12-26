module

public import LeanSmallProblems.Erdos677.CenterRemoval

/-!
# 从任意对称子族和中心删项得到严格不等式

对称子族外的项并入系数，再约去两个系数的公因数。
奇长度时只留中心在外，得到含中心独占层平方和双窗口商的必要条件。
-/

@[expose] public section
namespace Erdos677.PairedWindow
open Finset Diagonal Period
open Alignment.Sieve

variable {m n k h d X A B : ℕ} {S : Finset ℕ}

def tail (a k C : ℕ) (S : Finset ℕ) :=
  (∏ i ∈ Ioc 0 (k / 2) \ S, pair a k i) * prodI (a+k / 2) (k%2) * C

theorem tail_eq (a C : ℕ) (hs : S ⊆ Ioc 0 (k / 2)) :
    (∏ i ∈ S, pair a k i) * tail a k C S = prodI a k * C := by
  rw [tail,← mul_assoc,← mul_assoc,mul_comm (∏ i ∈ S, _),prod_sdiff hs,middle_product]

theorem tail_pos (a : ℕ) (ha : 0 < A) (hs : S ⊆ Ioc 0 (k / 2)) :
    0 < tail a k A S := by
  have hp : 0 < prodI a k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  have ht := Nat.mul_pos hp ha
  rw [← tail_eq a A hs] at ht
  exact Nat.pos_of_mul_pos_left ht

theorem shift_lt (hm : m = n + d) (hx : X = m + n + k + 1) (hd : 0 < d)
    (hs : S ⊆ Ioc 0 k) (hne : S.Nonempty)
    (ha : 0 < A) (he : (∏ i ∈ S, pair m k i) * A = (∏ i ∈ S, pair n k i) * B) :
    A < B := by
  have ht : (∏ i ∈ S, pair n k i) < ∏ i ∈ S, pair m k i := by
    apply prod_lt_prod_of_nonempty₀ (fun _ hi ↦ pair_pos n (hs hi)) _ hne
    intro i hi
    rw [pair_shift hm hx (hs hi)]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hd (by omega))
  apply Nat.lt_of_mul_lt_mul_left (a := ∏ i ∈ S, pair n k i)
  rw [← he]
  exact Nat.mul_lt_mul_of_pos_right ht ha

theorem reduced_dvd (hm : m = n + d) (hx : X = m + n + k + 1) (hs : S ⊆ Ioc 0 k)
    (ha : 0 < A) (he : (∏ i ∈ S, pair m k i) * A = (∏ i ∈ S, pair n k i) * B) :
    A.gcd B * quotient d X n k S ∣ B - A := by
  let c := A.gcd B
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ ha
  have h₁ : c * (A/c) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : c * (B/c) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ht : (∏ i ∈ S, pair m k i) * (A/c) = (∏ i ∈ S, pair n k i) * (B/c) := by
    apply Nat.eq_of_mul_eq_mul_left hc
    rw [mul_left_comm,mul_left_comm c (∏ i ∈ S, pair n k i),h₁,h₂,he]
  have hq := Nat.mul_dvd_mul_left c (arbitrary_dvd hm hx hs ht)
  rwa [Nat.mul_sub,h₁,h₂] at hq

theorem cut (hm : m = n + d) (hx : X = m + n + k + 1) (hd : 0 < d)
    (hs : S ⊆ Ioc 0 (k / 2)) (hne : S.Nonempty) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) :
    let a := tail m k A S
    let b := tail n k B S
    a < b ∧ a.gcd b * quotient d X n k S ∣ b - a := by
  rw [← tail_eq m A hs,← tail_eq n B hs] at he
  have hh : S ⊆ Ioc 0 k := fun _ hi ↦ mem_Ioc.mpr (by have := mem_Ioc.mp (hs hi); omega)
  exact ⟨shift_lt hm hx hd hh hne (tail_pos m ha hs) he,
    reduced_dvd hm hx hh (tail_pos m ha hs) he⟩

theorem odd_cut (hm : m = n + d) (hx : X = m + n + (2 * h + 1) + 1)
    (hd : 0 < d) (hh : 0 < h) (ha : 0 < A)
    (he : prodI m (2 * h + 1) * A = prodI n (2 * h + 1) * B) :
    let a := (m + h + 1) * A
    let b := (n + h + 1) * B
    a < b ∧ a.gcd b * (Diagonal.residual d n (2 * h + 1) * Diagonal.residual X n (2 * h + 1) *
      centralPart m n h ^ 2) ∣ b - a := by
  have hl : (2 * h + 1)/2 = h := by omega
  have hs : Ioc 0 h ⊆ Ioc 0 ((2 * h + 1)/2) := by rw [hl]
  have ht := cut hm hx hd hs ⟨h,mem_Ioc.mpr ⟨hh,le_rfl⟩⟩ ha he
  simp only [tail,hl,sdiff_self,bot_eq_empty,prod_empty,one_mul,add_zero,
    show (2 * h + 1)%2 = 1 by omega,
    prodI,mul_one,quotient_odd hm hd hx] at ht
  exact ht

/-- 即使消去外侧所有项，正向和反向的商也保留下来。 -/
theorem cubic (hm : m = n + d) (hx : X = m + n + (2 * h + 1) + 1)
    (hd : 0 < d) (hh : 0 < h) (ha : 0 < A)
    (he : prodI m (2 * h + 1) * A = prodI n (2 * h + 1) * B) :
    middle m n h ^ 3 * (Diagonal.residual d n (2 * h + 1) * Diagonal.residual X n (2 * h + 1)) <
      (Nat.lcmUpto h) ^ 2 * ((B-A) * (n + h + 1)) := by
  obtain ⟨hl,ht⟩ := odd_cut hm hx hd hh ha he
  let g := middle m n h
  let r := Diagonal.residual d n (2 * h + 1) * Diagonal.residual X n (2 * h + 1)
  let u := centralPart m n h
  have hg : g ∣ ((m + h + 1)*A).gcd ((n + h + 1)*B) :=
    Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have hb : g * (r * u ^ 2) ≤ (n + h + 1)*B - (m + h + 1)*A :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.mul_dvd_mul_right hg _).trans ht)
  have hlt : g * (r * u ^ 2) < (B-A)*(n + h + 1) := by
    have hu := Nat.mul_lt_mul_of_pos_right (show n + h + 1 < m + h + 1 by omega) ha
    rw [Nat.sub_mul,mul_comm B,mul_comm A]
    omega
  have hf : g.gcd (Nat.lcmUpto h) * u = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  calc
    _ = (g.gcd (Nat.lcmUpto h))^2 * (g * (r * u^2)) := by
      change g^3*r = _
      rw [show g^3*r = g^2*(g*r) by ring]
      conv_lhs => lhs; arg 1; rw [← hf]
      ring
    _ ≤ (Nat.lcmUpto h)^2 * (g * (r * u^2)) := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.gcd_le_right _ (Nat.lcmUpto_pos _)) _)
    _ < _ := Nat.mul_lt_mul_of_pos_left hlt (pow_pos (Nat.lcmUpto_pos _) _)

theorem nonzero (hm : m = n + d) (hx : X = m + n + (2 * h + 1) + 1)
    (hd : 2 * h + 1 ≤ d) (hh : 0 < h)
    (hf : (Nat.lcmUpto h) ^ 2 * ((coef m n (2 * h + 1) - coef n m (2 * h + 1)) * (n + h + 1)) ≤
      middle m n h ^ 3 * (Diagonal.residual d n (2 * h + 1) * Diagonal.residual X n (2 * h + 1))) :
    0 < Nat.dist (gap m n (2 * h + 1)) (gap n m (2 * h + 1)) := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,HeightProbe.dist_zero_iff,exact_ratio]
  intro he
  exact hf.not_gt (cubic hm hx (by omega) hh (coef_pos _ _ _) he)

end Erdos677.PairedWindow
