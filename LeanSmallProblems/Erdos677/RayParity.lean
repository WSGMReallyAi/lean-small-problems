module

public import LeanSmallProblems.Erdos677.PairedWindow
public import LeanSmallProblems.Erdos677.Period
public import LeanSmallProblems.Erdos677.RatioGap

/-!
# 未平方的中心配对整除

每一对对称项的乘积乘上 -4 后模 g² 等于偏移平方。若有中间项，
先把它单独提出并约去 g，就能保留两个周期系数的一次差。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap PairedWindow

variable {m n k p q g : ℕ}

def offsetProduct (k : ℕ) : ℕ := ∏ i ∈ Ioc 0 (k / 2), (k + 1 - 2 * i) ^ 2

theorem offsetProduct_pos (k : ℕ) : 0 < offsetProduct k := by
  apply prod_pos
  intro i hi
  rw [mem_Ioc] at hi
  exact Nat.pow_pos (by omega)

private lemma pairs_mod (hx : center m k = p * g) :
    (-4 : ℤ) ^ (k / 2) * ↑(∏ i ∈ Ioc 0 (k / 2), pair m k i) ≡
      ↑(offsetProduct k) [ZMOD ↑(g ^ 2 : ℕ)] := by
  unfold offsetProduct
  rw [Nat.cast_prod, Nat.cast_prod, ← show (∏ _i ∈ Ioc 0 (k / 2), (-4 : ℤ)) =
    (-4 : ℤ) ^ (k / 2) by rw [prod_const, Nat.card_Ioc, Nat.sub_zero], ← prod_mul_distrib]
  apply Int.ModEq.prod
  intro i hi
  rw [mem_Ioc] at hi
  have hi₁ : 2 * i ≤ k + 1 := by omega
  have hi₂ : i ≤ k + 1 := by omega
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(p : ℤ) ^ 2, ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, mul_comm ((g : ℤ) ^ 2), ← mul_pow, ← Nat.cast_mul, ← hx]
  unfold pair center
  push_cast [Nat.cast_sub hi₁, Nat.cast_sub hi₂]
  ring

private lemma pairs_dvd {a b : ℕ} (hx : center m k = p * g) (hy : center n k = q * g)
    (he : (∏ i ∈ Ioc 0 (k / 2), pair m k i) * a =
      (∏ i ∈ Ioc 0 (k / 2), pair n k i) * b) :
    g ^ 2 ∣ (b - a) * offsetProduct k := by
  have h : offsetProduct k * a ≡ offsetProduct k * b [MOD g ^ 2] := by
    apply Int.natCast_modEq_iff.mp
    rw [Nat.cast_mul, Nat.cast_mul]
    refine ((pairs_mod hx).mul_right (a : ℤ)).symm.trans ?_
    rw [mul_assoc, ← Nat.cast_mul, he, Nat.cast_mul, ← mul_assoc]
    exact (pairs_mod hy).mul_right _
  rw [mul_comm, Nat.mul_sub]
  exact h.dvd'

theorem parity_even (hx : center m k = p * g) (hy : center n k = q * g)
    (he : lcmInterval m k = lcmInterval n k) (hk : Even k) :
    g ^ 2 ∣ (coef m n k - coef n m k) * offsetProduct k := by
  have h := (exact_ratio m n k).mp he
  rw [← middle_product m k, ← middle_product n k, Nat.even_iff.mp hk] at h
  simp only [prodI, mul_one] at h
  exact pairs_dvd hx hy h

theorem parity_odd (hx : center m k = p * g) (hy : center n k = q * g)
    (he : lcmInterval m k = lcmInterval n k) (hk : Odd k) :
    g ^ 2 ∣ (coef m n k * q - coef n m k * p) * offsetProduct k := by
  have h := (exact_ratio m n k).mp he
  have ho := Nat.odd_iff.mp hk
  rw [← middle_product m k, ← middle_product n k, ho] at h
  simp only [prodI, add_zero, mul_one] at h
  have h₁ : p * g = 2 * (m + k / 2 + 1) := by unfold center at hx; omega
  have h₂ : q * g = 2 * (n + k / 2 + 1) := by unfold center at hy; omega
  have hg : 0 < g := Nat.pos_of_mul_pos_left (show 0 < q * g by rw [h₂]; omega)
  apply pairs_dvd hx hy
  apply Nat.eq_of_mul_eq_mul_right hg
  rw [mul_assoc, mul_assoc (coef n m k), h₁, mul_assoc _ _ g, mul_assoc (coef m n k), h₂]
  linarith only [h]

end Erdos677.Ray
