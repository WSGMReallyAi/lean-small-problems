module

public import LeanSmallProblems.Erdos677.RayParity

/-!
# 用偏移的最小公倍数约化中心公因数

设 T 为全部正偏移的最小公倍数，g = wD，T = vD，且 w 与 v 互素。
对每一对先乘 (T / τᵢ)²，再抽去 D²。每一项都同余于 v²，
故整段乘积中的偏移因子可在模 w² 下消去。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap PairedWindow

variable {m n k p q g : ℕ}

def offsetLcm (k : ℕ) : ℕ :=
  (Ioc 0 (k / 2)).lcm (fun i ↦ k + 1 - 2 * i)

def reducedScale (g k : ℕ) : ℕ := g / g.gcd (offsetLcm k)

theorem offsetLcm_pos (k : ℕ) : 0 < offsetLcm k := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  rw [mem_Ioc] at hi
  omega

theorem reducedScale_pos (k : ℕ) (hg : 0 < g) : 0 < reducedScale g k :=
  Nat.div_pos (Nat.gcd_le_left _ hg) (Nat.gcd_pos_of_pos_left _ hg)

def offsetUnit (g k : ℕ) := offsetLcm k / g.gcd (offsetLcm k)

def offsetQuot (k i : ℕ) := offsetLcm k / (k + 1 - 2 * i)

def centeredProduct (k g r : ℕ) : ℤ :=
  ∏ i ∈ Ioc 0 (k / 2), ((offsetUnit g k : ℤ) ^ 2 -
    ((r : ℤ) * reducedScale g k * offsetQuot k i) ^ 2)

theorem scale_coprime (g k : ℕ) : (reducedScale g k).Coprime (offsetUnit g k) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (offsetLcm_pos k))

theorem centered_pairs {a b : ℕ} (hx : center m k = p * g) (hy : center n k = q * g)
    (he : (∏ i ∈ Ioc 0 (k / 2), pair m k i) * a =
      (∏ i ∈ Ioc 0 (k / 2), pair n k i) * b) :
    centeredProduct k g p * a = centeredProduct k g q * b := by
  let S := Ioc 0 (k / 2)
  let D := g.gcd (offsetLcm k)
  let w := reducedScale g k
  let v := offsetLcm k / D
  let t (i : ℕ) := offsetLcm k / (k + 1 - 2 * i)
  have hd : 0 < D := Nat.gcd_pos_of_pos_right _ (offsetLcm_pos k)
  have hw : w * D = g := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hv : v * D = offsetLcm k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  let f (r i : ℕ) : ℤ := (v : ℤ) ^ 2 - ((r : ℤ) * w * t i) ^ 2
  let P (r : ℕ) := ∏ i ∈ S, f r i
  let L := ∏ i ∈ S, (-4 : ℤ) * (t i : ℤ) ^ 2
  have split (x r : ℕ) (h : center x k = r * g) :
      ((D : ℤ) ^ 2) ^ S.card * P r = L * ↑(∏ i ∈ S, pair x k i) := by
    unfold P L
    rw [← prod_const, ← prod_mul_distrib, Nat.cast_prod, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have ht : (k + 1 - 2 * i) * t i = offsetLcm k :=
      Nat.mul_div_cancel' (Finset.dvd_lcm (f := fun j ↦ k + 1 - 2 * j) hi)
    have hδ : (v : ℤ) * D = ↑(k + 1 - 2 * i : ℕ) * (t i : ℤ) := by
      exact_mod_cast hv.trans ht.symm
    have hγ : (r : ℤ) * w * D = ↑(center x k) := by
      rw [mul_assoc, ← Nat.cast_mul, hw, h, Nat.cast_mul]
    have hi' := (mem_Ioc.mp hi).2
    have hi₁ : 2 * i ≤ k + 1 := by omega
    have hi₂ : i ≤ k + 1 := by omega
    calc
      _ = ((v : ℤ) * D) ^ 2 - ((r : ℤ) * w * D) ^ 2 * (t i : ℤ) ^ 2 := by
        unfold f
        ring
      _ = _ := by
        rw [hδ, hγ]
        unfold center pair
        push_cast [Nat.cast_sub hi₁, Nat.cast_sub hi₂]
        ring
  have eq : P p * (a : ℤ) = P q * (b : ℤ) := by
    apply mul_left_cancel₀ (show ((D : ℤ) ^ 2) ^ S.card ≠ 0 by positivity)
    rw [← mul_assoc, split _ _ hx, mul_assoc, ← Nat.cast_mul, he, Nat.cast_mul,
      ← mul_assoc, ← split _ _ hy, mul_assoc]
  exact eq

/-- 未消去中间项系数之前的一般配对积判据。 -/
theorem reduced_pairs {a b : ℕ} (hx : center m k = p * g) (hy : center n k = q * g)
    (he : (∏ i ∈ Ioc 0 (k / 2), pair m k i) * a =
      (∏ i ∈ Ioc 0 (k / 2), pair n k i) * b) :
    a ≡ b [MOD reducedScale g k ^ 2] := by
  let S := Ioc 0 (k / 2)
  let v := offsetUnit g k
  let w := reducedScale g k
  let t := offsetQuot k
  let f (r i : ℕ) : ℤ := (v : ℤ) ^ 2 - ((r : ℤ) * w * t i) ^ 2
  let P (r : ℕ) := ∏ i ∈ S, f r i
  have hc : w.Coprime v := scale_coprime g k
  have eq : P p * (a : ℤ) = P q * (b : ℤ) := centered_pairs hx hy he
  have key (r : ℕ) : P r ≡ ↑((v ^ 2) ^ S.card : ℕ) [ZMOD ↑(w ^ 2 : ℕ)] := by
    rw [Nat.cast_pow, Nat.cast_pow, ← prod_const]
    apply Int.ModEq.prod
    intro i _
    apply Int.modEq_iff_dvd.mpr
    refine ⟨((r : ℤ) * t i) ^ 2, ?_⟩
    unfold f
    push_cast
    ring
  apply Nat.ModEq.cancel_left_of_coprime (((hc.pow_left 2).pow_right 2).pow_right S.card).gcd_eq_one
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_mul, Nat.cast_mul]
  refine ((key p).mul_right (a : ℤ)).symm.trans ?_
  rw [eq]
  exact (key q).mul_right _

private lemma mid (h : center m k = p * g) :
    2 ^ (k % 2) * prodI (m + k / 2) (k % 2) = p ^ (k % 2) * g ^ (k % 2) := by
  rw [← mul_pow]
  rcases Nat.mod_two_eq_zero_or_one k with h₀ | h₁
  · simp [h₀, prodI]
  · simp only [h₁, prodI, add_zero, mul_one, pow_one]
    unfold center at h
    omega

theorem paired_from_product {A B : ℕ} (hx : center m k = p * g) (hy : center n k = q * g)
    (he : prodI m k * A = prodI n k * B) :
    (∏ i ∈ Ioc 0 (k / 2), pair m k i) * (A * p ^ (k % 2)) =
    (∏ i ∈ Ioc 0 (k / 2), pair n k i) * (B * q ^ (k % 2)) := by
  rw [← middle_product m k, ← middle_product n k] at he
  have hg : 0 < g := Nat.pos_of_mul_pos_left (show 0 < q * g by rw [← hy]; unfold center; omega)
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hg (k % 2))
  rw [mul_assoc, mul_assoc A, ← mid hx, mul_assoc _ _ (g ^ _), mul_assoc B, ← mid hy]
  linarith only [congrArg (fun z ↦ z * 2 ^ (k % 2)) he]

theorem reduced_mod_of_product {A B : ℕ} (hx : center m k = p * g) (hy : center n k = q * g)
    (he : prodI m k * A = prodI n k * B) :
    A * p ^ (k % 2) ≡ B * q ^ (k % 2) [MOD reducedScale g k ^ 2] := by
  exact reduced_pairs hx hy (paired_from_product hx hy he)

theorem reduced_mod (hx : center m k = p * g) (hy : center n k = q * g)
    (he : lcmInterval m k = lcmInterval n k) :
    coef n m k * p ^ (k % 2) ≡ coef m n k * q ^ (k % 2) [MOD reducedScale g k ^ 2] :=
  reduced_mod_of_product hx hy ((exact_ratio m n k).mp he)

theorem reduced_even (hx : center m k = p * g) (hy : center n k = q * g)
    (he : lcmInterval m k = lcmInterval n k) (hk : Even k) :
    reducedScale g k ^ 2 ∣ coef m n k - coef n m k := by
  simpa only [Nat.even_iff.mp hk, pow_zero, mul_one] using (reduced_mod hx hy he).dvd'

theorem reduced_odd (hx : center m k = p * g) (hy : center n k = q * g)
    (he : lcmInterval m k = lcmInterval n k) (hk : Odd k) :
    reducedScale g k ^ 2 ∣ coef m n k * q - coef n m k * p := by
  simpa only [Nat.odd_iff.mp hk, pow_one] using (reduced_mod hx hy he).dvd'

end Erdos677.Ray
