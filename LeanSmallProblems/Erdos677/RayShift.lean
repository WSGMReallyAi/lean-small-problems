module

public import LeanSmallProblems.Erdos677.RayConvergent

/-!
# 任意平移平方的公共因子

先把恰好为零的常数项全部提取，再对剩余乘积取同余。
这同时处理原始中心平方、修正中心平方和任意有理平移。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap

/-- 任意有限因子族。零常数项提取后的指数由同一个集合决定。 -/
theorem extract_shift {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    {D u v a b : ℤ} (hd : D ≠ 0)
    (he : a * ∏ i ∈ S, (D * u + f i) = b * ∏ i ∈ S, (D * v + f i)) :
    let s := (S.filter (fun i ↦ f i = 0)).card
    D ∣ (b * v ^ s - a * u ^ s) * ∏ i ∈ S with f i ≠ 0, f i := by
  intro s
  let T := S.filter (fun i ↦ f i ≠ 0)
  let P (x : ℤ) := ∏ i ∈ T, (D * x + f i)
  have split (x : ℤ) : ∏ i ∈ S, (D * x + f i) = D ^ s * x ^ s * P x := by
    rw [← prod_filter_mul_prod_filter_not S (fun i ↦ f i = 0)]
    have hz : ∏ i ∈ S with f i = 0, (D * x + f i) = (D * x) ^ s := by
      rw [← show (∏ _i ∈ S with f _i = 0, D * x) = (D * x) ^ s from prod_const _]
      apply prod_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2, add_zero]
    rw [hz, mul_pow]
  rw [split, split] at he
  have eq : a * u ^ s * P u = b * v ^ s * P v := by
    apply mul_left_cancel₀ (pow_ne_zero s hd)
    linarith only [he]
  have h (x : ℤ) : P x ≡ ∏ i ∈ T, f i [ZMOD D] := by
    apply Int.ModEq.prod
    intro i _
    have hu := (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right D x)).add (Int.ModEq.refl (f i))
    rwa [zero_add] at hu
  rw [sub_mul]
  apply Int.modEq_iff_dvd.mp
  exact ((h u).mul_left (a * u ^ s)).symm.trans (eq ▸ (h v).mul_left (b * v ^ s))

def offsetAt (k : ℕ) (a b : ℤ) (i : ℕ) :=
  b - a * (2 * (i : ℤ) - k - 1) ^ 2

private lemma shifted_product (n k : ℕ) (a b : ℤ) :
    ∏ i ∈ Ioc 0 k, (a * (center n k : ℤ) ^ 2 - b + offsetAt k a b i) =
      (4 * a) ^ k * (prodI n k : ℤ) ^ 2 := by
  have h (i : ℕ) (hi : i ∈ Ioc 0 k) :
      a * (center n k : ℤ) ^ 2 - b + offsetAt k a b i =
      4 * a * ((n : ℤ) + i) * ((n : ℤ) + ((k + 1 - i : ℕ) : ℤ)) := by
    have hh : i ≤ k + 1 := by have := (mem_Ioc.mp hi).2; omega
    unfold offsetAt center
    push_cast [Nat.cast_sub hh]
    ring
  rw [prod_congr rfl h]
  have hp := congrArg (Nat.cast : ℕ → ℤ) (adjPair_prod n k)
  unfold adjPair at hp
  push_cast at hp
  simp only [prod_mul_distrib, prod_const, Nat.card_Ioc, Nat.sub_zero] at hp ⊢
  rw [← mul_pow]
  apply mul_left_cancel₀ (show (12 : ℤ) ^ k ≠ 0 by positivity)
  linarith only [congrArg (fun t ↦ (4 * a) ^ k * t) hp]

/-- D 可取任意非零公因数。A,B 取自真实的周期损失。 -/
theorem shifted_dvd {m n k : ℕ} (he : lcmInterval m k = lcmInterval n k)
    (a b : ℤ) {D u v : ℤ} (hd : D ≠ 0)
    (hx : a * (center m k : ℤ) ^ 2 - b = D * u)
    (hy : a * (center n k : ℤ) ^ 2 - b = D * v) :
    let f := offsetAt k a b
    let s := ((Ioc 0 k).filter (fun i ↦ f i = 0)).card
    D ∣ ((coef m n k : ℤ) ^ 2 * v ^ s - (coef n m k : ℤ) ^ 2 * u ^ s) *
      ∏ i ∈ Ioc 0 k with f i ≠ 0, f i := by
  apply extract_shift (Ioc 0 k) (offsetAt k a b) (a := (coef n m k : ℤ) ^ 2)
    (b := (coef m n k : ℤ) ^ 2) (u := u) (v := v) hd
  rw [← hx, ← hy, shifted_product, shifted_product]
  have h := congrArg (Nat.cast : ℕ → ℤ) ((exact_ratio m n k).mp he)
  push_cast at h
  rw [mul_left_comm, mul_comm ((coef n m k : ℤ) ^ 2), ← mul_pow, h]
  ring

/-- 两个不同平移读出的公共因子若有重合，该部分整除平移参数的行列式。 -/
theorem shared_shift {a b c d X D : ℤ} (ha : D ∣ a * X - b) (hc : D ∣ c * X - d) :
    D ∣ a * d - c * b := by
  have h := dvd_sub (ha.mul_left c) (hc.mul_left a)
  rwa [show c * (a * X - b) - a * (c * X - d) = a * d - c * b by ring] at h

end Erdos677.Ray
