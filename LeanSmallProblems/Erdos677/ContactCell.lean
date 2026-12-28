module

public import LeanSmallProblems.Erdos677.Contact

/-!
# 同一组线性方程同时给出两侧的整除

把可能与格子共享素因子的系数换成基点的固定值。既不除以导数，
也不要求局部模数与导数互素。
-/

@[expose] public section
namespace Erdos677.ContactCell
open Finset Contact Packets Eliminate

variable {A B k i j m n q s : ℕ}

/-- 只保留乘子与模数共有的部分，对任意阶都成立。 -/
lemma strip {u v z : ℕ} (hq : 0 < q) (hu : q.gcd u ∣ v)
    (h : q ^ s ∣ u ^ s * z) : q ^ s ∣ v ^ s * z := by
  let g := q.gcd u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hc := (Nat.coprime_div_gcd_div_gcd hg).pow s s
  have he : g * (q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : g * (u/g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ht : (q/g)^s ∣ (u/g)^s * z := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero s hg.ne')).mp
    rwa [← mul_assoc,← mul_pow,← mul_pow,he,hf]
  have hd := mul_dvd_mul (pow_dvd_pow_of_dvd hu s) (hc.dvd_of_dvd_mul_left ht)
  change g^s * (q/g)^s ∣ _ at hd
  rwa [← mul_pow,he] at hd

def cofactor (k i A : ℕ) (x : ℤ) : ℤ :=
  A * ∏ t ∈ (Ioc 0 k).erase i, (x + t)

def weight (k i A : ℕ) : ℕ := (cofactor k i A (-(i : ℤ))).natAbs

lemma regular_left : Regular (fun x _ => cofactor k i A x) :=
  (Regular.const _).mul (Regular.prod _ (f := fun t x _ => x + t)
    (fun _ => .add .left (.const _)))

lemma regular_right : Regular (fun _ y => cofactor k i A y) :=
  (Regular.const _).mul (Regular.prod _ (f := fun t _ y => y + t)
    (fun _ => .add .right (.const _)))

lemma nonzero (ha : 0 < A) : cofactor k i A m ≠ 0 := by
  apply mul_ne_zero (by positivity)
  apply prod_ne_zero_iff.mpr
  intro t ht
  have := (mem_Ioc.mp (mem_erase.mp ht).2).1
  positivity

lemma weight_pos (ha : 0 < A) : 0 < weight k i A := by
  apply Int.natAbs_pos.mpr
  apply mul_ne_zero (by positivity)
  apply prod_ne_zero_iff.mpr
  intro t ht
  have := (mem_erase.mp ht).1
  omega

lemma replace (hq : q ∣ m + i) :
    q.gcd (cofactor k i A m).natAbs ∣ weight k i A := by
  let g := q.gcd (cofactor k i A m).natAbs
  have hg : (g : ℤ) ∣ (m : ℤ) + i := by
    exact_mod_cast (Nat.gcd_dvd_left q (cofactor k i A m).natAbs).trans hq
  have hm : (m : ℤ) ≡ -(i : ℤ) [ZMOD (g : ℤ)] := by
    rw [Int.modEq_iff_dvd,show -(i : ℤ) - m = -((m : ℤ)+i) by ring]
    exact dvd_neg.mpr hg
  have he : cofactor k i A m ≡ cofactor k i A (-(i : ℤ)) [ZMOD (g : ℤ)] :=
    (Int.ModEq.refl _).mul (Int.ModEq.prod fun t _ => hm.add (Int.ModEq.refl (t : ℤ)))
  exact Int.natCast_dvd.mp (he.dvd_iff.mp (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)))

lemma value (hi : i ∈ Ioc 0 k) :
    ((m : ℤ) - -(i : ℤ)) * cofactor k i A m = (prodI m k : ℤ) * A := by
  have hp : ∏ t ∈ Ioc 0 k, ((m : ℤ) + t) = (prodI m k : ℤ) := by
    clear hi
    induction k with
    | zero => simp [prodI]
    | succ k ih =>
      have hI := Ioc_add_succ 0 k
      simp only [zero_add] at hI
      rw [hI,prod_insert (by simp),ih,prodI]
      push_cast
      ring
  rw [← hp,← mul_prod_erase _ _ hi,cofactor]
  ring

theorem both {z : ℤ} (hb : 0 < B) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (he : prodI m k * A = prodI n k * B)
    (h : ((m : ℤ) - -(i : ℤ)) ^ s ∣ cofactor k j B n ^ s * z) :
    cell m n (i,j) ^ s ∣ weight k j B ^ s * z.natAbs ∧
    cell m n (i,j) ^ s ∣ weight k i A ^ s * z.natAbs := by
  have h₁ : cell m n (i,j) ∣ m+i := Nat.gcd_dvd_left _ _
  have h₂ : cell m n (i,j) ∣ n+j := Nat.gcd_dvd_right _ _
  have hq : 0 < cell m n (i,j) :=
    Nat.gcd_pos_of_pos_left _ (Nat.add_pos_right _ (mem_Ioc.mp hi).1)
  have hh : ((n : ℤ) - -(j : ℤ)) ^ s ∣ cofactor k i A m ^ s * z := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero s (nonzero (k := k) (i := j) (m := n) hb))).mp
    have hv : ((m : ℤ) - -(i : ℤ)) * cofactor k i A m =
        ((n : ℤ) - -(j : ℤ)) * cofactor k j B n := by
      rw [value hi,value hj]
      exact_mod_cast he
    rw [← mul_pow,mul_comm,← hv,mul_pow,mul_left_comm (cofactor k j B n ^ s),
      mul_comm _ (cofactor k i A m ^ s)]
    exact mul_dvd_mul_left _ h
  constructor
  · apply strip hq (replace h₂)
    apply (pow_dvd_pow_of_dvd h₁ s).trans
    simpa only [sub_neg_eq_add,← Nat.cast_add,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
  apply strip hq (replace h₁)
  apply (pow_dvd_pow_of_dvd h₂ s).trans
  simpa only [sub_neg_eq_add,← Nat.cast_add,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh

end Erdos677.ContactCell
