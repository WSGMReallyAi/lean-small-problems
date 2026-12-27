module

public import LeanSmallProblems.Erdos677.RaySecant

/-!
# 任意真实区间上，本原多项式余量与最小公倍数之差精确互换

仅需两个中心等式和 g t = G。互补平方不必是整数根。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Polynomial Period RatioGap PairedWindow

variable {m n k p q g t G A B M : ℕ}

def weight (k t : ℕ) := 2 ^ (k % 2) * (4 * t ^ 2) ^ (k / 2)

private theorem middle_eq (hx : center m k = p * g) :
    (p * g) ^ (k % 2) = 2 ^ (k % 2) * prodI (m + k / 2) (k % 2) := by
  rw [← hx]
  unfold center
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [h, prodI]
  · simp only [h,pow_one,prodI,add_zero,mul_one]
    omega

private theorem paired_eval (hx : center m k = p * g) (ht : g * t = G)
    {i : ℕ} (hi : i ∈ Ioc 0 (k / 2)) :
    (scaledPair k G p i).eval ((t : ℤ) ^ 2) =
      (4 * (t : ℤ) ^ 2) * ↑(pair m k i) := by
  have h₁ : 2 * i ≤ k + 1 := by rw [mem_Ioc] at hi; omega
  have h₂ : i ≤ k + 1 := by omega
  rw [scaledPair,eval_sub,eval_mul,eval_C,eval_C,eval_X, ← ht,Nat.cast_mul,
    mul_pow (g : ℤ), ← mul_assoc, ← mul_pow, ← Nat.cast_mul, ← hx]
  unfold center pair
  push_cast [Nat.cast_sub h₁,Nat.cast_sub h₂]
  ring

private theorem scaled_side (hx : center m k = p * g) (ht : g * t = G) (A : ℕ) :
    (g : ℤ) ^ (k % 2) * (C (↑(A * p ^ (k % 2) : ℕ) : ℤ) *
      (∏ i ∈ Ioc 0 (k / 2), scaledPair k G p i)).eval ((t : ℤ) ^ 2) =
        (weight k t : ℤ) * (A * (prodI m k : ℤ)) := by
  have he := congrArg (fun n : ℕ ↦ (n : ℤ)) (middle_eq hx)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [eval_mul,eval_C,eval_prod,prod_congr rfl (fun _ hi ↦ paired_eval hx ht hi),
    prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero, ← Nat.cast_prod,
    ← middle_product m k,weight]
  push_cast
  rw [mul_pow] at he
  linear_combination (A : ℤ) * (4 * (t : ℤ) ^ 2) ^ (k / 2) *
    (∏ i ∈ Ioc 0 (k / 2), (pair m k i : ℤ)) * he

theorem scaled_difference (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : g * t = G) (A B : ℕ) :
    (g : ℤ) ^ (k % 2) * (scaledRaw k A B p q G).eval ((t : ℤ) ^ 2) =
      (weight k t : ℤ) * ((B : ℤ) * prodI n k - (A : ℤ) * prodI m k) := by
  rw [scaledRaw, eval_sub, mul_sub, scaled_side hy ht, scaled_side hx ht,mul_sub]

def intervalWeight (m n k t : ℕ) :=
  weight k t * (coef n m k * loss m k)

private theorem same_loss (m n k : ℕ) :
    coef m n k * loss n k = coef n m k * loss m k := by
  let d := (loss n k).gcd (loss m k)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (loss_pos _ _)
  have h₁ : d * coef n m k = loss n k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : d * coef m n k = loss m k := by
    unfold d coef
    rw [Nat.gcd_comm (loss m k)]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [← mul_assoc,h₂,← mul_assoc,h₁,mul_comm]

/-- 显式给出两端的权重。未假设实际最小公倍数相同。 -/
theorem scaled_residual (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : g * t = G) :
    let A := coef n m k
    let B := coef m n k
    let c := (scaledRaw k A B p q G).content
    let F := scaledPoly k A B p q G
    (g : ℤ) ^ (k % 2) * c * F.eval (↑(t ^ 2 : ℕ) : ℤ) =
      (intervalWeight m n k t : ℤ) * ((↑(lcmInterval n k : ℕ) : ℤ) - lcmInterval m k) := by
  intro A B c F
  have hs := scaled_difference hx hy ht A B
  have he : B * loss n k = A * loss m k := same_loss m n k
  rw [← Period.recover n k, ← Period.recover m k, Nat.cast_mul, Nat.cast_mul, ← mul_assoc (B : ℤ),
    ← Nat.cast_mul, he] at hs
  have hc := congrArg (eval ((t : ℤ) ^ 2)) (scaledRaw k A B p q G).eq_C_content_mul_primPart
  rw [eval_mul,eval_C] at hc
  unfold c F scaledPoly
  rw [Nat.cast_pow,mul_assoc,← hc,hs,intervalWeight]
  unfold A
  push_cast
  ring

/-- 模数也可取零，此时得到两个精确等式的等价。 -/
theorem residual_transfer {u v : ℕ} {X Y : ℤ}
    (hu : 0 < u) (hv : 0 < v) (h : u * X.natAbs = v * Y.natAbs) (M : ℕ) :
    (M : ℤ) ∣ X ↔ (↑(u * M / (u * M).gcd v : ℕ) : ℤ) ∣ Y := by
  rw [Int.natCast_dvd, ← Nat.mul_dvd_mul_iff_left hu,h,Int.natCast_dvd]
  rcases M.eq_zero_or_pos with rfl | hm
  · simp [hv.ne']
  · have hh := cancel_secant (Nat.mul_pos hu hm) (Y.natAbs : ℤ) (v : ℤ)
    rwa [mul_comm (Y.natAbs : ℤ), ← Nat.cast_mul, Int.natCast_dvd_natCast, Int.natAbs_natCast,
      Int.natCast_dvd_natCast] at hh

noncomputable def contentWeight (k A B p q g G : ℕ) :=
  g ^ (k % 2) * (scaledRaw k A B p q G).content.natAbs

def transferred (u v M : ℕ) := u * M / (u * M).gcd v

theorem contentWeight_pos (hg : 0 < g) (hG : 0 < G) (hgap : A * p ^ k < B * q ^ k) :
    0 < contentWeight k A B p q g G := by
  have hz : (scaledRaw k A B p q G).eval 0 ≠ 0 := by
    rw [scaledRaw_zero]
    exact mul_ne_zero (sub_ne_zero.mpr (Int.ofNat_lt.mpr hgap).ne') (by positivity)
  rw [(scaledRaw k A B p q G).eq_C_content_mul_primPart, eval_mul, eval_C] at hz
  exact Nat.mul_pos (pow_pos hg _) (Int.natAbs_pos.mpr (left_ne_zero_of_mul hz))

theorem intervalWeight_pos (m n k : ℕ) (ht : 0 < t) : 0 < intervalWeight m n k t :=
  Nat.mul_pos (by unfold weight; positivity) (Nat.mul_pos (coef_pos _ _ _) (loss_pos _ _))

/-- 包括零模数在内的双向传递，模数不必互素。 -/
theorem residual_iff (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : g * t = G) (ht' : 0 < t)
    (hgap : coef n m k * p ^ k < coef m n k * q ^ k) (M : ℕ) :
    let A := coef n m k
    let B := coef m n k
    let F := scaledPoly k A B p q G
    let u := contentWeight k A B p q g G
    let v := intervalWeight m n k t
    (M : ℤ) ∣ F.eval (↑(t ^ 2 : ℕ) : ℤ) ↔
      lcmInterval m k ≡ lcmInterval n k [MOD transferred u v M] := by
  intro A B F u v
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hu := contentWeight_pos hg (show 0 < G from ht ▸ Nat.mul_pos hg ht') hgap
  have h := congrArg Int.natAbs (scaled_residual hx hy ht)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
  rw [Nat.modEq_iff_dvd]
  exact residual_transfer hu (intervalWeight_pos m n k ht') h M

end Erdos677.Ray
