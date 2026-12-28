module

public import LeanSmallProblems.Erdos677.ContactInfinity

/-!
# 多项式在倒数坐标下的精确读数和离散性

整数 z 由两个多项式值相减给出。无论 z 是否为零，同一个闭条件都适用。
-/

@[expose] public section
namespace Erdos677.RootChart
open Finset Polynomial
noncomputable section

variable {s m n : ℕ}

def part (P : ℤ[X]) (u t : ℝ) : ℝ :=
  ∑ i ∈ P.support, (P.coeff i : ℝ) * u ^ (P.natDegree-i) * t ^ i

lemma edge (P : ℤ[X]) (t : ℝ) :
    part P 0 t = P.leadingCoeff * t ^ P.natDegree := by
  by_cases hp : P = 0
  · simp [hp,part]
  rw [part,sum_eq_single_of_mem _ (natDegree_mem_support_of_ne_zero hp)]
  · simp
  intro i hi hne
  have := le_natDegree_of_mem_supp _ hi
  rw [zero_pow (by omega : P.natDegree-i ≠ 0),mul_zero,zero_mul]

lemma at_value (P : ℤ[X]) (hm : 0 < m) (n : ℕ) :
    (m : ℝ) ^ P.natDegree * part P (1 / m) ((n : ℝ) / m) = ((P.eval (n : ℤ) : ℤ) : ℝ) := by
  rw [part,mul_sum,eval_eq_sum,sum_def,Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := le_natDegree_of_mem_supp _ hi
  have hp : (m : ℝ) ^ P.natDegree = (m : ℝ) ^ (P.natDegree-i) * m ^ i := by
    rw [← pow_add,Nat.sub_add_cancel h]
  push_cast
  rw [hp,div_pow,div_pow,one_pow]
  field_simp

def secant (s : ℕ) (x y : ℝ) : ℝ := ∑ i ∈ range s, x ^ i * y ^ (s-1-i)

lemma secant_mul (x y : ℝ) (s : ℕ) :
    secant s x y * (x-y) = x^s-y^s := geom_sum₂_mul x y s

lemma scale (s : ℕ) (x y t : ℝ) :
    secant s (t*x) (t*y) = t^(s-1) * secant s x y := by
  rw [secant,secant,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,
    Nat.add_sub_of_le (show i ≤ s-1 by have := mem_range.mp hi; omega)]

lemma same (hs : 0 < s) {x : ℝ} (hx : x ≠ 0) : secant s x x ≠ 0 := by
  have h : secant s x x = ∑ _ ∈ range s, x ^ (s-1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [← pow_add,Nat.add_sub_of_le (show i ≤ s-1 by have := mem_range.mp hi; omega)]
  rw [h,sum_const,card_range,nsmul_eq_mul]
  exact mul_ne_zero (by positivity) (pow_ne_zero _ hx)

/-- z = 0 时余式差为零，否则它的绝对值至少等于割线系数的绝对值。 -/
lemma discrete {M F S : ℝ} {z : ℤ} {N r : ℕ} (hm : 0 < M) (hr : r < N)
    (he : M ^ N * F * z = M ^ r * S) :
    S * max (|F| - |(1 / M) ^ (N-r) * S|) 0 = 0 := by
  have ht : F * (z : ℝ) = (1 / M) ^ (N-r) * S := by
    apply mul_left_cancel₀ (pow_ne_zero N hm.ne')
    rw [← mul_assoc,he,← mul_assoc,div_pow,one_pow,← mul_div_assoc,mul_one,
      ← show M ^ r = M ^ N / M ^ (N-r) from (eq_div_iff (by positivity)).mpr
        (by rw [← pow_add,Nat.add_sub_of_le hr.le])]
  by_cases hz : z = 0
  · have hh : S = 0 := (mul_eq_zero.mp (show M ^ r * S = 0 by rw [← he,hz]; simp)).resolve_left
      (pow_ne_zero _ hm.ne')
    rw [hh,zero_mul]
  have hone : (1:ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [← ht,abs_mul,max_eq_right (sub_nonpos.mpr (le_mul_of_one_le_right (abs_nonneg _) hone)),
    mul_zero]

end
end Erdos677.RootChart
