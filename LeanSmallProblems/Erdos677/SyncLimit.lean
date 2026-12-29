module

public import LeanSmallProblems.Erdos677.SyncCircle

/-!
# 两个极限量的非退化性

一个非零的整数步无法恰等于极限步，且两个位置对应的平方中心不是有理数。
两次都只需把等式传给同圆上一个不同的共轭根。
-/

@[expose] public section
namespace Erdos677.SyncLimit
open Polynomial SyncCircle

variable {x : ℝ} {k : ℕ} {u : ℚ} {a b h q : ℚ}

lemma step (hx : 1 < x) (hi : Irrational x) (hk : 0 < k) (hp : x ^ k = u)
    (ha : 0 < (a : ℝ)) (hh : 0 < (h : ℝ)) (hb : (h : ℝ) < b) (s : ℕ) :
    ((b : ℝ) - (a + (h : ℝ)) * x) * x ^ s ≠ (b : ℝ) - h - a * x := by
  intro he
  obtain ⟨z,hc,hm,hlt⟩ := circle (by linarith) hi hk hp
  have hz := transfer hc ((C b - (C a + C h) * X) * X ^ s - ((C b - C h) - C a * X))
    (by simpa [sub_eq_zero] using he)
  have hv : ((↑(b : ℝ) : ℂ) - ↑((a : ℝ) + h) * z) * z ^ s =
      ↑((b : ℝ) - h) - (↑(a : ℝ) : ℂ) * z := by simpa [sub_eq_zero] using hz
  have hm' := congrArg Complex.normSq hv
  rw [map_mul,map_pow,hm,distance hm,distance hm] at hm'
  have he' := congrArg (fun t : ℝ => t ^ 2) he
  rw [mul_pow,← pow_mul,mul_comm s 2,pow_mul] at he'
  have hs : 1 ≤ (x ^ 2) ^ s := one_le_pow₀ (by nlinarith)
  have hb' := hh.trans hb
  have hd := sub_pos.mpr hlt
  have hgen : 2 * (a : ℝ) * (b - (h : ℝ)) * (x - z.re) <
      2 * (a + (h : ℝ)) * b * (x - z.re) * (x ^ 2) ^ s := by
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (by positivity) hs)
    apply mul_lt_mul_of_pos_right _ hd
    nlinarith [mul_pos hh hb',mul_pos ha hh]
  nlinarith only [hm',he',hgen]

lemma square (hx : 1 < x) (hi : Irrational x) (hk : 0 < k) (hp : x ^ k = u)
    (ha : 0 < (a : ℝ)) (hb : (a : ℝ) * x ^ 2 < b) :
    ((b : ℝ) - a * x) ^ 2 ≠ (q : ℝ) * (1 - x) ^ 2 := by
  intro he
  obtain ⟨z,hc,hm,hlt⟩ := circle (by linarith) hi hk hp
  have hz := transfer hc ((C b - C a * X) ^ 2 - C q * (1 - X) ^ 2)
    (by simpa [sub_eq_zero] using he)
  have hv : ((↑(b : ℝ) : ℂ) - (↑(a : ℝ) : ℂ) * z) ^ 2 =
      (↑(q : ℝ) : ℂ) * (1 - z) ^ 2 := by simpa [sub_eq_zero] using hz
  have hab : (a : ℝ) < b := lt_trans (lt_mul_of_one_lt_right ha (by nlinarith)) hb
  have hq : (a : ℝ) * b < q := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (1 - x))
    nlinarith only [he,mul_pos (sub_pos.mpr hab) (sub_pos.mpr hb)]
  have hq' := (mul_pos ha (ha.trans hab)).trans hq
  have h1 : Complex.normSq (1 - z) = (1 - x) ^ 2 + 2 * (x - z.re) := by
    simpa using distance hm 1 1
  have hv' := congrArg (fun w : ℂ => ‖w‖) hv
  simp only [norm_pow,norm_mul,Complex.sq_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hq',h1,distance hm] at hv'
  nlinarith only [hv',he,mul_lt_mul_of_pos_right hq (sub_pos.mpr hlt)]

end Erdos677.SyncLimit
