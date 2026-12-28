module

public import Mathlib

/-!
# 把显式高度比较传递到曲线束成员

高度比较和映射次数是输入。先消去未知高度在误差项里的出现，
再使用基点总阶范围，区分平滑点和至多两条光滑分支的点。
-/

@[expose] public section
namespace Erdos677.AnchorHeight
open Finset Real
variable {x y c p q H T h J d r k s : ℝ}

theorem remove_max (hx : 0 ≤ x) (hc : 0 ≤ c)
    (he : |x - y| ≤ c * √(max x y)) : |x - y| ≤ c * (√x + c) := by
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hc
  rcases le_total y x with h|h
  · rw [max_eq_left h]
    linarith
  rw [max_eq_right h] at he ⊢
  have hy := hx.trans h
  have hh := (abs_le.mp he).1
  by_contra! ht
  have ht' := mul_lt_mul_of_pos_right ht (show 0 < √y by
    linarith [Real.sqrt_nonneg x])
  have ho := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x)
  nlinarith [Real.sq_sqrt hy, Real.sq_sqrt hx]

theorem rescale (hq : 0 < q) (hp : 0 < p) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (he : |H / q - T / p| ≤ c * √(max (H / q) (T / p))) :
    |T - p / q * H| ≤ (p / q) * (c * √q) * (√H + c * √q) := by
  have he' := remove_max (div_nonneg hH hq.le) hc he
  have hs : √(H / q) = √H / √q := Real.sqrt_div hH q
  have hq' : 0 < √q := by positivity
  have ht : T - p / q * H = -(p * (H / q - T / p)) := by field_simp; ring
  rw [ht, abs_neg,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left he' hp.le).trans
  rw [hs]
  have hqq := Real.sq_sqrt hq.le
  apply le_of_eq
  field_simp
  nlinarith [congrArg (fun v ↦ p * c * (√H + c * √q) * v) hqq]

theorem member (hq : 0 < q) (hp : 0 < p) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (he : |H / q - T / p| ≤ c * √(max (H / q) (T / p)))
    (hr : p / q = d - r / k) (hh : |h - T| ≤ J) :
    |h - (d - r / k) * H| ≤ J + (d - r / k) * (c * √q) * (√H + c * √q) := by
  rw [← hr, ← sub_add_sub_cancel h T (p / q * H)]
  exact (abs_add_le _ _).trans (add_le_add hh (rescale hq hp hc hH he))

theorem base_budget {ι : Type*} {S : Finset ι} {a b u : ι → ℕ} {D t : ℕ}
    (ht : ∑ i ∈ S, a i = D) (hu : (∑ i ∈ S, u i) + t = D)
    (hl : ∀ i ∈ S, u i ≤ b i) (hh : ∀ i ∈ S, b i + u i ≤ 2 * a i) :
    D ≤ (∑ i ∈ S, b i) + t ∧ (∑ i ∈ S, b i) ≤ D + t := by
  have ho := Finset.sum_le_sum hl
  have hi := Finset.sum_le_sum hh
  rw [sum_add_distrib,← Finset.mul_sum,ht] at hi
  omega

end Erdos677.AnchorHeight
