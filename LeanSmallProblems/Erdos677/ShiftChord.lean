module

public import LeanSmallProblems.Erdos677.ShiftMean

/-!
# 用区间两端约束乘积平衡点

把 u - w 分解为端点处的值的凸组合，再按符号分别使用分母的下界和上界。
-/

@[expose] public section
namespace Erdos677.ShiftChord
open Finset ShiftMean

variable {ι : Type*} {s : Finset ι} {u A B : ι → ℝ} {W C μ T L R : ℝ}

theorem point {v a w : ℝ} (ht : 0 < T) (hl : 0 < L) (ha : 0 < a)
    (hs : a ≤ L) (hb : T * L ≤ (T + R) * a) (hv : 0 ≤ v) (hv' : v ≤ T)
    (hw : 0 ≤ w) (hw' : w ≤ T) :
    (v - w) / a ≤ ((T + R) * (T - w) * v - T * w * (T - v)) / (T ^ 2 * L) := by
  apply (div_le_div_iff₀ ha (by positivity : 0 < T ^ 2 * L)).mpr
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg (sub_nonneg.mpr hw') hv),
    mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg ht.le hw) (sub_nonneg.mpr hv'))]

theorem chord {w : ℝ} (ha : ∀ i ∈ s, 0 < A i) (hb : ∀ i ∈ s, 0 < B i)
    (he : (∏ i ∈ s, A i) = ∏ i ∈ s, B i) (hc : 0 < C)
    (hd : ∀ i ∈ s, A i - B i = C * (W - u i))
    (hm : ∑ i ∈ s, u i = s.card * μ) (hs : s.Nonempty) (ht : 0 < T) (hl : 0 < L)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ T)
    (h : ∀ i ∈ s, A i ≤ L ∧ T * L ≤ (T + R) * A i)
    (hw : 0 ≤ w) (hw' : w ≤ T) (hw₀ : w ≤ W) :
    T ^ 2 * (w - μ) ≤ R * μ * (T - w) := by
  have h₁ : (∑ i ∈ s, (B i - A i) / A i) ≤
      ∑ i ∈ s, C * (((T + R) * (T - w) * u i - T * w * (T - u i)) / (T ^ 2 * L)) := by
    apply sum_le_sum
    intro i hi
    have h' : B i - A i = C * (u i - W) := by linarith only [hd i hi]
    rw [h',mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply (div_le_div_of_nonneg_right (sub_le_sub_left hw₀ (u i)) (ha i hi).le).trans
    exact point ht hl (ha i hi) (h i hi).1 (h i hi).2 (hu i hi).1 (hu i hi).2 hw hw'
  rw [← mul_sum,← sum_div,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,hm,
    sum_const,nsmul_eq_mul] at h₁
  have h₂ := nonneg_of_mul_nonneg_right ((compare hb ha he.symm).trans h₁) hc
  have h₃ := (le_div_iff₀ (by positivity : 0 < T ^ 2 * L)).mp h₂
  apply le_of_mul_le_mul_left _ (show 0 < (s.card : ℝ) by exact_mod_cast card_pos.mpr hs)
  linarith only [h₃]

theorem height {x y v : ℝ} (ht : 9 ≤ T) (hx : 4 * T ^ 2 ≤ x - T)
    (hy : T ^ 2 ≤ 4 * (y - T)) (hv : 0 ≤ v) (hv' : v ≤ T) :
    (x - v) * (y - v) ≤ x * y ∧ T * (x * y) ≤ (T + 5) * ((x - v) * (y - v)) := by
  have hx' : 0 < x - T := by nlinarith
  have hy' : 0 < y - T := by nlinarith
  have h : T ^ 3 ≤ (x - T) * (y - T) / 4 := by
    have hu := mul_le_mul hx hy (sq_nonneg T) hx'.le
    linarith only [hu,mul_le_mul_of_nonneg_right (show 4 * T ≤ T ^ 2 by nlinarith) (sq_nonneg T)]
  refine ⟨mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith),?_⟩
  have hh := mul_le_mul (show x - T ≤ x - v by linarith) (show y - T ≤ y - v by linarith)
    hy'.le (show 0 ≤ x - v by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ T + 5))
  linarith only [mul_le_mul_of_nonneg_right hx hy'.le,mul_le_mul_of_nonneg_left hy hx'.le,
    mul_pos hx' hy',h]

theorem gap {x y r t : ℝ} (ht : 9 ≤ T) (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ T)
    (hm : ∑ i ∈ s, u i = s.card * μ) (hm' : μ = (T - 1) / 3)
    (hn : ∃ i ∈ s, u i ≠ μ)
    (hx : 4 * T ^ 2 ≤ x - T) (hy : T ^ 2 ≤ 4 * (y - T)) (hr : T < r) (ht' : T < t)
    (hc : 0 < C) (hd : ∀ i ∈ s, (x - u i) * (y - u i) - (r - u i) * (t - u i) =
      C * (W - u i))
    (he : (∏ i ∈ s, ((x - u i) * (y - u i))) = ∏ i ∈ s, ((r - u i) * (t - u i))) :
    T - 1 < 3 * W ∧ 3 * W < T + 3 := by
  have hx' : T < x := by nlinarith
  have hy' : T < y := by nlinarith
  have ha (i) (hi : i ∈ s) : 0 < (x - u i) * (y - u i) :=
    mul_pos (sub_pos.mpr ((hu i hi).2.trans_lt hx')) (sub_pos.mpr ((hu i hi).2.trans_lt hy'))
  have hb (i) (hi : i ∈ s) : 0 < (r - u i) * (t - u i) :=
    mul_pos (sub_pos.mpr ((hu i hi).2.trans_lt hr)) (sub_pos.mpr ((hu i hi).2.trans_lt ht'))
  have hv : 0 < (r - μ) * (t - μ) :=
    mul_pos (sub_pos.mpr (by linarith)) (sub_pos.mpr (by linarith))
  have hw : μ < W := by
    apply lower ha hb he hc hd hm hv _ hn
    intro i hi hne
    have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (show 0 < r + t - μ - u i by linarith [(hu i hi).2])
    linarith only [hp]
  refine ⟨by linarith,?_⟩
  by_contra! h
  obtain ⟨i,hi,_⟩ := hn
  have hh := chord (w := (T + 3) / 3) ha hb he hc hd hm ⟨i,hi⟩
    (by linarith) (mul_pos (show 0 < x by linarith) (show 0 < y by linarith)) hu
    (fun j hj => height ht hx hy (hu j hj).1 (hu j hj).2) (by linarith) (by linarith) (by linarith)
  rw [hm'] at hh
  nlinarith only [ht,hh]

end Erdos677.ShiftChord
