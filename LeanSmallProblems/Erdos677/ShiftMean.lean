module

public import Mathlib

/-!
# 任意有限族的乘积平衡与严格均值间隔

两族分别为正，差为公共常数乘 (W - uᵢ)。
分母随 uᵢ 递减时，乘积相等迫使 W 严格超过平均数。
另一侧分母的相对变化给出上端点。
-/

@[expose] public section
namespace Erdos677.ShiftMean
open Finset Real

variable {ι : Type*} {s : Finset ι} {u A B : ι → ℝ} {W C μ T L V : ℝ}

theorem compare (ha : ∀ i ∈ s, 0 < A i) (hb : ∀ i ∈ s, 0 < B i)
    (he : (∏ i ∈ s, A i) = ∏ i ∈ s, B i) :
    0 ≤ ∑ i ∈ s, (A i - B i) / B i := by
  have ht := sum_le_sum (s := s) (f := fun i => log (A i / B i))
    (g := fun i => (A i - B i) / B i) (fun i hi => by
      rw [sub_div,div_self (hb i hi).ne']
      exact log_le_sub_one_of_pos (div_pos (ha i hi) (hb i hi)))
  rw [← log_prod (fun i hi => (div_pos (ha i hi) (hb i hi)).ne'),prod_div_distrib,he,
    div_self (prod_pos hb).ne',log_one] at ht
  exact ht

theorem lower (ha : ∀ i ∈ s, 0 < A i) (hb : ∀ i ∈ s, 0 < B i)
    (he : (∏ i ∈ s, A i) = ∏ i ∈ s, B i) (hc : 0 < C)
    (hd : ∀ i ∈ s, A i - B i = C * (W - u i))
    (hm : ∑ i ∈ s, u i = s.card * μ) (hv : 0 < V)
    (h : ∀ i ∈ s, u i ≠ μ → 0 < (μ - u i) * (B i - V))
    (hn : ∃ i ∈ s, u i ≠ μ) : μ < W := by
  by_contra! hw
  have hs : (∑ i ∈ s, (A i - B i) / B i) ≤ ∑ i ∈ s, C * ((μ - u i) / B i) := by
    refine sum_le_sum fun i hi => ?_
    rw [hd i hi,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc.le) (hb i hi).le
  rw [← mul_sum] at hs
  have hp := nonneg_of_mul_nonneg_right ((compare ha hb he).trans hs) hc
  have hh : (∑ i ∈ s, (μ - u i) / B i) < ∑ i ∈ s, (μ - u i) / V := by
    have h₀ i (hi : i ∈ s) (ht : u i ≠ μ) : (μ - u i) / B i < (μ - u i) / V :=
      (div_lt_div_iff₀ (hb i hi) hv).mpr (by linarith only [h i hi ht])
    obtain ⟨i,hi,ht⟩ := hn
    refine sum_lt_sum (fun j hj => ?_) ⟨i,hi,h₀ i hi ht⟩
    by_cases hj' : u j = μ
    · simp [hj']
    exact (h₀ j hj hj').le
  rw [← sum_div,sum_sub_distrib,hm,sum_const,nsmul_eq_mul,sub_self,zero_div] at hh
  exact hh.not_ge hp

theorem upper (ha : ∀ i ∈ s, 0 < A i) (hb : ∀ i ∈ s, 0 < B i)
    (he : (∏ i ∈ s, A i) = ∏ i ∈ s, B i) (hc : 0 < C)
    (hd : ∀ i ∈ s, A i - B i = C * (W - u i))
    (hm : ∑ i ∈ s, u i = s.card * μ) (hs : s.Nonempty) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hw : 0 ≤ W) (ht : 0 < T) (hl : 0 < L)
    (h : ∀ i ∈ s, A i ≤ L ∧ T * L ≤ (T + 1) * A i) :
    T * W ≤ (T + 1) * μ := by
  have h₁ : (∑ i ∈ s, (B i - A i) / A i) ≤
      ∑ i ∈ s, C * (((T + 1) * u i - T * W) / (T * L)) := by
    apply sum_le_sum
    intro i hi
    have he' : B i - A i = C * (u i - W) := by linarith only [hd i hi]
    rw [he',mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply (div_le_div_iff₀ (ha i hi) (by positivity : 0 < T * L)).mpr
    linarith only [mul_le_mul_of_nonneg_right (h i hi).2 (hu i hi),
      mul_le_mul_of_nonneg_left (h i hi).1 (mul_nonneg ht.le hw)]
  rw [← mul_sum,← sum_div,sum_sub_distrib,← mul_sum,hm,sum_const,nsmul_eq_mul] at h₁
  have h₂ := nonneg_of_mul_nonneg_right ((compare hb ha he.symm).trans h₁) hc
  have h₃ := (le_div_iff₀ (mul_pos ht hl)).mp h₂
  apply le_of_mul_le_mul_left _ (show 0 < (s.card : ℝ) by exact_mod_cast card_pos.mpr hs)
  linarith only [h₃]

theorem bound {x y t : ℝ} (ht : 0 ≤ t) (hu : t ≤ T) (hT : 1 ≤ T)
    (hx : 4 * T ^ 2 ≤ x) (hy : 4 * T ^ 2 ≤ y) :
    (x - t) * (y - t) ≤ x * y ∧
    T * (x * y) ≤ (T + 1) * ((x - t) * (y - t)) := by
  have h₀ : 2 * (T + 1) * t ≤ 4 * T ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ T + 1)]
  have hx' : 0 ≤ x := by nlinarith
  have hy' : 0 ≤ y := by nlinarith
  refine ⟨mul_le_mul (by linarith) (by linarith) (by nlinarith) hx',?_⟩
  linarith only [mul_le_mul_of_nonneg_right (h₀.trans hx) hy',
    mul_le_mul_of_nonneg_right (h₀.trans hy) hx',
    mul_nonneg (by linarith : 0 ≤ T + 1) (sq_nonneg t)]

theorem squeeze {x y r t : ℝ} (hT : 1 ≤ T) (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ T)
    (hm : ∑ i ∈ s, u i = s.card * μ) (hm' : 0 ≤ μ ∧ μ ≤ T)
    (hn : ∃ i ∈ s, u i ≠ μ)
    (hx : 4 * T ^ 2 ≤ x) (hy : 4 * T ^ 2 ≤ y) (hr : T < r) (ht : T < t)
    (hc : 0 < C) (hd : ∀ i ∈ s, (x - u i) * (y - u i) - (r - u i) * (t - u i) =
      C * (W - u i))
    (he : (∏ i ∈ s, ((x - u i) * (y - u i))) = ∏ i ∈ s, ((r - u i) * (t - u i))) :
    μ < W ∧ T * W ≤ (T + 1) * μ := by
  have hx' : T < x := by nlinarith
  have hy' : T < y := by nlinarith
  have ha (i) (hi : i ∈ s) : 0 < (x - u i) * (y - u i) :=
    mul_pos (sub_pos.mpr ((hu i hi).2.trans_lt hx')) (sub_pos.mpr ((hu i hi).2.trans_lt hy'))
  have hb (i) (hi : i ∈ s) : 0 < (r - u i) * (t - u i) :=
    mul_pos (sub_pos.mpr ((hu i hi).2.trans_lt hr)) (sub_pos.mpr ((hu i hi).2.trans_lt ht))
  have hv : 0 < (r - μ) * (t - μ) :=
    mul_pos (sub_pos.mpr (hm'.2.trans_lt hr)) (sub_pos.mpr (hm'.2.trans_lt ht))
  have hw : μ < W := by
    apply lower ha hb he hc hd hm hv _ hn
    intro i hi hne
    have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (show 0 < r + t - μ - u i by linarith [(hu i hi).2,hm'.2])
    linarith only [hp]
  have hp : 0 < T := by linarith
  obtain ⟨i,hi,_⟩ := hn
  exact ⟨hw,upper ha hb he hc hd hm ⟨i,hi⟩ (fun j hj => (hu j hj).1) (hm'.1.trans hw.le)
    hp (mul_pos (hp.trans hx') (hp.trans hy')) (fun j hj =>
      bound (hu j hj).1 (hu j hj).2 hT hx hy)⟩

end Erdos677.ShiftMean
