module

public import LeanSmallProblems.TopKVoting.SparseEdges

/-! # The weighted degree moment of disjoint active sets -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseDegree
open SparseGreedy SparseRegions SparseEdges

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

def secondMoment (S : A → Finset V) (x : A → ℝ) := ∑ a, x a * (away S x a)^2

omit [Fintype V] in
theorem moment (hx : ∀ a, 0 ≤ x a) {r : ℝ}
    (hr : ∀ a b, Disjoint (S a) (S b) → 0 < x a → 0 < x b →
      away S x a + away S x b ≤ r) :
    2 * secondMoment S x ≤ r * edges S x := by
  classical
  let F (a b : A) := (x a * (if Disjoint (S b) (S a) then x b else 0))
  have fe (a : A) : ∑ b, F a b = x a * away S x a := by simp only [F,← mul_sum,away]
  have he (a b) : F a b * away S x a + F b a * away S x b ≤ r * F a b := by
    rcases (hx a).eq_or_lt with ha|ha
    · simp [F,← ha]
    rcases (hx b).eq_or_lt with hb|hb
    · simp [F,← hb]
    by_cases hd : Disjoint (S a) (S b)
    · have bound := mul_le_mul_of_nonneg_left (hr a b hd ha hb) (mul_nonneg ha.le hb.le)
      simp only [F,hd,hd.symm,ite_true]
      linarith only [bound]
    have hn : ¬ Disjoint (S b) (S a) := fun h => hd h.symm
    simp [F,hd,hn]
  have ht := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => he a b
  have hf : (∑ a, ∑ b, F a b * away S x a) = secondMoment S x := by
    simp only [← sum_mul,fe,secondMoment,sq,mul_assoc]
  have hg : (∑ a, ∑ b, F b a * away S x b) = secondMoment S x := by rw [sum_comm]; exact hf
  simp only [sum_add_distrib,hf,hg,← mul_sum,fe] at ht
  rwa [two_mul,edges]

omit [Fintype V] in
theorem squares (hx : ∀ a, 0 ≤ x a) (S : A → Finset V) (r : ℝ) :
    r * edges S x - secondMoment S x ≤ r^2 / 4 * ∑ a, endpoint S x a := by
  rw [secondMoment,edges,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rcases (degree0 hx S a).eq_or_lt with h|h
  · simp [endpoint,← h]
  rw [show endpoint S x a = x a from ite_eq_left h]
  nlinarith only [mul_nonneg (hx a) (sq_nonneg (2 * away S x a - r))]

theorem degree_bound (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hW : ∑ i, w i ≤ 3 * h)
    (hlo : 2 * h ≤ ∑ i, w i) :
    2 * edges S x ≤ ((∑ i, w i) - 2 * h) * ∑ a, endpoint S x a := by
  let r := (∑ i, w i) - 2 * h
  have hm : 2 * secondMoment S x ≤ r * edges S x := by
    refine moment hx fun a b hd ha hb => ?_
    unfold r
    linarith only [pair hk hw hx hf hh hW a b hd ha hb]
  rcases hlo.eq_or_lt with he|he
  · have hb := budget hk hw hx hf hh
    rw [← he,sub_self,mul_zero,zero_mul] at hb
    rw [← he,sub_self,zero_mul]
    linarith only [hb,sq_nonneg (∑ a, endpoint S x a)]
  apply le_of_mul_le_mul_left _ (show 0 < r from sub_pos.mpr he)
  change r * _ ≤ r * (r * _)
  nlinarith only [hm,squares hx S r]

theorem disjoint_weight (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hW : ∑ i, w i ≤ 3 * h) :
    edges S x ≤ 3/4 * (max ((∑ i, w i) - 2 * h) 0)^2 := by
  have hb := budget hk hw hx hf hh
  let X := ∑ a, endpoint S x a
  let r := (∑ i, w i) - 2 * h
  rcases le_total (2 * h) (∑ i, w i) with he|he
  · rw [max_eq_left (sub_nonneg.mpr he)]
    have hd := degree_bound hk hw hx hf hh hW he
    change X^2 + _ ≤ 2 * r * X at hb
    change _ ≤ r * X at hd
    change _ ≤ 3/4 * r^2
    rcases le_total X (3*r/2) with h'|h'
    · nlinarith only [hd,mul_le_mul_of_nonneg_left h' (show 0 ≤ r from sub_nonneg.mpr he)]
    nlinarith only [hb,mul_nonneg (sub_nonneg.mpr h')
      (show 0 ≤ X - r/2 by linarith only [h',show 0 ≤ r from sub_nonneg.mpr he])]
  rw [max_eq_right (sub_nonpos.mpr he)]
  have hn : 0 ≤ X := sum_nonneg fun a _ => (endpoint_le hx S a).1
  change X^2 + _ ≤ 2 * r * X at hb
  nlinarith only [hb,sq_nonneg X,mul_nonpos_of_nonpos_of_nonneg
    (show r ≤ 0 from sub_nonpos.mpr he) hn]

theorem all_weights (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) :
    edges S x ≤ (max ((∑ i, w i) - 2 * h) 0)^2 := by
  have hb := budget hk hw hx hf hh
  let X := ∑ a, endpoint S x a
  let r := (∑ i, w i) - 2 * h
  have hn : 0 ≤ X := sum_nonneg fun a _ => (endpoint_le hx S a).1
  change X^2 + _ ≤ 2 * r * X at hb
  change _ ≤ (max r 0)^2
  nlinarith only [hb,sq_nonneg (X - max r 0),mul_le_mul_of_nonneg_right (le_max_left r 0) hn]

end TopKVoting.SparseDegree
