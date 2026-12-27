module

public import LeanSmallProblems.Erdos677.RayTriple

/-!
# 有理迹与不同高度上的插值障碍

根的幂有理时可以同时递推根和倒数。插值部分允许每个点使用各自的最小间距。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Polynomial

theorem reciprocal_reduction {x : ℝ} (hx : x ≠ 0) {r : ℚ}
    (hr : (r : ℝ) = x + x⁻¹) (n : ℕ) :
    ∃ a b : ℚ, x ^ n = a * x + b ∧ (x⁻¹) ^ n = a * x⁻¹ + b := by
  have hw : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  induction n with
  | zero => exact ⟨0,1,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    refine ⟨a * r + b,-a,?_,?_⟩
    · rw [pow_succ,ha]
      push_cast
      rw [hr]
      linear_combination -(a : ℝ) * hw
    · rw [pow_succ,hb]
      push_cast
      rw [hr]
      linear_combination -(a : ℝ) * hw

/-- 在某个正次幂有理时，正无理数与其倒数之和仍无理。 -/
theorem irrational_trace {x : ℝ} {n : ℕ} {u : ℚ}
    (hx : 1 < x) (hn : 0 < n) (hp : x ^ n = (u : ℝ)) (hi : Irrational x) :
    Irrational (x + x⁻¹) := by
  rintro ⟨r,hr⟩
  have hx' : 0 < x := by linarith
  obtain ⟨a,b,ha,hb⟩ := reciprocal_reduction hx'.ne' hr n
  have hne : (a : ℝ) ≠ 0 := by
    intro h
    have hl : (x⁻¹) ^ n < x ^ n :=
      pow_lt_pow_left₀ ((inv_lt_one_of_one_lt₀ hx).trans hx) (by positivity) hn.ne'
    rw [ha,hb,h] at hl
    linarith
  apply hi
  refine ⟨(u - b) / a, ?_⟩
  push_cast
  rw [div_eq_iff hne, ← hp, ha]
  ring

/-- 任意多个不同节点，至少一点的余量不能小于最高次系数给出的局部间距界。 -/
theorem interpolation_obstruction {ι : Type*} {I : Finset ι}
    (hi : I.Nonempty) {v δ : ι → ℝ} (hδ : ∀ i ∈ I, 0 < δ i)
    (hs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ i ≤ |v i - v j|)
    {P : ℝ[X]} (hd : P.degree < ↑I.card) :
    ∃ i ∈ I, |P.coeff (I.card - 1)| * δ i ^ (I.card - 1) ≤
      (I.card : ℝ) * |P.eval (v i)| := by
  classical
  have hinj : Set.InjOn v I := by
    intro i h₁ j h₂ he
    by_contra hn
    have ht := (hδ i h₁).trans_le (hs i h₁ j h₂ hn)
    simp [he] at ht
  have hh := Lagrange.coeff_eq_sum hinj hd
  have hc : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hi
  by_contra! hn
  apply lt_irrefl |P.coeff (I.card - 1)|
  calc
    _ = |∑ i ∈ I, P.eval (v i) / ∏ j ∈ I.erase i, (v i - v j)| := by rw [hh]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _i ∈ I, |P.coeff (I.card - 1)| / (I.card : ℝ) := by
      apply sum_lt_sum_of_nonempty hi
      intro i h
      have hp : δ i ^ (I.card - 1) ≤ |∏ j ∈ I.erase i, (v i - v j)| := by
        rw [Finset.abs_prod, ← card_erase_of_mem h, ← prod_const]
        apply prod_le_prod₀ (fun _ _ ↦ (hδ i h).le)
        intro j hj
        exact hs i h j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      rw [abs_div,div_lt_div_iff₀ ((pow_pos (hδ i h) _).trans_le hp) hc, mul_comm]
      exact (hn i h).trans_le (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
    _ = _ := by rw [sum_const,nsmul_eq_mul]; field_simp

/-- 三点余量中出现的平方因子。 -/
theorem irrational_gap_scale {ξ : ℝ} {a : ℚ} (ha : a ≠ 0)
    (h : Irrational (ξ ^ 2 + (ξ ^ 2)⁻¹)) (hξ : 1 < ξ) :
    Irrational (((a : ℝ) * (ξ - ξ⁻¹)) ^ 2) := by
  rintro ⟨q,hq⟩
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hξ' : ξ ≠ 0 := by linarith
  apply h
  refine ⟨q / a ^ 2 + 2, ?_⟩
  push_cast
  rw [hq]
  field_simp
  ring

/-- 三阶系数的分子不会消失。 -/
theorem cubic_trace_ne {x : ℝ} (hx : 0 < x)
    (h : Irrational (x + x⁻¹)) (k : ℕ) :
    (17 * (k : ℝ) ^ 2 - 713) * (1 + x⁻¹ ^ 2) - (46 * (k : ℝ) ^ 2 + 146) * x⁻¹ ≠ 0 := by
  have hn : (17 * (k : ℝ) ^ 2 - 713) ≠ 0 := by
    rcases le_or_gt k 6 with hk | hk
    · have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast hk
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · have hk' : (7 : ℝ) ≤ k := by exact_mod_cast show 7 ≤ k by omega
      nlinarith
  intro he
  apply h
  refine ⟨(46 * (k : ℚ) ^ 2 + 146) / (17 * (k : ℚ) ^ 2 - 713), ?_⟩
  push_cast
  rw [div_eq_iff hn]
  field_simp at he ⊢
  linarith only [he]

end Erdos677.Ray
