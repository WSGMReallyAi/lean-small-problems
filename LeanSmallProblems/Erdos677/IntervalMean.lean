module

public import LeanSmallProblems.Erdos677.CoverMoments

/-!
# 连续位置上的带分母乘积与算术平均

消去平移量后得到有符号整数。先用首一多项式的有理根原理清除共同分母，
再用连续性排除异号，最后用严格对数不等式取得逐项相等。
-/

@[expose] public section
namespace Erdos677.IntervalMean
open Finset

variable {ι : Type*} {I : Finset ι} {D E k y : ℕ}

/-- 首一性只需每个位置加上同一个有理数。 -/
theorem integral (hI : 0 < I.card) (hD : 0 < D) (f : ι → ℕ)
    (hd : (D : ℤ) ^ I.card ∣ ∏ i ∈ I, ((D : ℤ) * f i - E)) : D ∣ E := by
  let g := D.gcd E
  let d := D / g
  let e := E / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left E hD
  have he : (g : ℤ) * e = E := by
    exact_mod_cast (show g * e = E from Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))
  have hm : (g : ℤ) * d = D := by
    exact_mod_cast (show g * d = D from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
  have hc : IsCoprime (d : ℤ) (e : ℤ) :=
    (show d.Coprime e from Nat.coprime_div_gcd_div_gcd hg).isCoprime
  have hz : (d : ℤ) ^ I.card ∣ ∏ i ∈ I, ((d : ℤ) * f i - e) := by
    apply Int.dvd_of_mul_dvd_mul_left (show (g : ℤ) ^ I.card ≠ 0 by positivity)
    rw [← mul_pow, hm, ← Finset.prod_const (s := I) (b := (g : ℤ)), ← prod_mul_distrib]
    convert hd using 1
    apply prod_congr rfl
    intro i _
    rw [mul_sub, ← mul_assoc, he, hm]
  have hu : IsCoprime (d : ℤ) (∏ i ∈ I, ((d : ℤ) * f i - e)) := by
    apply IsCoprime.prod_right
    intro i _
    rw [sub_eq_neg_add]
    exact hc.neg_right.add_mul_left_right _
  have h₁ := Int.isUnit_iff_natAbs_eq.mp (hu.isUnit_of_dvd ((dvd_pow_self _ hI.ne').trans hz))
  rw [Int.natAbs_natCast] at h₁
  have hv : g * d = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [h₁, mul_one] at hv
  exact hv.symm.dvd.trans (Nat.gcd_dvd_right _ _)

lemma amgm {w : ι → ℤ} (hD : 0 < D) (hw : ∀ i ∈ I, 0 < w i)
    (hs : ∑ i ∈ I, w i = (I.card : ℤ) * D)
    (hp : ∏ i ∈ I, w i = (D : ℤ) ^ I.card) : ∀ i ∈ I, w i = D := by
  let f := fun i => (w i : ℝ) / D
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hf (i : ι) (hi : i ∈ I) : 0 < f i := div_pos (by exact_mod_cast hw i hi) hd
  have he : ∏ i ∈ I, f i = 1 := by
    unfold f
    rw [prod_div_distrib, prod_const, ← Int.cast_prod, hp]
    push_cast
    exact div_self (by positivity)
  have ht : ∑ i ∈ I, (f i - 1) = 0 := by
    unfold f
    rw [sum_sub_distrib, ← sum_div, ← Int.cast_sum, hs, sum_const, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hl := Real.log_prod (s := I) (f := f) fun i hi => (hf i hi).ne'
  rw [he, Real.log_one] at hl
  intro i hi
  have h₁ : f i = 1 := by
    by_contra hn
    have hlt : ∑ j ∈ I, Real.log (f j) < ∑ j ∈ I, (f j - 1) :=
      sum_lt_sum (fun j hj => Real.log_le_sub_one_of_pos (hf j hj))
        ⟨i, hi, Real.log_lt_sub_one_of_pos (hf i hi) hn⟩
    rw [ht, ← hl] at hlt
    exact lt_irrefl _ hlt
  exact_mod_cast (div_eq_one_iff_eq hd.ne').mp h₁

theorem rigid (hk : 0 < k) (hD : 0 < D) (v : ℕ → ℕ) (w : ℕ → ℤ)
    (hv : ∀ i ∈ Icc 1 k, 0 < v i)
    (he : ∀ i ∈ Icc 1 k, (v i : ℤ) * w i = (D : ℤ) * (y + i : ℕ) - E)
    (hs : ∑ i ∈ Icc 1 k, w i = (k : ℤ) * D)
    (hp : ∏ i ∈ Icc 1 k, w i = (D : ℤ) ^ k) : ∀ i ∈ Icc 1 k, w i = D := by
  have hc : (Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
  have hd : (D : ℤ) ^ (Icc 1 k).card ∣ ∏ i ∈ Icc 1 k, ((D : ℤ) * (y + i : ℕ) - E) := by
    rw [← prod_congr rfl he, prod_mul_distrib, hp, hc]
    exact dvd_mul_left _ _
  obtain ⟨q, hq⟩ := integral (by rwa [hc]) hD (y + ·) hd
  have hf (i : ℕ) (hi : i ∈ Icc 1 k) :
      (v i : ℤ) * w i = (D : ℤ) * (↑(y + i) - (q : ℤ)) := by
    rw [he i hi, hq, Nat.cast_mul, mul_sub]
  have ht : q ≤ y := by
    by_contra! hn
    by_cases hq' : q ≤ y + k
    · have hi : q - y ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, by omega⟩
      have h₀ := hf _ hi
      rw [Nat.add_sub_of_le hn.le, sub_self, mul_zero] at h₀
      have hz : w (q - y) = 0 :=
        (mul_eq_zero.mp h₀).resolve_left (by exact_mod_cast (hv _ hi).ne')
      have := prod_eq_zero hi hz
      rw [hp] at this
      exact (show (D : ℤ) ^ k ≠ 0 by positivity) this
    have hl : ∑ i ∈ Icc 1 k, w i ≤ 0 := by
      apply sum_nonpos
      intro i hi
      have hv' : (0 : ℤ) < v i := by exact_mod_cast hv i hi
      apply nonpos_of_mul_nonpos_right _ hv'
      rw [hf i hi]
      have := mem_Icc.mp hi
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    rw [hs] at hl
    exact (show (0 : ℤ) < k * (D : ℤ) by positivity).not_ge hl
  apply amgm hD _ (by rwa [hc]) (by rwa [hc])
  intro i hi
  have := mem_Icc.mp hi
  have hw : 0 < (v i : ℤ) * w i := by
    rw [hf i hi]
    exact mul_pos (by positivity) (by omega)
  exact pos_of_mul_pos_right hw (by positivity)

end Erdos677.IntervalMean
