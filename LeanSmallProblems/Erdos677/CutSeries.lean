module

public import LeanSmallProblems.Erdos677.CutMoment

/-!
# 任意有符号权重的首个非零幂和

区间上的整数权重可以有任意支撑，两个区间的首个非零阶可以不同。
用对数余项直接把一次乘法关系化成整数系数二项式的小值。
-/

@[expose] public section
namespace Erdos677.CutSeries
open Finset Real

variable {k r : ℕ} {m n : ℝ} {u v : ℕ → ℤ}

def moment (k : ℕ) (u : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ Ioc 0 k, u i * (-(i : ℤ)) ^ r

def size (k : ℕ) (u : ℕ → ℤ) : ℝ := ∑ i ∈ Ioc 0 k, |(u i : ℝ)|

noncomputable def value (k : ℕ) (u : ℕ → ℤ) (m : ℝ) : ℝ :=
  ∑ i ∈ Ioc 0 k, (u i : ℝ) * log (m + i)

noncomputable def err (k : ℕ) (u : ℕ → ℤ) (m : ℝ) (r : ℕ) : ℝ :=
  size k u * (2 * ((k : ℝ) / m) ^ (r + 1))

theorem center (hm : 0 < m) (hu : moment k u 0 = 0) :
    value k u m = ∑ i ∈ Ioc 0 k, (u i : ℝ) * log (1 + i / m) := by
  have hz : ∑ i ∈ Ioc 0 k, (u i : ℝ) = 0 := by
    simpa [moment] using congrArg (Int.cast : ℤ → ℝ) hu
  have h : ∀ i : ℕ, log (m + i) = log m + log (1 + i / m) := by
    intro i
    rw [← log_mul hm.ne' (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hm.ne']
  simp_rw [value, h, mul_add]
  rw [sum_add_distrib, ← sum_mul, hz, zero_mul, zero_add]

private lemma single {i : ℕ} (hi : i ≤ k) (hm : 0 < m) (hk : 2 * (k : ℝ) ≤ m) (r : ℕ) :
    |(∑ j ∈ range r, (-(i : ℝ) / m) ^ (j+1) / (j+1 : ℝ)) + log (1 + i / m)| ≤
      2 * ((k : ℝ) / m) ^ (r+1) := by
  have h : |-(i : ℝ) / m| ≤ k / m := by
    rw [abs_div, abs_neg, abs_of_pos hm, abs_of_nonneg (Nat.cast_nonneg _)]
    gcongr
  have h' : |-(i : ℝ) / m| ≤ 1/2 := h.trans ((div_le_iff₀ hm).mpr (by linarith))
  have ht := Real.abs_log_sub_add_sum_range_le (h'.trans_lt (by norm_num)) r
  rw [neg_div, sub_neg_eq_add] at ht
  rw [neg_div] at h' h ⊢
  refine ht.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  calc
    _ ≤ ((k : ℝ) / m) ^ (r+1) := by gcongr
    _ ≤ _ := by
      have hw := mul_nonneg (by positivity : 0 ≤ ((k : ℝ) / m) ^ (r+1))
        (by linarith : 0 ≤ 1 - 2 * |-(↑i / m)|)
      linarith

theorem expansion (hm : 0 < m) (hk : 2 * (k : ℝ) ≤ m)
    (hu : moment k u 0 = 0) (r : ℕ) :
    |(∑ j ∈ range r, (moment k u (j + 1) : ℝ) / (m ^ (j + 1) * (j + 1 : ℝ))) +
      value k u m| ≤ err k u m r := by
  have hid (j : ℕ) :
      (moment k u (j+1) : ℝ) / (m ^ (j+1) * (j+1 : ℝ)) =
      ∑ i ∈ Ioc 0 k, (u i : ℝ) * ((-(i : ℝ) / m) ^ (j+1) / (j+1 : ℝ)) := by
    unfold moment
    push_cast
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    rw [div_pow, div_mul_eq_div_div, mul_div_assoc, mul_div_assoc]
  simp_rw [hid]
  rw [sum_comm, center hm hu, ← sum_add_distrib, err, size, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [← Finset.mul_sum, ← mul_add, abs_mul]
  exact mul_le_mul_of_nonneg_left (single (mem_Ioc.mp hi).2 hm hk r) (abs_nonneg _)

theorem first (hm : 0 < m) (hk : 2 * (k : ℝ) ≤ m)
    (hr : 0 < r) (hu : ∀ j < r, moment k u j = 0) :
    |(moment k u r : ℝ) / (m ^ r * r) + value k u m| ≤ err k u m r := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have ht := expansion hm hk (hu 0 hr) (l+1)
  rw [sum_range_succ, Finset.sum_eq_zero (s := range l) (by
    intro j hj
    simp [hu (j+1) (by have := mem_range.mp hj; omega)]), zero_add] at ht
  simpa using ht


/-- 真正抵消时，首个非零幂和给出方向的有理二项式逼近。 -/
theorem small (hm : 0 < m) (hn : 0 < n) (hk : 2 * (k : ℝ) ≤ n) (hle : n ≤ m)
    (hr : 0 < r) (hu : ∀ j < r, moment k u j = 0) (hv : ∀ j < r, moment k v j = 0)
    (he : value k u m = value k v n) :
    |(moment k u r : ℝ) - (m / n) ^ r * moment k v r| ≤
      (m ^ r * r) * (err k u m r + err k v n r) := by
  have h₁ := first hm (hk.trans hle) hr hu
  have h₂ := first hn hk hr hv
  rw [he] at h₁
  have h := (abs_sub _ _).trans (add_le_add h₁ h₂)
  rw [add_sub_add_right_eq_sub] at h
  have hz : (moment k u r : ℝ) - (m / n) ^ r * moment k v r =
      (m ^ r * r) * ((moment k u r : ℝ) / (m ^ r * r) -
        (moment k v r : ℝ) / (n ^ r * r)) := by
    rw [div_pow]
    field_simp
  rw [hz, abs_mul, abs_of_pos (show 0 < m ^ r * (r : ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- 显式非消失判据。只用两侧的首项、尾项总量和一个周期方向。 -/
theorem separate {a b e s : ℕ} {ξ M : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hk : 2 * (k : ℝ) ≤ n) (hle : n ≤ m)
    (hr : 0 < r) (hu : ∀ j < r, moment k u j = 0) (hv : ∀ j < r, moment k v j = 0)
    (h : moment k u r ≠ 0 ∨ moment k v r ≠ 0)
    (ha : 0 < a) (hb : a < b) (hd : b ∣ Nat.lcmUpto k) (hc : e.Coprime s)
    (he : Nat.log 2 k < e) (hy : (a : ℝ) * ξ ^ k = b) (ht : r * e = k * s)
    (hM : 1 ≤ M) (hx : |(moment k u r : ℝ)| ≤ M) (hz : |ξ ^ r * moment k v r| ≤ M)
    (hbudget : (a : ℝ) ^ s * (2 * M) ^ e *
      ((m ^ r * r) * (err k u m r + err k v n r) +
        |(m / n) ^ r - ξ ^ r| * |(moment k v r : ℝ)|) < 1) :
    value k u m ≠ value k v n := by
  intro hval
  have ht₁ := CutMoment.gap ha hb hd hc he h hy ht hM hx hz
  have ht₂ := small hm hn hk hle hr hu hv hval
  refine hbudget.not_ge (ht₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine (abs_sub_le _ ((m/n) ^ r * moment k v r) _).trans (add_le_add ht₂ ?_)
  rw [← sub_mul, abs_mul]

end Erdos677.CutSeries
