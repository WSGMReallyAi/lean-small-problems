module

public import LeanSmallProblems.Erdos677.CutCost
public import LeanSmallProblems.Erdos677.PeakFamily

/-!
# 真实区间上的加权割

对任意两个区间，把同一格在行列两端出现的幂相消，再计算剩余分子分母。
这里允许起点相同，不要求两段最小公倍数有整除关系。
-/

@[expose] public section
namespace Erdos677.CutGrid
open Finset Real Packets CutSeries CutCost
variable {k m n i : ℕ} {u v : ℕ → ℤ}

def base (m n k i : ℕ) := (m+i) / ∏ j ∈ Ioc 0 k, packet m n k (i, j)

theorem factor (hi : i ∈ Ioc 0 k) (m n : ℕ) :
    m + i = base m n k i * ∏ j ∈ Ioc 0 k, packet m n k (i, j) := by
  have hd : (∏ z ∈ ({i} ×ˢ Ioc 0 k), packet m n k z) ∣ m + i := by
    apply product_dvd le_rfl (product_subset_product (singleton_subset_iff.mpr hi) (Subset.refl _))
    intro z hz
    have he := mem_singleton.mp (mem_product.mp hz).1
    apply (packet_dvd m n k z).trans
    unfold cell
    rw [he]
    exact Nat.gcd_dvd_left _ _
  rw [prod_product, prod_singleton] at hd
  exact (Nat.div_mul_cancel hd).symm

theorem base_pos (hi : i ∈ Ioc 0 k) (m n : ℕ) : 0 < base m n k i := by
  have h : 0 < m+i := by have := mem_Ioc.mp hi; omega
  rw [factor hi m n] at h
  exact Nat.pos_of_mul_pos_right h

theorem total (m n k : ℕ) :
    (∏ i ∈ Ioc 0 k, base m n k i) * (∏ z ∈ grid k, packet m n k z) = prodI m k := by
  rw [grid, prod_product, ← prod_mul_distrib]
  have hi := prod_congr (s₁ := Ioc 0 k) rfl (fun i h ↦ (factor h m n).symm)
  rw [hi, ← prod_Ioc_eq_prodI]
  exact prod_bij' (fun i _ ↦ m+i) (fun j _ ↦ j-m)
    (by intro i h; simp only [mem_Ioc] at *; omega)
    (by intro j h; simp only [mem_Ioc] at *; omega)
    (by intro i _; omega) (by intro j h; simp only [mem_Ioc] at *; omega)
    (by intros; rfl)

theorem log_row (m n k : ℕ) (u : ℕ → ℤ) :
    value k u m =
      (∑ i ∈ Ioc 0 k, (u i : ℝ) * log (base m n k i)) +
      ∑ i ∈ Ioc 0 k, ∑ j ∈ Ioc 0 k, (u i : ℝ) * log (packet m n k (i, j)) := by
  rw [CutSeries.value, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hp (j) (hj : j ∈ Ioc 0 k) : 0 < (packet m n k (i, j) : ℝ) := by
    exact_mod_cast packet_pos m n k (show (i, j) ∈ grid k from mem_product.mpr ⟨hi,hj⟩)
  have hb : 0 < (base m n k i : ℝ) := by exact_mod_cast base_pos hi m n
  rw [← Nat.cast_add, factor hi m n, Nat.cast_mul, Nat.cast_prod,
    log_mul hb.ne' (prod_pos hp).ne', log_prod (fun j hj ↦ (hp j hj).ne'), mul_add, Finset.mul_sum]

noncomputable def low (m n k : ℕ) (u : ℕ → ℤ) :=
  ∑ i ∈ Ioc 0 k, |(u i : ℝ)| * log (base m n k i)

noncomputable def variation (m n k : ℕ) (u v : ℕ → ℤ) :=
  ∑ z ∈ grid k, |((u z.1 - v z.2 : ℤ) : ℝ)| * log (packet m n k z)

noncomputable def cost (m n k : ℕ) (u v : ℕ → ℤ) :=
  low m n k u + low n m k v + variation m n k u v

theorem budget (m n k : ℕ) (u v : ℕ → ℤ) :
    cert (value k u m - value k v n) (cost m n k u v) := by
  have hu := weighted (fun i hi ↦ base_pos (k := k) (i := i) hi m n) u
  have hv := weighted (fun j hj ↦ base_pos (k := k) (i := j) hj n m) v
  have hw := weighted (fun z hz ↦ packet_pos m n k (show z ∈ grid k from hz))
    (fun z ↦ u z.1 - v z.2)
  have h := CutCost.add (CutCost.add hu (CutCost.neg hv)) hw
  unfold cost low variation
  rw [log_row m n, log_row n m]
  convert h using 1
  rw [grid, sum_product]
  have he (i j : ℕ) : packet n m k (j, i) = packet m n k (i, j) := by
    simp only [packet, cell, Nat.gcd_comm (n+j)]
  simp only [Int.cast_sub, sub_mul, he, Finset.sum_sub_distrib]
  rw [sum_comm (f := fun j i ↦ (v j : ℝ) * log (packet m n k (i, j)))]
  ring

/-- 此蕴含只用两行权重的平衡条件，不需要预先知道幂和首次相异的阶数。 -/
theorem relation (hm : 0 < m) (hn : 0 < n)
    (hu : moment k u 0 = 0) (hv : moment k v 0 = 0)
    (h : err k u m 0 + err k v n 0 < exp (-cost m n k u v))
    (hkm : 2 * k ≤ m) (hkn : 2 * k ≤ n) :
    value k u m = value k v n := by
  have h₁ := expansion (by exact_mod_cast hm : (0 : ℝ) < m) (by exact_mod_cast hkm) hu 0
  have h₂ := expansion (by exact_mod_cast hn : (0 : ℝ) < n) (by exact_mod_cast hkn) hv 0
  simp only [range_zero, sum_empty, zero_add] at h₁ h₂
  exact sub_eq_zero.mp (force (budget m n k u v)
    (lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add h₁ h₂)) h))

end Erdos677.CutGrid
