module

public import LeanSmallProblems.Erdos677.CutDependence

/-!
# 部分乘积比与整表乘积比的乘法独立性

一侧的总指数不能被 k 整除时，去中心后的权重都落在同一非零剩余类。
这允许只用一个素数检测，无需遍历所有割，也无需假设跨割因子很小。
-/

@[expose] public section
namespace Erdos677.CutRatio
open Finset Real CutSeries CutPacking CutApply

variable {k m n W N p h : ℕ} {f g u v : ℕ → ℤ} {t : ℤ}

def powers (m k : ℕ) (f : ℕ → ℤ) : ℚ :=
  ∏ i ∈ Ioc 0 k, ((m : ℚ) + i) ^ f i

def ratio (m n k : ℕ) (f g : ℕ → ℤ) := powers m k f / powers n k g

def full (m n k : ℕ) := ratio m n k (fun _ ↦ 1) (fun _ ↦ 1)

def adjust (k : ℕ) (f : ℕ → ℤ) (t : ℤ) := fun i ↦ (k : ℤ) * f i - t

theorem pos (m k : ℕ) (f : ℕ → ℤ) : 0 < powers m k f := by
  apply prod_pos
  intro i hi
  have := (mem_Ioc.mp hi).1
  positivity

theorem ones (m k : ℕ) : powers m k (fun _ ↦ 1) = (prodI m k : ℚ) := by
  simp only [powers, zpow_one, ← Nat.cast_add, ← Nat.cast_prod]
  congr 1
  rw [← prod_Ioc_eq_prodI]
  exact prod_bij' (fun i _ ↦ m+i) (fun j _ ↦ j-m)
    (by intro i h; simp only [mem_Ioc] at *; omega)
    (by intro j h; simp only [mem_Ioc] at *; omega)
    (by intro i _; omega) (by intro j h; simp only [mem_Ioc] at *; omega)
    (by intros; rfl)

theorem log_powers (m k : ℕ) (f : ℕ → ℤ) :
    log (powers m k f : ℝ) = value k f m := by
  unfold powers
  push_cast
  rw [log_prod (by
    intro i hi
    have := (mem_Ioc.mp hi).1
    positivity)]
  simp only [log_zpow, value]

theorem log_ratio (m n k : ℕ) (f g : ℕ → ℤ) :
    log (ratio m n k f g : ℝ) = value k f m - value k g n := by
  rw [ratio, Rat.cast_div,
    log_div (by exact_mod_cast (pos m k f).ne') (by exact_mod_cast (pos n k g).ne'),
    log_powers, log_powers]

theorem adjust_zero (hf : total k f = t) : moment k (adjust k f t) 0 = 0 := by
  simp [moment, adjust, sum_sub_distrib, ← Finset.mul_sum, ← hf, total]

theorem read (m n k : ℕ) (f g : ℕ → ℤ) (t : ℤ) :
    (k : ℝ) * log (ratio m n k f g : ℝ) - t * log (full m n k : ℝ) =
      value k (adjust k f t) m - value k (adjust k g t) n := by
  have hh (a : ℕ) (w : ℕ → ℤ) :
      value k (adjust k w t) a = (k : ℝ) * value k w a - t * value k (fun _ ↦ 1) a := by
    simp only [value, adjust, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      one_mul, sub_mul, mul_assoc, sum_sub_distrib, Finset.mul_sum]
  rw [full, log_ratio, log_ratio, hh, hh]
  ring

theorem distinct (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ht : height m n k N W)
    (hp : p.Prime) (hpk : ¬p ∣ k) (hh : h ≤ p - 1) (hr : h * (p - 1) ≤ N)
    (hw : W < p ^ h) (hw₁ : ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ W)
    (hw₂ : ∑ i ∈ Ioc 0 k, (v i).natAbs ≤ W)
    (hu : moment k u 0 = 0) (hv : moment k v 0 = 0)
    (ha : ∀ i ∈ Ioc 0 k, (k : ℤ) ∣ u i + t) (hc : ¬(k : ℤ) ∣ t) :
    value k u m ≠ value k v n := by
  intro he
  have hz := initial hk hm hn hd ht hw₁ hw₂ hu hv he
  exact hc (CutShift.shift hk hp hpk hh hr (hw₁.trans_lt hw) (fun r h ↦ (hz r h).1) ha)


theorem upper (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hw₁ : ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ W) (hw₂ : ∑ i ∈ Ioc 0 k, (v i).natAbs ≤ W)
    (hu : moment k u 0 = 0) (hv : moment k v 0 = 0) :
    |value k u m - value k v n| ≤ tail m k W 0 + tail n k W 0 := by
  have h₁ := expansion (m := (m : ℝ)) (by exact_mod_cast (show 0 < m by omega))
    (by exact_mod_cast (show 2 * k ≤ m by omega)) hu 0
  have h₂ := expansion (m := (n : ℝ)) (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast hn) hv 0
  simp only [range_zero, sum_empty, zero_add] at h₁ h₂
  exact (abs_sub _ _).trans (add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_right (size_bound hw₁) (by positivity)))
    (h₂.trans (mul_le_mul_of_nonneg_right (size_bound hw₂) (by positivity))))

/-- 两侧总指数相同且不是 k 的倍数。任意整数次幂相等均为平凡等式。 -/
theorem independent (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ht : height m n k N W)
    (hp : p.Prime) (hpk : ¬p ∣ k) (hh : h ≤ p - 1) (hr : h * (p - 1) ≤ N)
    (hw : W < p ^ h)
    (hl : (Nat.log 2 k : ℝ) * (tail m k W 0 + tail n k W 0) < 1 / (Nat.lcmUpto k : ℝ))
    (hf : total k f = t) (hg : total k g = t) (hc : ¬(k : ℤ) ∣ t)
    (hw₁ : ∑ i ∈ Ioc 0 k, (adjust k f t i).natAbs ≤ W)
    (hw₂ : ∑ i ∈ Ioc 0 k, (adjust k g t i).natAbs ≤ W)
    {x y : ℤ} (he : ratio m n k f g ^ x = full m n k ^ y) : x = 0 ∧ y = 0 := by
  obtain ⟨a,b,ha,hb,hd',he'⟩ := Packets.small_ratio hk hm le_rfl hd
  have hT : full m n k = (b : ℚ) / a := by
    have hpos := pos n k (fun _ ↦ 1)
    rw [ones] at hpos
    rw [full, ratio, ones, ones, div_eq_div_iff hpos.ne' (by positivity), mul_comm (b : ℚ)]
    exact_mod_cast he'
  apply CutDependence.period (t := t) ha hb hd' hT he
  · rw [read]
    apply sub_ne_zero.mpr
    apply distinct hk hm hn hd ht hp hpk hh hr hw hw₁ hw₂ (adjust_zero hf) (adjust_zero hg) _ hc
    intros
    simp [adjust]
  · rw [read]
    exact (mul_le_mul_of_nonneg_left
      (upper hk hm hn hw₁ hw₂ (adjust_zero hf) (adjust_zero hg)) (by positivity)).trans_lt hl

end Erdos677.CutRatio
