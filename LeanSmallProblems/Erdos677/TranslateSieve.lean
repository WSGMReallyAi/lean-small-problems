module

public import LeanSmallProblems.Erdos677.PacketScales

/-!
# 平移后的联合重合计数

点集可以是起点与平移量的积。每层只需一个覆盖所有取值的有限集。
保留各层占用数的方差，以及最高层以上的额外约束。见 notes/erdos677-translates.md。
-/

@[expose] public section
namespace Erdos677.TranslateSieve
open Finset
noncomputable section
variable {ι β κ : Type*} [DecidableEq β] (s : Finset ι)

def count (f : ι → β) (b : β) : ℝ := ((s.filter (fun i ↦ f i = b)).card : ℝ)

def varianceSum (f : ι → β) (t : Finset β) : ℝ :=
  ∑ b ∈ t, (count s f b - s.card / (t.card : ℝ))^2

theorem count_sum (f : ι → β) (t : Finset β) (hf : ∀ i ∈ s, f i ∈ t) :
    ∑ b ∈ t, count s f b = (s.card : ℝ) := by
  simpa [count] using sum_fiberwise_of_maps_to hf (fun _ ↦ (1 : ℝ))

theorem collisions (f : ι → β) (t : Finset β) (hf : ∀ i ∈ s, f i ∈ t)
    (ht : t.Nonempty) :
    (∑ i ∈ s, ∑ j ∈ s, if f j = f i then (1 : ℝ) else 0) =
      (s.card : ℝ)^2 / t.card + varianceSum s f t := by
  have hc : (∑ i ∈ s, ∑ j ∈ s, if f j = f i then (1 : ℝ) else 0) =
      ∑ i ∈ s, count s f (f i) := by
    simp [count]
  rw [hc, ← sum_fiberwise_of_maps_to hf (fun i ↦ count s f (f i))]
  have hb : ∀ b, (∑ i ∈ s with f i = b, count s f (f i)) = (count s f b)^2 := by
    intro b
    calc
      _ = ∑ _i ∈ s with f _i = b, count s f b := by
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, sq]; rfl
  simp_rw [hb]
  unfold varianceSum
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul, count_sum s f t hf]
  have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht.card_pos.ne'
  field_simp
  ring

/-- 对角也计入，所以每点需要加上所有层的权重。cost 包含这项，
extra 可记录最高层以上由周期系数恢复的额外赋值。 -/
theorem joint (layers : Finset κ) (f : κ → ι → β) (t : κ → Finset β)
    (w : κ → ℝ) (cost extra : ι → ι → ℝ)
    (hf : ∀ p ∈ layers, ∀ i ∈ s, f p i ∈ t p)
    (ht : ∀ p ∈ layers, (t p).Nonempty)
    (hcost : ∀ i ∈ s, ∀ j ∈ s,
      (∑ p ∈ layers, w p * (if f p j = f p i then 1 else 0)) + extra i j ≤ cost i j) :
    (s.card : ℝ)^2 * (∑ p ∈ layers, w p / (t p).card) +
      (∑ p ∈ layers, w p * varianceSum s (f p) (t p)) +
      (∑ i ∈ s, ∑ j ∈ s, extra i j) ≤ ∑ i ∈ s, ∑ j ∈ s, cost i j := by
  have h := sum_le_sum (s := s) fun i hi ↦ sum_le_sum (s := s) fun j hj ↦ hcost i hi j hj
  simp only [sum_add_distrib] at h
  refine le_trans ?_ h
  apply le_of_eq
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  conv_rhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm (s := s) (t := layers)]
  apply sum_congr rfl
  intro p hp
  simp_rw [← mul_sum]
  rw [collisions s (f p) (t p) (hf p hp) (ht p hp)]
  ring

theorem across {D u v : ℝ} (h : |u - v| < D) :
    Real.log (D+u-v) + Real.log (D+v-u) ≤ 2 * Real.log D := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  have h₃ : 0 < D+u-v := by linarith
  have h₄ : 0 < D+v-u := by linarith
  have h₅ : 0 < D := by linarith
  rw [← Real.log_mul h₃.ne' h₄.ne', ← Nat.cast_ofNat (n := 2), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (u-v)])


/-- 选平移长度时取整不损失因子。Y 是每一项的对数高度，
U 是与族直径之间的对数差。输入为每个平移长度对应的实数界。 -/
theorem optimize {k : ℕ} {r U Y C : ℝ} (hk : 0 < k) (hr : 0 ≤ r)
    (hU : 0 < U) (hY : U ≤ Y)
    (hh : ∀ h : ℕ, 1 ≤ h → h ≤ k →
      r * (U - ((h:ℝ) - 1) * Y / k) ≤ k * Y / h + C) :
    r ≤ 4 * (Y / U)^2 + 2 * C / U := by
  have hp := hU.trans_le hY
  let t : ℝ := k * U / (2 * Y)
  let h := ⌊t⌋₊ + 1
  have ht : 0 ≤ t := by unfold t; positivity
  have hl := Nat.floor_le ht
  have hu := Nat.lt_floor_add_one t
  have hb : t < k := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hk' : ⌊t⌋₊ < k := by exact_mod_cast hl.trans_lt hb
  have h₁ : U / 2 ≤ U - ((h:ℝ) - 1) * Y / k := by
    unfold h
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, le_sub_comm,
      div_le_iff₀ (by positivity)]
    unfold t at hl
    rw [le_div_iff₀ (by positivity)] at hl
    linarith
  have h₂ : k * Y / (h:ℝ) ≤ 2 * Y^2 / U := by
    unfold h
    rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) hU]
    unfold t at hu
    rw [div_lt_iff₀ (by positivity)] at hu
    linarith [mul_le_mul_of_nonneg_right hu.le hp.le]
  have h₃ := (mul_le_mul_of_nonneg_left h₁ hr).trans
    ((hh h (Nat.succ_pos _) hk').trans (add_le_add h₂ le_rfl))
  calc
    r ≤ (2 * Y^2 / U + C) / (U/2) := (le_div_iff₀ (by positivity)).mpr h₃
    _ = _ := by field_simp; ring

end
end Erdos677.TranslateSieve
