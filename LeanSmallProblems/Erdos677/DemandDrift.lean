module

public import Mathlib

/-!
# 严格递减的正坐标与偏离中心四分之一的权重
-/

@[expose] public section
namespace Erdos677.DemandDrift
open Finset Real
noncomputable section

variable {k x d i j : ℕ}

def weight (k i : ℕ) : ℝ := 4 * (i : ℝ) - 2 * (k + (1 : ℝ)) - 1

def growth (x d i : ℕ) := log (1 + (d : ℝ) / (x + (i : ℝ)))

lemma pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : i + j = k + 1)
    (hl : i ≤ j → b ≤ a) (hr : j ≤ i → a ≤ b) :
    weight k i * a + weight k j * b < 0 := by
  have he : (i : ℝ) + j = k + (1 : ℝ) := by exact_mod_cast h
  have hm : ((i : ℝ) - j) * (a - b) ≤ 0 := by
    rcases le_total i j with h' | h'
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h'))
        (sub_nonneg.mpr (hl h'))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast h'))
      (sub_nonpos.mpr (hr h'))
  unfold weight
  rw [← he]
  linarith

lemma flip (hi : i ∈ Ioc 0 k) : k + 1 - i ∈ Ioc 0 k := by
  simp only [mem_Ioc] at *
  omega

theorem negative (hk : 0 < k) {f : ℕ → ℝ}
    (hp : ∀ i ∈ Ioc 0 k, 0 < f i)
    (hm : ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, i ≤ j → f j ≤ f i) :
    (∑ i ∈ Ioc 0 k, weight k i * f i) < 0 := by
  have twice (i : ℕ) (h : i ∈ Ioc 0 k) : k + 1 - (k + 1 - i) = i := by
    have := mem_Ioc.mp h
    omega
  let g := fun i => weight k i * f i
  have hf : (∑ i ∈ Ioc 0 k, g (k + 1 - i)) = ∑ i ∈ Ioc 0 k, g i :=
    sum_bij' (fun i _ => k + 1 - i) (fun i _ => k + 1 - i)
      (fun _ hi => flip hi) (fun _ hi => flip hi) twice twice (fun _ _ => rfl)
  have hs : (∑ i ∈ Ioc 0 k, (g i + g (k + 1 - i))) < ∑ _i ∈ Ioc 0 k, (0 : ℝ) := by
    apply sum_lt_sum_of_nonempty ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩
    intro i hi
    have hj := flip hi
    have := mem_Ioc.mp hi
    exact pair (hp i hi) (hp _ hj) (by omega) (hm _ hi _ hj) (hm _ hj _ hi)
  rw [sum_add_distrib,hf,sum_const_zero] at hs
  change (∑ i ∈ Ioc 0 k, g i) < 0
  linarith

theorem strict (hk : 0 < k) (hd : 0 < d) (x : ℕ) :
    (∑ i ∈ Ioc 0 k, weight k i * growth x d i) < 0 := by
  apply negative hk
  · intro i hi
    have := (mem_Ioc.mp hi).1
    exact log_pos (lt_add_of_pos_right _ (by positivity))
  intro i hi j _ hij
  have := (mem_Ioc.mp hi).1
  apply log_le_log (by positivity)
  exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add_right (by exact_mod_cast hij) _)) _

end
end Erdos677.DemandDrift
