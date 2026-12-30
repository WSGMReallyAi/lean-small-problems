module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! The final quantitative step from the paper's logarithmic d=3,4
moving-form inequality at eta=1/4 to the natural-power bound required
by MovingForms.Price. This does NOT prove the moving-form inequality;
it removes the analytic-to-discrete translation after that inequality. -/

@[expose] public section
namespace Erdos677.OpenAIBridge

theorem logPriceToPower (C : ℝ) :
    ∃ e : ℕ, ∀ (n d H R : ℕ), 0 < n → 2 ≤ d → 2 ≤ H → 0 < R →
      ((d : ℝ) - 1 - 1/4) * Real.log n ≤ Real.log R + C * (1 + Real.log H) →
      n ^ (4 * d - 5) ≤ H ^ e * R ^ 4 := by
  obtain ⟨e, he⟩ := exists_nat_ge (4 * max C 0 * (1 + (Real.log 2)⁻¹))
  refine ⟨e, ?_⟩
  intro n d H R hn hd hH hR hlog
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHreal : 2 ≤ (H : ℝ) := by exact_mod_cast hH
  have hL : Real.log 2 ≤ Real.log (H : ℝ) :=
    Real.log_le_log (by norm_num) hHreal
  have hL0 : 0 ≤ Real.log (H : ℝ) := h2.le.trans hL
  have hunit : 1 ≤ Real.log (H : ℝ) / Real.log 2 := (one_le_div h2).mpr hL
  have hscale : 1 + Real.log (H : ℝ) ≤ (1 + (Real.log 2)⁻¹) * Real.log (H : ℝ) := by
    rw [add_mul, one_mul, inv_mul_eq_div]
    linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hscale' : 4 * C * (1 + Real.log (H : ℝ)) ≤ (e : ℝ) * Real.log (H : ℝ) := by
    calc
      _ ≤ 4 * max C 0 * (1 + Real.log (H : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
          (by linarith)
      _ ≤ 4 * max C 0 * ((1 + (Real.log 2)⁻¹) * Real.log (H : ℝ)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (4 * max C 0 * (1 + (Real.log 2)⁻¹)) * Real.log (H : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he hL0
  have hExp : ((4 * d - 5 : ℕ) : ℝ) = 4 * (d : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega : 5 ≤ 4 * d)]
    push_cast
    ring
  have hN0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hH0 : 0 < (H : ℝ) := by positivity
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hR
  have hpow : (n : ℝ) ^ (4*d-5) ≤ (H : ℝ)^e * (R : ℝ)^4 := by
    apply (Real.log_le_log_iff (pow_pos hN0 _) (mul_pos (pow_pos hH0 _) (pow_pos hR0 _))).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow, hExp]
    norm_num
    calc
      (4 * (d : ℝ) - 5) * Real.log (n : ℝ) =
          4 * (((d : ℝ) - 1 - 1/4) * Real.log (n : ℝ)) := by ring
      _ ≤ 4 * (Real.log (R : ℝ) + C * (1 + Real.log (H : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ = 4 * Real.log (R : ℝ) + 4 * C * (1 + Real.log (H : ℝ)) := by ring
      _ ≤ (e : ℝ) * Real.log (H : ℝ) + 4 * Real.log (R : ℝ) := by linarith
  exact_mod_cast hpow

#print axioms logPriceToPower
end Erdos677.OpenAIBridge
