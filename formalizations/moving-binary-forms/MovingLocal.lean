module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Two algebraic/filter components of the J -> M argument.  These
prove the local archimedean/nonarchimedean estimate and the counterexample
scale extraction, not the full uniform height theorem. -/

@[expose] public section
namespace Erdos677.OpenAIBridge

open Filter

/-- The pointwise inequality in the arithmetic Jacobian bridge.
Here x = |x|_v, t = |x - beta_j|_v, b = |beta_j|_v,
delta = |beta_a - beta_j|_v, and c = 1 or 2. -/
theorem local_height_estimate
    (x t b delta c : ℝ) (ht : 0 < t) (hd : 0 < delta) (hc : 1 ≤ c)
    (hsep : delta ≤ c * t) (htri : x ≤ c * max t b) :
    max 1 x ≤ c ^ 2 * t * max 1 b * max 1 delta⁻¹ := by
  have hc0 : 0 ≤ c := by linarith
  have hI : 0 ≤ max 1 delta⁻¹ := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hB : 0 ≤ max 1 b := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have h1 : 1 ≤ c * t * max 1 delta⁻¹ := by
    calc
      1 = delta * delta⁻¹ := (mul_inv_cancel₀ hd.ne').symm
      _ ≤ delta * max 1 delta⁻¹ := mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hsep hI
  have ht' : t ≤ c * t := by nlinarith
  have hct : 0 ≤ c * t := mul_nonneg hc0 ht.le
  have ht'' : t ≤ (c * t * max 1 delta⁻¹) * max 1 b := by
    calc
      _ ≤ c * t := ht'
      _ = c * t * 1 := by ring
      _ ≤ c * t * max 1 delta⁻¹ := mul_le_mul_of_nonneg_left (le_max_left _ _) hct
      _ = (c * t * max 1 delta⁻¹) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hb' : b ≤ (c * t * max 1 delta⁻¹) * max 1 b := by
    calc
      _ ≤ max 1 b := le_max_right _ _
      _ = 1 * max 1 b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hB
  have hM : 1 ≤ (c * t * max 1 delta⁻¹) * max 1 b := by
    calc
      _ ≤ c * t * max 1 delta⁻¹ := h1
      _ = (c * t * max 1 delta⁻¹) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hprod : 0 ≤ (c * t * max 1 delta⁻¹) * max 1 b := by positivity
  have hprod' : (c * t * max 1 delta⁻¹) * max 1 b ≤
      c * ((c * t * max 1 delta⁻¹) * max 1 b) := by nlinarith
  apply max_le
  · exact hM.trans (hprod'.trans_eq (by ring))
  · exact htri.trans ((mul_le_mul_of_nonneg_left (max_le ht'' hb') hc0).trans_eq (by ring))

/-- Extract scale divergence and sublinear coefficient cost from a sequence
of increasingly strong failures of a uniform height inequality. -/
theorem bad_scale (c : ℝ) (hc : 0 < c) (H E R : ℕ → ℝ)
    (hE : ∀ n, 1 ≤ E n) (hR : ∀ n, 0 ≤ R n)
    (bad : ∀ n, R n + (n : ℝ) * E n < c * H n) :
    Tendsto H atTop atTop ∧ ∀ eps : ℝ, 0 < eps →
      ∀ᶠ n in atTop, E n ≤ eps * H n := by
  constructor
  · apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge (c * b)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul : (n : ℝ) ≤ (n : ℝ) * E n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hE n) (Nat.cast_nonneg n)
    have hlt : c * b < c * H n := (hN.trans (hcast.trans hmul)).trans_lt (by linarith [bad n, hR n])
    exact (lt_of_mul_lt_mul_left hlt hc.le).le
  · intro eps heps
    obtain ⟨N, hN⟩ := exists_nat_ge (c / eps)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcN : c ≤ eps * (n : ℝ) := by
      have := (div_le_iff₀ heps).mp (hN.trans hcast)
      linarith
    have hmul : c * E n ≤ c * (eps * H n) := by
      calc
        _ ≤ (eps * (n : ℝ)) * E n := mul_le_mul_of_nonneg_right hcN (by linarith [hE n])
        _ = eps * ((n : ℝ) * E n) := by ring
        _ ≤ eps * (c * H n) := mul_le_mul_of_nonneg_left (by linarith [bad n, hR n]) heps.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left hmul hc

#print axioms local_height_estimate
#print axioms bad_scale

end Erdos677.OpenAIBridge
