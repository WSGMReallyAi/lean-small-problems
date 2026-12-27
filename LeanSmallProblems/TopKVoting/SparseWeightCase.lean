module

public import LeanSmallProblems.TopKVoting.SparseWitness

/-! # A small arithmetic lemma for the four-mark reserve separation -/

@[expose] public section
noncomputable section
namespace TopKVoting.SparseWeightCase

set_option maxHeartbeats 1100000 in
-- Separate the three large demands first, before the shorter cases.
theorem bound (a b c d e f g j k t : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1)
    (hg : g = 0 ∨ g = 1) (hj : j = 0 ∨ j = 1) (hk : k = 0 ∨ k = 1)
    (ht : 0 ≤ t) (hu : a = 1 → 185 ≤ t) (hv : c = 1 → 185 ≤ t) (hw : f = 1 → 185 ≤ t)
    (h₁ : a = 1 → c = 1 → f = 1 → 252 ≤ t)
    (h₂ : b = 1 → c = 1 → f = 1 → 242 ≤ t)
    (h₃ : a = 1 → c = 1 → j = 1 → 195 ≤ t)
    (h₄ : a = 1 → e = 1 → f = 1 → 210 ≤ t)
    (h₅ : b = 1 → d = 1 → e = 1 → f = 1 → 188 ≤ t)
    (h₆ : b = 1 → 114 ≤ t) (h₇ : b = 1 → k = 1 → 134 ≤ t)
    (h₈ : e = 1 → 50 ≤ t) (h₉ : e = 1 → g = 1 → 70 ≤ t)
    (h₁₀ : d = 1 → 30 ≤ t) (h₁₁ : d = 1 → j = 1 → 50 ≤ t)
    (h₁₂ : g = 1 → 20 ≤ t) (h₁₃ : j = 1 → 20 ≤ t) (h₁₄ : k = 1 → 20 ≤ t)
    (h₁₅ : g = 1 → j = 1 → k = 1 → 30 ≤ t) :
    10*a + 64*b + 54*c + 10*d + 20*e + 64*f + 10*g + 10*j + 10*k ≤ t := by
  have h₂₀ : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧ j ≤ 1 ∧ k ≤ 1 := by
    grind
  rcases hc with hc|hc <;> rcases hf with hf|hf <;> rcases hb with hb|hb <;> grind

end TopKVoting.SparseWeightCase
