module
public import LeanSmallProblems.BlackHoles.RotationFlowComparison

/-! # A nonlinear comparison principle for weighted radial paths -/
@[expose] public section
noncomputable section
namespace RotationConeAction
open Set

variable {X : Type*}

/-- R x y a c describes a transition with end-normalized cost c and
multiplier a on all previous costs. -/
def incoming (R : X → X → ℝ → ℝ → Prop) (o x : X) : Set ℝ :=
  {c | ∃ a, R o x a c}

theorem certificate (R : X → X → ℝ → ℝ → Prop) (o : X)
    (id : R o o 1 0) (reach : ∀ x, ∃ a c, R o x a c)
    (back : ∀ x, ∃ a c, R x o a c) (pos : ∀ x y a c, R x y a c → 0 < a)
    (chain : ∀ x y a c b d, R o x a c → R x y b d → R o y (a * b) (b * c + d)) :
    (∀ a c, R o o a c → 0 ≤ c) ↔
    ∃ S : X → ℝ, S o = 0 ∧ ∀ x y b d, R x y b d → S y ≤ b * S x + d := by
  constructor
  · intro loop
    have ne (x : X) : (incoming R o x).Nonempty := by
      obtain ⟨a, c, h⟩ := reach x
      exact ⟨c, a, h⟩
    have lb (x : X) : BddBelow (incoming R o x) := by
      obtain ⟨b, d, h⟩ := back x
      refine ⟨-d / b, ?_⟩
      rintro c ⟨a, hc⟩
      rw [div_le_iff₀ (pos _ _ _ _ h)]
      linarith [loop _ _ (chain x o a c b d hc h)]
    refine ⟨fun x => sInf (incoming R o x), le_antisymm ?_ ?_, ?_⟩
    · exact csInf_le (lb o) ⟨1, id⟩
    · apply le_csInf (ne o)
      rintro c ⟨a, h⟩
      exact loop a c h
    intro x y b d h
    have hp := pos x y b d h
    have e : (sInf (incoming R o y) - d) / b ≤ sInf (incoming R o x) := by
      apply le_csInf (ne x)
      rintro c ⟨a, hc⟩
      rw [div_le_iff₀ hp]
      have hu : sInf (incoming R o y) ≤ b * c + d :=
        csInf_le (lb y) ⟨a * b, chain x y a c b d hc h⟩
      linarith
    rw [div_le_iff₀ hp] at e
    linarith
  rintro ⟨S, hs, h⟩ a c hc
  simpa only [hs, mul_zero, zero_add] using h o o a c hc

theorem local_bound {q v p : ℝ} (hv : 0 ≤ v)
    (h : p ^ 2 ≤ 4 * q * v) (hq : 0 ≤ q) : p ≤ q + v := by
  nlinarith [sq_nonneg (q - v)]

theorem radial {k v a : ℝ} (ha : 0 < a) (hk : 0 < k) :
    0 ≤ a * k + v / a ↔ -v / k ≤ a ^ 2 := by
  rw [div_le_iff₀ hk]
  field_simp
  constructor <;> intro h <;> linarith

theorem spectral {k q b : ℝ} (hb : 0 < b) :
    4 * q / (1 + 4 * b) ≤ k ↔ q ≤ k / 4 + k * b := by
  rw [div_le_iff₀ (by positivity : 0 < 1 + 4 * b)]
  constructor <;> intro h <;> linarith

theorem shift {v k : ℝ} (hv : v < 0) (hk : 0 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, p ≤ ε → v + p * k < 0 := by
  have hp : 0 < k + 1 := by linarith
  refine ⟨-v / (k + 1), div_pos (neg_pos.mpr hv) hp, ?_⟩
  intro p h
  have ht := mul_le_mul_of_nonneg_right h hk
  have he := div_mul_cancel₀ (-v) hp.ne'
  linarith [div_pos (neg_pos.mpr hv) hp]

end RotationConeAction
