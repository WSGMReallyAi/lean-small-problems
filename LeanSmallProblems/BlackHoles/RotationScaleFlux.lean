module
public import LeanSmallProblems.BlackHoles.RotationLensTest

/-! # Consequences of the mixed Maxwell flux identities -/
@[expose] public section
noncomputable section
namespace RotationScaleFlux

variable {ι : Type*}

theorem minor (q p : ι → ℝ) (b : ι → ι → ℝ)
    (h : ∀ i j, b i j = q i * p j) (i j k l : ι) :
    b i j * b k l = b i l * b k j := by
  simp only [h]
  ring

theorem aligned (q p : ι → ℝ) (h : ∀ i j, q i * p j = q j * p i)
    (i : ι) (hi : q i ≠ 0) : ∃ c : ℝ, ∀ j, p j = c * q j := by
  refine ⟨p i / q i, fun j => ?_⟩
  field_simp
  linarith only [h i j]

theorem polarized [Fintype ι] (q p c : ι → ℝ) (b : ι → ι → ℝ)
    (h : ∀ i j, b i j = q i * p j) :
    (∑ i, ∑ j, c i * c j * b i j) = (∑ i, c i * q i) * ∑ j, c j * p j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  ring

theorem balance {e b s w : ℝ} (h : e - b = w) (g : e + s = w) :
    s = -b ∧ (w = 0 → e = b) := by
  constructor
  · linarith
  intro hw
  linarith

theorem speed {e b s a : ℝ} (hb : 0 < b) (h : s = -b) (he : e = b)
    (hs : s ^ 2 ≤ e * a) : b ≤ a := by
  apply le_of_mul_le_mul_left _ hb
  rw [he, h, neg_sq, sq] at hs
  exact hs

theorem rigid {e b s a : ℝ} (hb : 0 ≤ b) (h : s = -b) (he : e = b)
    (hs : s ^ 2 ≤ e * a) (ha : b ≠ 0 → a < b) : e = 0 ∧ b = 0 := by
  rcases hb.eq_or_lt with h₀|h₀
  · exact ⟨he.trans h₀.symm, h₀.symm⟩
  exact False.elim ((ha h₀.ne').not_ge (speed h₀ h he hs))

end RotationScaleFlux
