module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # A common weighted Jacobi threshold for the two axial limits -/
@[expose] public section
noncomputable section
namespace RotationAxisJacobi

variable {ι : Type*}

def quotients (Q W : ι → ℝ) : Set ℝ := Set.range (fun x => Q x / W x)

theorem criterion {Q W : ι → ℝ} {l : ℝ} (hw : ∀ x, 0 < W x)
    (hl : IsGLB (quotients Q W) l) (p : ℝ) :
    (∀ x, 0 ≤ Q x + p * W x) ↔ -p ≤ l := by
  constructor
  · intro h
    apply hl.2
    rintro _ ⟨x, rfl⟩
    rw [le_div_iff₀ (hw x)]
    linarith [h x]
  intro h x
  have hx : -p ≤ Q x / W x := h.trans (hl.1 ⟨x, rfl⟩)
  rw [le_div_iff₀ (hw x)] at hx
  linarith

theorem floor {Q W : ι → ℝ} {l : ℝ} (hw : ∀ x, 0 < W x)
    (hl : IsGLB (quotients Q W) l)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ x, Q x ≤ ε * W x) : l ≤ 0 := by
  by_contra! h
  obtain ⟨x, hx⟩ := ht (l / 2) (by positivity)
  have hlx : l ≤ Q x / W x := hl.1 ⟨x, rfl⟩
  rw [le_div_iff₀ (hw x)] at hlx
  linarith only [hx, hlx, mul_pos h (hw x)]

theorem both {Q W : ι → ℝ} {l : ℝ} (hw : ∀ x, 0 < W x)
    (hl : IsGLB (quotients Q W) l) (ht : l ≤ 0) :
    ((∀ x, 0 ≤ Q x) ↔ l = 0) ∧
    ((∀ x, 0 ≤ Q x + W x / 4) ↔ -1 / 4 ≤ l) := by
  constructor
  · have h := criterion hw hl 0
    simp only [zero_mul, add_zero, neg_zero] at h
    rw [h]
    exact ⟨fun he => le_antisymm ht he, fun he => he.ge⟩
  · simpa only [div_eq_mul_inv, one_mul, neg_mul, mul_comm] using
      criterion hw hl (1 / 4)

theorem hardy (a f g : ℝ) :
    (g - a * f / 2) ^ 2 = g ^ 2 - a * g * f + a ^ 2 / 4 * f ^ 2 := by ring

theorem tail {q d v w c : ℝ} (h : d - v ≤ q) (b : v ≤ d / 2 + c * w) :
    d / 2 + w ≤ q + (c + 1) * w := by linarith

theorem pure_curvature (a b c s x y : ℝ) :
    0 ≤ (a * x + y * s) ^ 2 + (b * y - x * s) ^ 2 + (2 * c) ^ 2 := by
  positivity

theorem sign {q w : ℝ} (hw : 0 < w) (h : q < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v, v ≤ ε * w → q + v < 0 := by
  refine ⟨-q / (2 * w), div_pos (neg_pos.mpr h) (by positivity), ?_⟩
  intro v hv
  have e : -q / (2 * w) * w = -q / 2 := by field_simp
  linarith

end RotationAxisJacobi
