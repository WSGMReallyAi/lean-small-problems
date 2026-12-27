module
public import LeanSmallProblems.BlackHoles.RotationSeedVariance

/-! # The normalized electrostatic work and the mass image

Write t = q²/c², d = (M-c)/c, b = ‖∑ λᵢ αᵢ‖². The field equations
supply the quadratic constraint. The lemma on the interval image takes
the full image of b as input, without assuming any inverse formula for p.
-/
@[expose] public section
noncomputable section
namespace RotationImbalanceImage

def excess (t b : ℝ) : ℝ := t / (1 + Real.sqrt (1 + (1 + b) * t))

theorem positive {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) : 0 < excess t b := by
  unfold excess
  positivity

theorem constraint {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    2 * excess t b + (1 + b) * excess t b ^ 2 = t := by
  have h : 0 < 1 + Real.sqrt (1 + (1 + b) * t) := by positivity
  unfold excess
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + t * (1 + b) by positivity)]

theorem unique {t b d : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : 2 * d + (1 + b) * d ^ 2 = t) : d = excess t b := by
  have hp := positive ht hb
  have h : 0 < 2 + (1 + b) * (d + excess t b) := by positivity
  apply mul_left_cancel₀ h.ne'
  linarith only [he, constraint ht hb]

theorem antitone {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a < b) :
    excess t b < excess t a := by
  have h : 1 + (1 + a) * t < 1 + (1 + b) * t := by nlinarith
  exact div_lt_div_of_pos_left ht (by positivity)
    (by gcongr)

theorem mass_image {P : Type*} (d b : P → ℝ) {t lo hi : ℝ}
    (ht : 0 < t) (hl : 0 ≤ lo) (hle : lo ≤ hi)
    (himage : Set.range b = Set.Icc lo hi)
    (hn : ∀ p, 0 ≤ d p)
    (he : ∀ p, 2 * d p + (1 + b p) * d p ^ 2 = t) :
    Set.range d = Set.Icc (excess t hi) (excess t lo) := by
  have h₀ (p : P) : b p ∈ Set.Icc lo hi := himage ▸ Set.mem_range_self p
  have h₁ (p : P) : d p = excess t (b p) :=
    unique ht (hl.trans (h₀ p).1) (hn p) (he p)
  have ha : AntitoneOn (excess t) (Set.Icc lo hi) := by
    intro x hx y _ hxy
    rcases hxy.eq_or_lt with h | h
    · exact le_of_eq (by rw [h])
    · exact (antitone ht (hl.trans hx.1) h).le
  have hc : ContinuousOn (excess t) (Set.Icc lo hi) := by
    unfold excess
    exact continuousOn_const.div (continuousOn_const.add
      ((continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul
        continuousOn_const)).sqrt)) (fun x _ => ne_of_gt (by positivity))
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    rw [h₁]
    exact ⟨ha (h₀ p) (Set.right_mem_Icc.mpr hle) (h₀ p).2,
      ha (Set.left_mem_Icc.mpr hle) (h₀ p) (h₀ p).1⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc' hle hc hx
    rw [← himage] at hy
    obtain ⟨p, rfl⟩ := hy
    exact ⟨p, h₁ p⟩

end RotationImbalanceImage
