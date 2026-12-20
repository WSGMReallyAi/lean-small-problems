module
public import LeanSmallProblems.BlackHoles.RotationScaleRate

/-! # Transfer to other centers and detection of axial mass -/
@[expose] public section
noncomputable section
namespace RotationAxisLine

theorem transfer {d d' h h' q q' a b c : ℝ}
    (he : q = d / 2 - h) (he' : q' = d' / 2 - h')
    (hh : 0 ≤ h) (hb : h ≤ 5 / 2) (hh' : 0 ≤ h') (hb' : h' ≤ 5 / 2)
    (ha : |q - a| ≤ c) (ha' : |q' - b| ≤ c) (hc : |a - b| ≤ c) :
    |d - d'| ≤ 6 * c + 5 := by
  rw [abs_le] at ha ha' hc ⊢
  constructor <;> linarith

theorem propagate (d e : ℕ → ℝ) {c : ℝ}
    (ha : ∀ n, |d n - e n| ≤ c) (hd : ∀ b, ∃ N, ∀ n ≥ N, b ≤ d n) :
    ∀ b, ∃ N, ∀ n ≥ N, b ≤ e n := by
  intro b
  obtain ⟨N, hN⟩ := hd (b + c)
  exact ⟨N, fun n hn => by linarith only [hN n hn, (abs_le.mp (ha n)).2]⟩

theorem capacity {b x : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → x ^ 2 ≤ b * ε) : x = 0 := by
  by_contra he
  have hp : 0 < b + 1 := by linarith
  have ht := h (x ^ 2 / (b + 1)) (div_pos (by positivity) hp)
  rw [← mul_div_assoc, le_div_iff₀ hp] at ht
  nlinarith [sq_pos_of_ne_zero he]

theorem density {c k : ℝ} (h : ∀ δ : ℝ, 0 < δ → c ≤ 2 * k + δ) :
    c / 2 ≤ k := by
  by_contra! ht
  have hp : 0 < (c - 2 * k) / 2 := by linarith
  linarith only [ht, h _ hp]

end RotationAxisLine
