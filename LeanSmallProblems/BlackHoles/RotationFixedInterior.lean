module
public import LeanSmallProblems.BlackHoles.RotationRangeHorizon

/-! # Radial continuation through a horizon and angular curvature -/
@[expose] public section
noncomputable section
namespace RotationFixedInterior

theorem discriminant (q h : ℝ) : (2 * q - h) ^ 2 - 4 * q * (q - h) = h ^ 2 := by ring

theorem identity {q h B G U D v : ℝ} (hd : D = q * (q - h))
    (he : (-(D * G) + (2 * q - h) * B / 2) ^ 2 - h ^ 2 * B ^ 2 / 4 +
     D ^ 2 * B ^ 2 * U / 4 = D * v) (hn : D ≠ 0) :
    D * G ^ 2 - (2 * q - h) * B * G + B ^ 2 + D * B ^ 2 * U / 4 = v := by
  apply mul_left_cancel₀ hn
  rw [hd] at he ⊢
  linarith

theorem no_inner {F : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hc : ContinuousOn F (Set.Icc 0 h))
    (hd : ∀ q ∈ Set.Ioo 0 h, 0 < deriv F q)
    (h₀ : F 0 = 0) (h₁ : F h = 0) : False := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) h) hc
    (by simpa only [interior_Icc] using hd)
  have he := hm (Set.left_mem_Icc.mpr hh.le) (Set.right_mem_Icc.mpr hh.le) hh
  linarith

theorem cutoff {H q L d : ℝ} (hd : 1 ≤ d) (hq : q < 0)
    (hl : 0 < L) (ht : L ≤ H + q * d) : -H < q := by nlinarith

theorem curvature {D L G P : ℝ} (hd : 2 * L ^ 2 ≤ D) (hl : 0 < L)
    (hg : 1 ≤ G) (hp : 0 < P) :
    (1 - D * (G / L) ^ 2) / P ≤ -1 / P := by
  apply div_le_div_of_nonneg_right _ hp.le
  have hd' : 0 ≤ D := by nlinarith
  have ht := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ G ^ 2 by nlinarith) hd'
  field_simp
  nlinarith

theorem extremal_order {k v ev : ℝ} (hk : 0 < k) (hv : 0 < v)
    (he : 2 * ev / v = k * (k + 1)) :
    0 < ev := by
  rw [div_eq_iff hv.ne'] at he
  have h : 0 < k * (k + 1) * v := by positivity
  linarith

end RotationFixedInterior
