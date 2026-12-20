module
public import LeanSmallProblems.BlackHoles.RotationRangeMass

/-! # Comparing optical length, nonextremality and mixed charges -/
@[expose] public section
noncomputable section
namespace RotationFixedMass

theorem speed {t h s v : ℝ} (hh : 0 ≤ h) (ht : h < t) (hs : 0 ≤ s)
    (he : t ^ 2 + s = h ^ 2 + 4 * v) :
    Real.sqrt v * Real.sqrt (h ^ 2 + 4 * v) ≤ 2 * t * v / Real.sqrt (t ^ 2 - h ^ 2) := by
  have hd : 0 < t ^ 2 - h ^ 2 := by nlinarith
  have hv : 0 < v := by linarith
  have ht₀ := hh.trans_lt ht
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hd)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt (by positivity), Real.sq_sqrt hd.le]
  have ha := mul_nonneg (mul_nonneg hv.le (sq_nonneg h)) hs
  linear_combination v * h ^ 2 * he + ha

theorem endpoint {m h w : ℝ} (hw : 0 ≤ w) (hm : h ^ 2 ≤ m ^ 2)
    (he : w ≤ Real.sqrt (m ^ 2 - h ^ 2)) : w ^ 2 + h ^ 2 ≤ m ^ 2 := by
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hm), pow_le_pow_left₀ hw he 2]

theorem penalty {m h w H : ℝ} (ha : w ^ 2 + h ^ 2 ≤ m ^ 2)
    (hr : 0 < H) (hu : 2 * H ≤ m + h) (hl : w ≤ 2 * H) (hw : 0 ≤ w) :
    H + w ^ 2 / (4 * H) ≤ m := by
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 4 * H)]
  by_cases h₁ : 2 * H ≤ m
  · nlinarith
  · nlinarith [sq_le_sq' (show -h ≤ 2 * H - m by linarith) (show 2 * H - m ≤ h by linarith)]

theorem rescale {K U : ℝ} (hk : 0 < K) (hu : 0 < U) :
    ∃ a : ℝ, 0 < a ∧ (a * K + U / a) ^ 2 = 4 * K * U := by
  let a := Real.sqrt (U / K)
  have ha : 0 < a := by unfold a; positivity
  have he : a ^ 2 * K = U := (eq_div_iff hk.ne').mp (Real.sq_sqrt (by positivity))
  refine ⟨a,ha,?_⟩
  rw [← he]
  field_simp
  ring

theorem mixture {K U V A B s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hu : A ≤ 4 * K * U) (hv : B ≤ 4 * K * V) :
    s * A + (1 - s) * B ≤ 4 * K * (s * U + (1 - s) * V) := by
  have ht' := sub_nonneg.mpr ht
  linear_combination s * hu + (1 - s) * hv

end RotationFixedMass
