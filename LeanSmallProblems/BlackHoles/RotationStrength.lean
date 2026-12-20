module
public import LeanSmallProblems.BlackHoles.RotationPotential

/-! # Charge-dependent coupling bounds for balanced rotating backgrounds -/
@[expose] public section
noncomputable section
namespace RotationStrength
open RotationSplit

/-- Pay only for the negative part of the curvature. -/
theorem shifted {s c : ℝ} (hc : 0 ≤ c) (hs : s ^ 2 ≤ 1 + c)
    (a : Base) (z d : Pair) (t : ℝ) :
    0 ≤ transverse s a z d + c * (a.X ^ 2 + a.Y ^ 2) * (z.e ^ 2 + z.b ^ 2 + z.u ^ 2)
      - 2 * t * (z.e * d.e + z.b * d.b + z.u * d.u) + t ^ 2 * (z.e ^ 2 + z.b ^ 2 + z.u ^ 2) := by
  let v : Pair := ⟨d.e - t * z.e, d.b - t * z.b, d.u - t * z.u⟩
  have h : 0 ≤ squares s a z v := by unfold squares; positivity
  have H := add_nonneg h (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (a.X * z.e - a.Y * z.b)))
    (mul_nonneg hc (add_nonneg (sq_nonneg (a.X * z.b + a.Y * z.e))
      (mul_nonneg (add_nonneg (sq_nonneg a.X) (sq_nonneg a.Y)) (sq_nonneg z.u)))))
  refine H.trans_eq ?_
  rw [transverse_squares]
  unfold squares v
  dsimp only
  ring

/-- Bound S Δ a² relative to K². Here R-P is the distance from the horizon. -/
theorem spin {R P a S Δ : ℝ} (hp : 0 < P) (hr : P ≤ R)
    (hs : S ≤ 1) (hd : 0 ≤ Δ) (hu : Δ ≤ R * (R - P)) :
    4 * R * (S * Δ * a ^ 2) ≤ (R - P) * (R ^ 2 + a ^ 2) ^ 2 := by
  have hR := hp.trans_le hr
  have h1 := (mul_le_of_le_one_left hd hs).trans hu
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4 * R * a ^ 2 by positivity)
  linarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (R ^ 2 - a ^ 2))]

/-- B = S Δ a² and D = K²-B. -/
theorem fraction {R P K B : ℝ} (hp : 0 < P) (hr : P ≤ R) (hb : 0 ≤ B)
    (hd : 4 * R * B ≤ (R - P) * K ^ 2) :
    P * (K ^ 2 + B) ≤ R * (K ^ 2 - B) := by
  linarith [mul_nonneg (sub_nonneg.mpr hr) hb, mul_nonneg hp.le hb]

theorem background {R P Sig K B q : ℝ} (hp : 0 < P) (hr : P ≤ R)
    (hz : R ^ 2 ≤ Sig) (hb : 0 ≤ B) (hd : 4 * R * B ≤ (R - P) * K ^ 2)
    (hv : 0 < K ^ 2 - B) :
    q ^ 2 * (K ^ 2 + B) / (Sig * (K ^ 2 - B)) ≤ q ^ 2 / (P * R) := by
  have hR := hp.trans_le hr
  have hZ : 0 < Sig := lt_of_lt_of_le (by positivity) hz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left (fraction hp hr hb hd) hR.le
  have h1 := mul_le_mul_of_nonneg_right hz hv.le
  calc
    _ = q ^ 2 * (R * (P * (K ^ 2 + B))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg q)

theorem weight {h k x : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    (h + k + 2 * Real.sqrt h * Real.sqrt k) * x ≤ (h + k * x) * (1 + x) := by
  have h1 := sq_nonneg (Real.sqrt h - Real.sqrt k * x)
  rw [sub_sq, mul_pow, Real.sq_sqrt hh, Real.sq_sqrt hk] at h1
  linarith

theorem potential {h k x q c Z : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hx : 0 < x) (hc : 0 ≤ c)
    (hz : Z ≤ q ^ 2 / ((h + k) * (h / x + k))) :
    c * Z ≤ (4 * c * q ^ 2 / ((h + k) * (h + k + 2 * Real.sqrt h * Real.sqrt k))) *
      ((1 + x) / 4) := by
  refine (mul_le_mul_of_nonneg_left hz hc).trans ?_
  have ht := mul_le_mul_of_nonneg_left (weight (x := x) hh.le hk)
    (show 0 ≤ c * q ^ 2 by positivity)
  field_simp
  linarith

theorem universal {P q c w : ℝ} (hp : 0 < P) (hq : q ^ 2 < P ^ 2)
    (hc : c ≤ 1 / 4) (hw : 0 ≤ w) :
    4 * c * q ^ 2 / (P * (P + w)) < 1 := by
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg q)]

end RotationStrength
