module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Tactic.FieldSimp

/-! # Scalar estimates for the fifth order certificate -/
@[expose] public section
namespace RotationFifthBounds

theorem variance {m f z : ℝ} (hm : 749 / 1000 ≤ m)
    (hf : 0 ≤ f ∧ f ≤ 3 / 2500) (hz : 0 ≤ z ∧ z ≤ (1 / 1250 : ℝ) ^ 2) :
    332 / 1000 ≤ ((m - f) ^ 2 / 3 + z) / m ^ 2 ∧
    ((m - f) ^ 2 / 3 + z) / m ^ 2 ≤ 334 / 1000 := by
  have hp : 0 < m := by linarith
  have hs : 9983 / 10000 * m ≤ m - f := by linarith [hf.2]
  have hq := sq_pos_of_pos hp
  rw [le_div_iff₀ hq, div_le_iff₀ hq]
  constructor
  · nlinarith [hz.1, pow_le_pow_left₀ (by positivity) hs 2]
  nlinarith [hz.2, hf.1, hf.2]

theorem weighted {n : ℝ} (h : 0 ≤ n)
    (he : 1 / 10 * n ^ 2 ≤
      140 * (80 * 3e-8 : ℝ) ^ 2 + (40 * 3e-8 : ℝ) ^ 2 + 1e-12 * 3e-8 * 160 ^ 2) :
    n + 40 * 3e-8 < 1e-4 := by nlinarith

theorem iteration {x y c p : ℝ} (hx : 0 ≤ x) (hp : 0 < p)
    (h : y ≤ (16 * p ^ 2) ^ 4 * x ^ 2)
    (hb : (64 * p ^ 2) ^ 4 * x ≤ c) :
    (64 * (2 * p) ^ 2) ^ 4 * y ≤ c ^ 2 := by
  calc
    _ ≤ (64 * (2 * p) ^ 2) ^ 4 * ((16 * p ^ 2) ^ 4 * x ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((64 * p ^ 2) ^ 4 * x) ^ 2 := by ring
    _ ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hb 2

theorem source_error {r l p : ℝ} (hr : r ≤ 2e-10) (hl : l ≤ 8e-9) (hp : p ≤ 3e-8) :
    160 * r + 74 * l + 5 * 6.13 * p < 1.6e-6 := by linarith

theorem scalar_change {x : ℝ} (hx : x ≤ 1.6e-6) :
    2 * 6.13 * 5 * x ≤ 1e-4 ∧ 74 * x ≤ 1.2e-4 := by constructor <;> linarith

theorem propagation {a b c v w : ℝ} (ha : |a| ≤ 1e-4) (hb : |b| ≤ 1.2e-4)
    (hc : |c| ≤ 1 / 10) (hv : -17.6 < v ∧ v < -16.2)
    (he : |w - v| ≤ 13000 * |a| + 10000 * |b| + |c|) :
    -22 < w ∧ w < -12 := by
  rw [abs_le] at he
  constructor <;> linarith [he.1, he.2, hv.1, hv.2]

theorem bracket {f : ℝ → ℝ} (hm : StrictAntiOn f (Set.Icc 0 6.13))
    {t b : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 6.13)
    (he : f t = b) (hb : -1.27 < b ∧ b < -1.25)
    (hl : -1.25 < f 6.123) (hu : f 6.126 < -1.27) :
    6.123 < t ∧ t < 6.126 := by
  constructor
  · by_contra! h
    have hh := hm.antitoneOn ht (show (6.123 : ℝ) ∈ Set.Icc 0 6.13 by norm_num) h
    linarith [hb.2]
  by_contra! h
  have hh := hm.antitoneOn (show (6.126 : ℝ) ∈ Set.Icc 0 6.13 by norm_num) ht h
  linarith [hb.1]

end RotationFifthBounds
