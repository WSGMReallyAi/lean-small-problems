module

public import LeanSmallProblems.Erdos677.RayMixedBand

/-!
# 两点消元量的算术间距与首项符号
-/

@[expose] public section
namespace Erdos677.Ray

/-- h = k²，e = 3E。 -/
def pairNumerator (h D e J W : ℤ) : ℤ :=
  (h - 1) ^ 2 * (h - 4) * D * (420 * e * J - 672 * (h - 4) * D * W)
  - 768 * (h - 16) * (h - 4) ^ 2 * D ^ 4
  - 135 * (h - 1) ^ 2 * (h - 9) * e ^ 2
  + 384 * (h - 1) ^ 2 * (h - 4) ^ 2 * (3 * h - 13) * D ^ 2

noncomputable def pairObstruction (h D E J W : ℝ) : ℝ :=
  D * (E * J - 8 * (h - 4) / 15 * D * W)
  - 64 * (h - 16) * (h - 4) / (105 * (h - 1) ^ 2) * D ^ 4
  - 27 * (h - 9) / (28 * (h - 4)) * E ^ 2
  + 32 * (h - 4) * (3 * h - 13) / 105 * D ^ 2

theorem pair_integral {h D e J W : ℤ} (hh : 25 ≤ h) :
    1260 * ((h : ℝ) - 1) ^ 2 * (h - 4 : ℝ) *
      pairObstruction h D (e / 3 : ℝ) J W = (pairNumerator h D e J W : ℝ) := by
  have h₀ : (25 : ℝ) ≤ h := by exact_mod_cast hh
  have h₁ : (h : ℝ) - 1 ≠ 0 := by linarith
  have h₄ : (h : ℝ) - 4 ≠ 0 := by linarith
  unfold pairObstruction pairNumerator
  push_cast
  field_simp
  ring

theorem pair_sign {h v t : ℝ} (hh : 25 ≤ h) (hv : 0 ≤ v) (hV : v ≤ 25 / 4)
    (ht : 0 ≤ t) (hT : t ≤ 9 / 4) :
    (659 * h - 70331) * v * t - (144 * h + 79344) * (v + t) - 8496 * h + 36144 <
      -400 * h := by
  have hv' := mul_le_mul_of_nonneg_right hV ht
  have ht' := mul_le_mul_of_nonneg_left hT hv
  have he : 659 * v * t - 144 * (v + t) ≤ 8096 := by
    linarith only [hv',ht',hT]
  linarith only [mul_nonneg hv ht,hv,ht,hh,mul_le_mul_of_nonneg_left he
    (show 0 ≤ h - 25 by linarith only [hh])]

/-- 解析估计只须给出符号及上界，两者由同一消元量承载。 -/
theorem pair_exclusion {h D e J W : ℤ} (hh : 25 ≤ h)
    (hs : pairObstruction h D (e / 3 : ℝ) J W < 0)
    (hb : 1260 * ((h : ℝ) - 1) ^ 2 * (h - 4 : ℝ) *
      |pairObstruction h D (e / 3 : ℝ) J W| < 1) : False := by
  have hp : (0 : ℝ) < (h : ℝ) - 4 := by
    have : (25 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hm : (0 : ℝ) < 1260 * ((h : ℝ) - 1) ^ 2 * (h - 4 : ℝ) := by
    have : (0 : ℝ) < (h : ℝ) - 1 := by linarith
    positivity
  have hn := mul_neg_of_pos_of_neg hm hs
  rw [abs_of_neg hs, mul_neg, pair_integral hh] at hb
  rw [pair_integral hh] at hn
  have hl : pairNumerator h D e J W < 0 := by exact_mod_cast hn
  have hu : -pairNumerator h D e J W < 1 := by exact_mod_cast hb
  omega

end Erdos677.Ray
