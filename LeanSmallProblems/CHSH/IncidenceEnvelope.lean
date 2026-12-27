module
public import LeanSmallProblems.CHSH.IncidenceAtoms

/-! # Uniform bound for every atom list and every neighbourhood -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Incidence

variable {J : Type*} [Fintype J]

def d (J : Type*) [Fintype J] : ℝ := Fintype.card J

def average (J : Type*) [Fintype J] : Form J :=
  (d J)⁻¹ • ∑ l, rankOne (coord l)

theorem average_apply (z : J → ℝ) : average J z = (d J)⁻¹ * ∑ l, (z l) ^ 2 := by
  simp only [average, smul_apply, smul_eq_mul, sum_apply, rankOne_apply, coord_apply]

theorem average_nonneg (z : J → ℝ) : 0 ≤ average J z := by
  rw [average_apply]
  unfold d
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

def envelope (J : Type*) [Fintype J] (K : ℝ) : Form J :=
  average J + K • energy univ

theorem envelope_apply (K : ℝ) (z : J → ℝ) :
    envelope J K z = average J z + K * energy univ z := rfl

theorem envelope_nonneg {K : ℝ} (hK : 0 ≤ K) (z : J → ℝ) : 0 ≤ envelope J K z :=
  add_nonneg (average_nonneg z) (mul_nonneg hK (energy_nonneg _ z))

theorem star_le (j : J) (z : J → ℝ) :
    ∑ l, (z j - z l) ^ 2 ≤ energy univ z := by
  rw [energy_apply]
  exact single_le_sum (f := fun i => ∑ l, (z i - z l) ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)

omit [Fintype J] in
theorem second_group {e : ℝ} (he : 0 < e) (x y : ℝ) :
    e * (x + e⁻¹ * (y - x)) ^ 2 ≤ 2 * e * x ^ 2 + 2 * e⁻¹ * (x - y) ^ 2 := by
  field_simp
  nlinarith only [sq_nonneg (e * x - (y - x))]

theorem list_le {e : ℝ} (he : 0 < e) (j : J) (z : J → ℝ) :
    ∑ h, atom e j h z ≤
      (1 + 2 * d J * e) * z j ^ 2 + 3 * e⁻¹ * energy univ z := by
  have hs := sum_le_sum (s := univ) (fun l _ => second_group he (z j) (z l))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at hs
  have hh := mul_le_mul_of_nonneg_left (star_le j z) (show 0 ≤ 2 * e⁻¹ by positivity)
  rw [frame_apply, ← mul_sum]
  unfold d
  linarith only [hs, hh, energy_nonneg univ z, mul_nonneg he.le (sq_nonneg (z j))]

omit [Fintype J] in
theorem young {e : ℝ} (he : 0 < e) (x y : ℝ) :
    x ^ 2 ≤ (1 + e) * y ^ 2 + (1 + e⁻¹) * (x - y) ^ 2 := by
  field_simp
  nlinarith only [sq_nonneg (e * y - (x - y))]

theorem coord_le {e : ℝ} (he : 0 < e) (hd : 2 ≤ d J) (j : J) (z : J → ℝ) :
    z j ^ 2 ≤ (1 + e) * average J z + ((1 + e⁻¹) * (d J)⁻¹) * energy univ z := by
  have hs := sum_le_sum (s := univ) (fun l _ => young he (z j) (z l))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at hs
  have hh := mul_le_mul_of_nonneg_left (star_le j z) (show 0 ≤ 1 + e⁻¹ by positivity)
  have h0 : 0 < d J := by linarith
  rw [average_apply]
  apply le_of_mul_le_mul_left _ h0
  simp only [d] at *
  linear_combination hs + hh - ((1 + e) * (∑ l, z l ^ 2) +
    (1 + e⁻¹) * energy univ z) * mul_inv_cancel₀ h0.ne'

/-- Calibration of the construction, independent of all rows. -/
structure Scale (J : Type*) [Fintype J] where
  e : ℝ
  K : ℝ
  two : 2 ≤ d J
  pos : 0 < e
  small : 4 * d J * e ≤ 1
  large : 5 * e⁻¹ ≤ K

namespace Scale

variable (s : Scale J)

include s in
theorem d_pos : 0 < d J := lt_of_lt_of_le (by norm_num) s.two

theorem e_le : s.e ≤ 1 := by nlinarith only [s.pos, s.small, s.two]

theorem K_pos : 0 < s.K := lt_of_lt_of_le (mul_pos (by norm_num) (inv_pos.mpr s.pos)) s.large

def scale : ℝ := 1 + 4 * d J * s.e

theorem one_le : 1 ≤ s.scale := by
  have hd := s.d_pos
  have he := s.pos
  unfold scale
  exact le_add_of_nonneg_right (by positivity)

theorem scale_le : s.scale ≤ 2 := by unfold scale; linarith only [s.small]

theorem factor : (1 + 2 * d J * s.e) * (1 + s.e) ≤ s.scale := by
  unfold scale
  nlinarith only [s.pos, mul_le_mul_of_nonneg_right s.two s.pos.le,
    mul_le_mul_of_nonneg_right s.small s.pos.le]

theorem tail_factor :
    (1 + 2 * d J * s.e) * ((1 + s.e⁻¹) * (d J)⁻¹) + 3 * s.e⁻¹ ≤ s.scale * s.K := by
  have hi : 1 ≤ s.e⁻¹ := (one_le_inv₀ s.pos).mpr s.e_le
  have h1 : (1 + 2 * d J * s.e) * (1 + s.e⁻¹) ≤ 2 * (1 + s.e⁻¹) :=
    mul_le_mul_of_nonneg_right (by linarith only [s.small]) (by linarith)
  have h2 : 2 * (1 + s.e⁻¹) ≤ 2 * s.e⁻¹ * d J := by
    nlinarith only [hi, s.two]
  have h3 := (mul_inv_le_iff₀ s.d_pos).mpr (h1.trans h2)
  rw [← mul_assoc]
  linarith only [h3, s.large, le_mul_of_one_le_left s.K_pos.le s.one_le]


theorem frame_le (j : J) (z : J → ℝ) :
    ∑ h, atom s.e j h z ≤ s.scale * envelope J s.K z := by
  have hp := s.pos
  have hd := s.d_pos
  have hc := mul_le_mul_of_nonneg_left (coord_le s.pos s.two j z)
    (show 0 ≤ 1 + 2 * d J * s.e by positivity)
  rw [envelope_apply]
  linear_combination list_le s.pos j z + hc +
    mul_le_mul_of_nonneg_right s.factor (average_nonneg z) +
    mul_le_mul_of_nonneg_right s.tail_factor (energy_nonneg univ z)

theorem block_le {G : Finset J} (hG : G.Nonempty) (z : J → ℝ) :
    block s.e G z ≤ s.scale * envelope J s.K z := by
  classical
  obtain ⟨j, hj⟩ := hG
  rw [← decompose s.pos hj]
  exact le_trans (sum_le_sum fun h _ => mul_le_of_le_one_left
    (atom_nonneg s.pos s.e_le j h z) (coef_bounds hj h).2) (s.frame_le j z)


end Scale

end CHSH.Incidence
