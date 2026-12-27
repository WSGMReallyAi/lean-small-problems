module
public import LeanSmallProblems.CHSH.IncidenceReadout

/-! # A positive definite state with a uniform readout and exact incidence probabilities -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Incidence

variable {J : Type*}

theorem variance (G : Finset J) (z : J → ℝ) :
    energy G z = 2 * (G.card * (∑ u ∈ G, z u ^ 2) - (∑ u ∈ G, z u) ^ 2) := by
  rw [energy_apply]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

theorem block_one {G : Finset J} (e : ℝ) (hG : G.Nonempty) :
    block e G (fun _ => 1) = 1 := by
  have hk : (G.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hG).ne'
  simp [block_apply, energy_apply, hk]

variable [DecidableEq J]

theorem sum_sq_axis (G : Finset J) (j : J) :
    ∑ l ∈ G, (axis j l) ^ 2 = if j ∈ G then 1 else 0 := by
  simp [axis, ite_pow]

theorem energy_axis (G : Finset J) (j : J) :
    energy G (axis j) = if j ∈ G then 2 * (G.card - 1 : ℝ) else 0 := by
  rw [variance, sum_sq_axis]
  by_cases h : j ∈ G <;> simp [axis, h]

theorem block_axis (e : ℝ) (G : Finset J) (j : J) :
    block e G (axis j) = if j ∈ G then
      (G.card : ℝ)⁻¹ * (1 + 2 * (G.card - 1 : ℝ) * (e⁻¹ - 1)) else 0 := by
  rw [block_apply, energy_axis, sum_sq_axis]
  split <;> ring

variable [Fintype J]

theorem envelope_axis (K : ℝ) (j : J) :
    envelope J K (axis j) = (d J)⁻¹ + 2 * K * (d J - 1) := by
  rw [envelope_apply, average_apply, sum_sq_axis, energy_axis]
  simp only [mem_univ, ite_true, card_univ, d]
  ring

omit [DecidableEq J] in
theorem envelope_one (K : ℝ) (hd : 0 < d J) : envelope J K (fun _ => 1) = 1 := by
  rw [envelope_apply, average_apply, energy_apply]
  unfold d at hd ⊢
  simp [hd.ne']

omit [DecidableEq J] in
theorem envelope_pos {K : ℝ} (hK : 0 ≤ K) (hd : 0 < d J) (z : J → ℝ) (hz : z ≠ 0) :
    0 < envelope J K z := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  change z j ≠ 0 at hj
  have hp : 0 < ∑ u, z u ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, sq_pos_of_ne_zero hj⟩
  rw [envelope_apply, average_apply]
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hK (energy_nonneg _ _))

namespace Scale
variable (s : Scale J)

def p : ℝ := (d J * (1 + 2 * s.K * d J * (d J - 1)))⁻¹
def mass : ℝ := s.p * d J

omit [DecidableEq J] in
theorem p_pos : 0 < s.p := by
  have hd := s.d_pos
  have hk := s.K_pos
  have ho : 0 < d J - 1 := by linarith only [s.two]
  unfold p; positivity

omit [DecidableEq J] in
theorem mass_pos : 0 < s.mass := mul_pos s.p_pos s.d_pos

def gram : Form J := s.mass • envelope J s.K

omit [DecidableEq J] in
theorem gram_apply (z : J → ℝ) : s.gram z = s.mass * envelope J s.K z := rfl

theorem gram_axis (j : J) : s.gram (axis j) = (d J)⁻¹ := by
  have hd := s.d_pos
  have hp : 0 < 1 + 2 * s.K * d J * (d J - 1) :=
    add_pos one_pos (mul_pos (mul_pos (mul_pos (by norm_num) s.K_pos) hd)
      (by linarith only [s.two]))
  rw [gram_apply, envelope_axis, mass, p]
  field_simp
  linear_combination inv_mul_cancel₀ hp.ne'

omit [DecidableEq J] in
theorem gram_plus : plus s.gram = s.p := by
  rw [plus, gram_apply, envelope_one s.K s.d_pos, mass]
  have := s.d_pos
  field_simp

theorem gram_unit : weight s.gram = 1 := by
  simp only [weight, gram_axis, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ s.d_pos.ne'

def source : Source J where
  gram := s.gram
  positive z hz := mul_pos s.mass_pos (envelope_pos s.K_pos.le s.d_pos z hz)
  unit := s.gram_unit

/-- A named Alice effect in the coordinates of the Gram form. -/
def effect (t : ℝ) (G : Finset J) : Form J := (s.mass * t) • block s.e G

omit [DecidableEq J] in
theorem effect_apply (t : ℝ) (G : Finset J) (z : J → ℝ) :
    s.effect t G z = s.mass * t * block s.e G z := rfl

omit [DecidableEq J] in
theorem effect_nonneg {t : ℝ} (ht : 0 ≤ t) (G : Finset J) (z : J → ℝ) :
    0 ≤ s.effect t G z :=
  mul_nonneg (mul_nonneg s.mass_pos.le ht) (block_nonneg s.pos s.e_le G z)

omit [DecidableEq J] in
theorem effect_plus (t : ℝ) {G : Finset J} (hG : G.Nonempty) :
    plus (s.effect t G) = s.p * t := by
  rw [plus, effect_apply, block_one s.e hG, mass]
  have := s.d_pos
  field_simp

theorem effect_axis (t : ℝ) (G : Finset J) (j : J) :
    s.effect t G (axis j) =
      if j ∈ G then s.mass * t * ((G.card : ℝ)⁻¹ *
        (1 + 2 * (G.card - 1 : ℝ) * (s.e⁻¹ - 1))) else 0 := by
  rw [effect_apply, block_axis, mul_ite, mul_zero]

theorem effect_off {G : Finset J} {j : J} (hj : j ∉ G) (t : ℝ) :
    s.effect t G (axis j) = 0 := by rw [effect_axis, ite_eq_right hj]

theorem effect_on {G : Finset J} {j : J} (hj : j ∈ G) {t : ℝ} (ht : 0 ≤ t) :
    s.p * t ≤ s.effect t G (axis j) := by
  have hg : (1 : ℝ) ≤ G.card := by exact_mod_cast card_pos.mpr ⟨j,hj⟩
  have hl : (G.card : ℝ) ≤ d J := by unfold d; exact_mod_cast card_le_univ G
  have hp : 0 < (G.card : ℝ) := by linarith only [hg]
  have hi : 1 ≤ 1 + 2 * (G.card - 1 : ℝ) * (s.e⁻¹ - 1) := by
    have h : 0 ≤ s.e⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ s.pos).mpr s.e_le)
    exact le_add_of_nonneg_right (mul_nonneg (by linarith only [hg]) h)
  rw [effect_axis, ite_eq_left hj, mass]
  calc
    _ ≤ s.p * d J * t * ((G.card : ℝ)⁻¹ * 1) := by
      rw [mul_one, le_mul_inv_iff₀ hp]
      have := mul_le_mul_of_nonneg_left hl (mul_nonneg s.p_pos.le ht)
      linarith only [this]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by positivity))
      (mul_nonneg s.mass_pos.le ht)

end Scale

end CHSH.Incidence
