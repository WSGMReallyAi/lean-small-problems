module
public import LeanSmallProblems.CHSH.TripAxes

/-! # The exact one-prior test for a common orthogonal frame -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

variable {ν : I → ℝ} {t : ℝ}

def blend (μ ν : I → ℝ) (t : ℝ) (i : I) :=
  ((t + 2) * μ i + (2 * t + 1) * ν i) / (3 * (t + 1))

theorem blend_law (L : Law μ n) (K : Law ν n) (ht : 0 < t) :
    Law (blend μ ν t) n := by
  refine ⟨fun i => ?_, ?_, L.unit⟩
  · have _ := L.pos i
    have _ := K.pos i
    unfold blend
    positivity
  · unfold blend
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, L.total, K.total,
      div_eq_iff (by positivity : (3 : ℝ) * (t + 1) ≠ 0)]
    ring

theorem MinAt.necessary (L : Law μ n) (K : Law ν n) (ht : 0 < t)
    (m : MinAt μ ν n (prior t)) : Isotropic (blend μ ν t) n := by
  apply of_flat (blend_law L K ht)
  intro e r
  have h := cancellation L K r (prior_range ht).1.le (prior_range ht).2.le (prior_choice ht) m
  rw [mul_one] at h
  have z := eliminate_prior ht h
  unfold drift at z ⊢
  simp only [blend, div_mul_eq_mul_div, ← sum_div, add_mul _ _ (spread _),
    mul_assoc _ (μ _) _, mul_assoc _ (ν _) _, sum_add_distrib, ← mul_sum, z, zero_div]

theorem axis_mass (L : Law μ n) (ax : Axial n) (iso : Isotropic μ n) (i : I) :
    μ i = 1 / 3 := by
  have h := iso (n i)
  rw [sum_eq_single i, L.unit i, one_pow, mul_one] at h
  · exact h
  · intro j _ e
    rw [ax i j e.symm, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · simp

theorem Game.axial_upper (L : Law μ n) (K : Law ν n) (ht : 0 < t)
    (card : Fintype.card I = 3) (ax : Axial n) (m : Balanced μ ν t) :
    G.separate μ ν (prior t) ≤ optimum (prior t) := by
  have e := sort_bound L K ht m card (G.left G.state) (G.right G.state)
    fun _ _ _ ij ik jk => G.axial_vertex ax ht ij ik jk
  have z : prior t * E μ (G.left G.state) + (1 - prior t) * E ν (G.right G.state) ≤
      2 * optimum (prior t) - 1 := by
    rw [prior_opt ht, le_div_iff₀ (denom_pos ht), add_mul,
      mul_right_comm _ _ (denom t), prior_id ht, mul_right_comm _ _ (denom t), prior_other ht]
    exact e
  unfold Game.separate
  linarith only [z]

theorem axial_iff (L : Law μ n) (K : Law ν n) (ht : 0 < t)
    (card : Fintype.card I = 3) (ax : Axial n) :
    MinAt μ ν n (prior t) ↔ Balanced μ ν t := by
  constructor
  · intro m i
    have h := axis_mass (blend_law L K ht) ax (m.necessary L K ht) i
    rw [blend, div_eq_iff (by positivity : (3 : ℝ) * (t + 1) ≠ 0)] at h
    linarith only [h]
  exact fun m G => G.axial_upper L K ht card ax m

end CHSH.Trip.W
