module
public import LeanSmallProblems.CHSH.TripPrior

/-! # Testing two receiver laws with the same perturbation -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum Centered.Bundle
set_option synthInstance.maxSize 4096
variable {I : Type*} {n : I → Vec} {p u v : ℝ}

variable [Fintype I] {μ ν : I → ℝ} {e : I → Vec} {t s : ℝ}

theorem split_perturb (L : Law μ n) (K : Law ν n) (r : Congruent n e)
    (hp : 0 ≤ p) (hq : p ≤ 1) (h : Choice p u v) (k : ℝ) :
    let G := build L r (psi u v k) (psi_unit h.pos k)
    let d := p * u * drift μ e + (1 - p) * v * drift ν e
    2 * k * d - 2 * k ^ 2 ≤ 2 * (2 * S u v + k ^ 2) * (G.separate μ ν p - optimum p) := by
  let G := build L r (psi u v k) (psi_unit h.pos k)
  let D := 2 * S u v + k ^ 2
  have pos : D ≠ 0 := by have _ := h.pos; unfold D; positivity
  have z (i : I) : Z (e i) ^ 2 ≤ 1 := by
    have hi := (L.move r).unit i
    rw [dot_vec] at hi
    linarith only [hi, sq_nonneg (X (e i)), sq_nonneg (Y (e i))]
  have hx (i : I) : 2 * v * (u + v) + 2 * k * u * spread (e i) - k ^ 2 ≤ D * G.left G.state i := by
    simp only [G, Game.left, build, psi_left h.pos k ((L.move r).unit i)]
    rw [mul_div_cancel₀ _ pos]
    linarith only [mul_le_mul_of_nonneg_left (z i) (sq_nonneg k)]
  have hy (i : I) : 2 * u * (u + v) + 2 * k * v * spread (e i) - k ^ 2 ≤ D * G.right G.state i := by
    simp only [G, Game.right, build, psi_right h.pos k ((L.move r).unit i)]
    rw [mul_div_cancel₀ _ pos]
    linarith only [mul_le_mul_of_nonneg_left (z i) (sq_nonneg k)]
  have m := E_mono L hx
  have b := E_mono K hy
  simp only [E_sub, E_add, E_l, E_const L, E_const K] at m b
  have l := mul_le_mul_of_nonneg_left m hp
  have q := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hq)
  change 2 * k * (p * u * drift μ e + (1 - p) * v * drift ν e) - 2 * k ^ 2 ≤
    2 * (2 * S u v + k ^ 2) * (G.separate μ ν p - optimum p)
  unfold Game.separate drift
  unfold E D at l q
  unfold E
  linarith only [l, q, h.hit, mul_le_mul_of_nonneg_right (opt_le hp hq) (sq_nonneg k)]

def MinAt (μ ν : I → ℝ) (n : I → Vec) (p : ℝ) :=
  ∀ G : Game Space n, G.separate μ ν p ≤ optimum p

theorem cancellation (L : Law μ n) (K : Law ν n) (r : Congruent n e)
    (hp : 0 ≤ p) (hq : p ≤ 1) (h : Choice p u v) (m : MinAt μ ν n p) :
    p * u * drift μ e + (1 - p) * v * drift ν e = 0 := by
  let d := p * u * drift μ e + (1 - p) * v * drift ν e
  have s := split_perturb L K r hp hq h (d / 2)
  have l := h.pos
  have z : 2 * (2 * S u v + (d / 2) ^ 2) *
      ((build L r (psi u v (d / 2)) (psi_unit h.pos _)).separate
      μ ν p - optimum p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (m _))
  by_contra! ne
  have hd : 0 < d ^ 2 := sq_pos_of_ne_zero ne
  have e' : 2 * (d / 2) * d - 2 * (d / 2) ^ 2 ≤ 0 := le_trans s z
  linarith only [hd, e']

theorem two_priors (L : Law μ n) (K : Law ν n) (hs : 0 < s) (ht : 0 < t) (ne : s ≠ t) :
    (MinAt μ ν n (prior s) ∧ MinAt μ ν n (prior t)) ↔
      Isotropic μ n ∧ Isotropic ν n := by
  constructor
  · rintro ⟨ms, mt⟩
    have h (z) (r : Congruent n z) : drift μ z = 0 ∧ drift ν z = 0 := by
      apply two_equations hs ht ne
      · simpa only [mul_one] using cancellation L K r (prior_range hs).1.le
          (prior_range hs).2.le (prior_choice hs) ms
      · simpa only [mul_one] using cancellation L K r (prior_range ht).1.le
          (prior_range ht).2.le (prior_choice ht) mt
    exact ⟨of_flat L fun z r => (h z r).1, of_flat K fun z r => (h z r).2⟩
  rintro ⟨a, b⟩
  exact ⟨fun G => G.split_upper L K a b (prior_range hs).1.le (prior_range hs).2.le,
    fun G => G.split_upper L K a b (prior_range ht).1.le (prior_range ht).2.le⟩

end CHSH.Trip.W
