module
public import LeanSmallProblems.CHSH.TripPrice

/-! # A strict improvement for any imbalance of two coordinate energies -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum

namespace W

variable {I : Type*} [Fintype I] {μ : I → ℝ} {d : I → Vec} {p u v : ℝ}

structure Law (μ : I → ℝ) (d : I → Vec) : Prop where
  pos : ∀ i, 0 ≤ μ i
  total : ∑ i, μ i = 1
  unit : ∀ i, ⟪d i, d i⟫ = 1

def mean (μ : I → ℝ) (d : I → Vec) (p : ℝ) (w : Space) :=
  ∑ i, μ i * win p w (d i)

def drift (μ : I → ℝ) (d : I → Vec) := ∑ i, μ i * spread (d i)

theorem Law.constant (L : Law μ d) (h : Choice p u v) :
    mean μ d p (psi u v 0) = optimum p := by
  unfold mean
  calc
    _ = ∑ i, μ i * optimum p :=
      sum_congr rfl fun i _ => by rw [h.exact (L.unit i)]
    _ = _ := by rw [← sum_mul, L.total, one_mul]

theorem Law.perturbation (L : Law μ d) (h : Choice p u v) (hp : 0 ≤ p) (hq : p ≤ 1)
    (k : ℝ) : 2 * k * gain p u v * drift μ d - 2 * k ^ 2 ≤
      2 * (2 * S u v + k ^ 2) * (mean μ d p (psi u v k) - optimum p) := by
  have point (i : I) :
      2 * k * gain p u v * (μ i * spread (d i)) - μ i * (2 * k ^ 2) ≤
        2 * (2 * S u v + k ^ 2) * (μ i * win p (psi u v k) (d i) - μ i * optimum p) := by
    have e := L.unit i
    rw [dot_vec] at e
    have z : Z (d i) ^ 2 + (2 * optimum p - 1) ≤ 2 := by
      linarith only [e, sq_nonneg (X (d i)), sq_nonneg (Y (d i)), opt_le hp hq]
    linarith only [congrArg (fun x => μ i * x) (h.diff k (L.unit i)),
      mul_le_mul_of_nonneg_left z (mul_nonneg (L.pos i) (sq_nonneg k))]
  have e := sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, L.total, one_mul] at e
  exact e

/-- A quantitative certificate. The perturbed vector is normalized in the same
space and the three families of measurements have not changed. -/
theorem Law.improve (L : Law μ d) (hp : 0 < p) (hq : p < 1)
    (he : drift μ d ≠ 0) : ∃ w : Space, ⟪w, w⟫ = 1 ∧ optimum p < mean μ d p w := by
  obtain ⟨u, v, h⟩ := choose hp.le hq.le
  let k := gain p u v * drift μ d / 2
  refine ⟨psi u v k, psi_unit h.pos k, ?_⟩
  have pos : 0 < (gain p u v * drift μ d) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (h.gain_pos hp hq).ne' he)
  have hd := h.pos
  have e := L.perturbation h hp.le hq.le k
  have t : 0 < 2 * k * gain p u v * drift μ d - 2 * k ^ 2 := by
    dsimp only [k]
    linarith only [pos]
  exact sub_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le t e) (by positivity))

theorem Law.move {e : I → Vec} (L : Law μ d)
    (rot : ∀ i j, ⟪e i, e j⟫ = ⟪d i, d j⟫) : Law μ e :=
  ⟨L.pos, L.total, fun i => (rot i i).trans (L.unit i)⟩

end W

end CHSH.Trip
