module
public import LeanSmallProblems.CHSH.TripState

/-! # Choosing a single optimal state simultaneously for all directions -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum

namespace W

def gain (p u v : ℝ) := p * u + (1 - p) * v

structure Choice (p u v : ℝ) : Prop where
  left : 0 ≤ u
  right : 0 ≤ v
  pos : 0 < S u v
  budget : p * u ^ 2 + (1 - p) * v ^ 2 = priceSlope p * S u v

variable {p u v : ℝ}

theorem choose (hp : 0 ≤ p) (hq : p ≤ 1) : ∃ u v, Choice p u v := by
  obtain ⟨h, he, _, eq⟩ := slope hp hq
  rcases hp.eq_or_lt with h0|h0
  · refine ⟨1, 0, by norm_num, le_rfl, by norm_num [S], ?_⟩
    have e : priceSlope p = 0 := by linarith
    rw [e, ← h0]
    ring
  let s := priceSlope p
  have hs : 0 ≤ p - s := sub_nonneg.mpr he
  refine ⟨s, 2 * (p - s), h, by positivity, ?_, ?_⟩
  · have hss : 0 ≤ s := h
    have a1 : 0 < s + 2 * (p - s) := by unfold s; linarith
    unfold S
    linarith only [sq_pos_of_pos a1, sq_nonneg s, sq_nonneg (2 * (p - s))]
  · dsimp only [s, S]
    linarith only [congrArg (fun x => (p - priceSlope p) * x) eq]

theorem Choice.gain_pos (h : Choice p u v) (hp : 0 < p) (hq : p < 1) :
    0 < gain p u v := by
  have m := h.left
  have n := h.right
  rcases m.eq_or_lt with hx|hx
  · have hy : 0 < v := by
      rcases n.eq_or_lt with e|e
      · have hh := h.pos
        simp [← hx, ← e, S] at hh
      exact e
    exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le m)
      (mul_pos (sub_pos.mpr hq) hy)
  exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg (sub_nonneg.mpr hq.le) n)

/-- The unperturbed weighted correlation. -/
theorem Choice.hit (h : Choice p u v) :
    p * (2 * v * (u + v)) + (1 - p) * (2 * u * (u + v)) = (2 * optimum p - 1) * (2 * S u v) := by
  have e := h.budget
  unfold priceSlope S at e
  rw [optimum, rad_eq, S]
  linarith only [e]

theorem opt_le (hp : 0 ≤ p) (hq : p ≤ 1) : optimum p ≤ 1 := by
  have h := (slope hp hq).1
  unfold priceSlope at h
  rw [optimum, rad_eq]
  linarith only [h]

def win (p : ℝ) (w : Space) (n : Vec) :=
  (1 + p * ⟪w, ref n (bob n w)⟫ + (1 - p) * ⟪w, ref n (carol n w)⟫) / 2

theorem Choice.diff (h : Choice p u v) (k : ℝ) {n : Vec} (hn : ⟪n, n⟫ = 1) :
    2 * (2 * S u v + k ^ 2) * (win p (psi u v k) n - optimum p) =
      2 * k * gain p u v * spread n - k ^ 2 * (Z n ^ 2 + (2 * optimum p - 1)) := by
  have d := h.pos
  have e : 2 * S u v + k ^ 2 ≠ 0 := by positivity
  rw [win, psi_left d k hn, psi_right d k hn]
  field_simp
  unfold gain
  linarith only [h.hit]

theorem Choice.exact (h : Choice p u v) {n : Vec} (hn : ⟪n, n⟫ = 1) :
    win p (psi u v 0) n = optimum p := by
  have e := h.diff 0 hn
  have d := h.pos
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show 2 * (2 * S u v + (0:ℝ) ^ 2)*
    (win p (psi u v 0) n - optimum p) = 0 by rw [e]; ring)).resolve_left
  positivity

theorem every_direction (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∃ w : Space, ⟪w, w⟫ = 1 ∧ ∀ n : Vec, ⟪n, n⟫ = 1 → win p w n = optimum p := by
  obtain ⟨u, v, h⟩ := choose hp hq
  exact ⟨psi u v 0, psi_unit h.pos 0, fun _ hn => h.exact hn⟩

end W

end CHSH.Trip
