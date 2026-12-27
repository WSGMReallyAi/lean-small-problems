module
public import LeanSmallProblems.CHSH.TripSeparated

/-! # Interior priors determine independent combinations of the two moments -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

def denom (t : ℝ) := a t + b t
def prior (t : ℝ) := a t / denom t

variable {s t : ℝ}

theorem denom_pos (h : 0 < t) : 0 < denom t := by unfold denom a b; positivity

theorem prior_id (h : 0 < t) : prior t * denom t = a t :=
  div_mul_cancel₀ _ (denom_pos h).ne'

theorem prior_other (h : 0 < t) : (1 - prior t) * denom t = b t := by
  rw [sub_mul, prior_id h, one_mul, denom, add_sub_cancel_left]

theorem prior_range (h : 0 < t) : 0 < prior t ∧ prior t < 1 := by
  have d := denom_pos h
  exact ⟨div_pos (by unfold a; positivity) d,
    (div_lt_one d).mpr (by unfold denom; exact lt_add_of_pos_right _ (by unfold b; positivity))⟩

theorem prior_choice (h : 0 < t) : Choice (prior t) 1 t := by
  have d := denom_pos h
  have H : rad (prior t) * denom t = denom t - 3 * t := by
    have h₁ : (rad (prior t) * denom t) ^ 2 = (denom t - 3 * t) ^ 2 := by
      rw [mul_pow, rad_sq]
      have e : prior t * (1 - prior t) * denom t ^ 2 = a t * b t := by
        rw [sq, mul_mul_mul_comm, prior_id h, prior_other h]
      unfold denom a b at e ⊢
      linarith only [e]
    apply (sq_eq_sq₀ (by unfold rad; positivity) _).mp h₁
    unfold denom a b
    linarith only [h, sq_nonneg t]
  refine ⟨zero_le_one, h.le, by unfold S; positivity, ?_⟩
  apply mul_right_cancel₀ d.ne'
  simp only [add_mul, mul_right_comm (prior t) _ (denom t),
    mul_right_comm (1 - prior t) _ (denom t), prior_id h, prior_other h, priceSlope, S]
  unfold denom a b at H ⊢
  linarith only [congrArg (fun x => x * (1 + t + t ^ 2)) H]

theorem prior_opt (h : 0 < t) :
    2 * optimum (prior t) - 1 = Block.c t / denom t := by
  have e := (prior_choice h).hit
  apply (eq_div_iff (denom_pos h).ne').mpr
  apply mul_left_cancel₀ (a := 2 * S 1 t) (by unfold S; positivity)
  have hi := congrArg (fun x => x * denom t) e
  simp only [add_mul, mul_right_comm (prior t) _ (denom t),
    mul_right_comm (1 - prior t) _ (denom t), prior_id h, prior_other h] at hi
  unfold denom a b Block.c S at *
  linarith only [hi]

theorem eliminate_prior {x y : ℝ} {q : ℝ} (hq : 0 < q)
    (e : prior q * x + (1 - prior q) * q * y = 0) :
    (q + 2) * x + (2 * q + 1) * y = 0 := by
  have h := congrArg (fun v => v * denom q) e
  simp only [add_mul, zero_mul, mul_right_comm _ y (denom q),
    mul_right_comm _ x (denom q), mul_right_comm _ q (denom q),
    prior_id hq, prior_other hq, a, b] at h
  apply (mul_eq_zero.mp (show q * ((q + 2) * x + (2 * q + 1) * y) = 0 by
    linarith only [h])).resolve_left hq.ne'

theorem two_equations {x y : ℝ} (hs : 0 < s) (ht : 0 < t) (ne : s ≠ t)
    (u : prior s * x + (1 - prior s) * s * y = 0)
    (v : prior t * x + (1 - prior t) * t * y = 0) : x = 0 ∧ y = 0 := by
  have hu := eliminate_prior hs u
  have hv := eliminate_prior ht v
  have hy : (s - t) * (x + 2 * y) = 0 := by linarith only [hu, hv]
  have hh := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr ne)
  constructor <;> linarith only [hu, hh, congrArg (fun z => s * z) hh]

end CHSH.Trip.W
