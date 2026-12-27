module
public import LeanSmallProblems.BlackHoles.RotationVectorBridge

/-! # Static transverse modes at a balanced charge vector

We work with the physical rod length h, the shift b of the static harmonic
function and the variable r > h. The radial equation is taken as input.
The change of variable and the divergence operator are differentiated here.
-/
@[expose] public section
noncomputable section
namespace RotationImbalanceMode

def coord (h b r : ℝ) := 1 + 2 * b * (r - h) / (h * (r + b))

def jac (h b r : ℝ) := 2 * b * (b + h) / (h * (r + b) ^ 2)

theorem horizon (h b : ℝ) : coord h b h = 1 := by simp [coord]

theorem range {h b r : ℝ} (hh : 0 < h) (hb : 0 < b) (hr : h < r) :
    1 < coord h b r ∧ coord h b r < 1 + 2 * b / h := by
  have h₁ : 0 < r := hh.trans hr
  have h₂ := sub_pos.mpr hr
  unfold coord
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · apply add_lt_add_right
    field_simp
    nlinarith

theorem coordDeriv {h b r : ℝ} (hh : 0 < h) (hb : 0 < b) (hr : h < r) :
    HasDerivAt (coord h b) (jac h b r) r := by
  have hr₀ := hh.trans hr
  have hn : h * (r + b) ≠ 0 := by positivity
  have H := ((((hasDerivAt_id' r).sub_const h).const_mul (2 * b)).div
    (((hasDerivAt_id' r).add_const b).const_mul h) hn).const_add 1
  unfold coord jac
  convert H using 1
  field_simp
  ring

theorem radialFlux {h b r : ℝ} (hh : 0 < h) (hb : 0 < b) (hr : h < r) :
    r * (r - h) * jac h b r = h / 2 * (coord h b r ^ 2 - 1) := by
  have hr₀ := hh.trans hr
  unfold jac coord
  field_simp
  ring

/-- Equality of the transformed and radial divergence operators, including
the first derivative contribution. The Legendre derivative can be arbitrary. -/
theorem radialOperator {h b r : ℝ} (hh : 0 < h) (hb : 0 < b) (hr : h < r)
    (w : ℝ → ℝ) (hw : ∀ s, h < s → DifferentiableAt ℝ w (coord h b s))
    {D : ℝ} (hd : HasDerivAt (fun x => (x ^ 2 - 1) * deriv w x) D (coord h b r)) :
    HasDerivAt (fun s => s * (s - h) * deriv (w ∘ coord h b) s)
      (b * (b + h) / (r + b) ^ 2 * D) r := by
  have hr₀ := hh.trans hr
  have H := (hd.comp r (coordDeriv hh hb hr)).const_mul (h / 2)
  have hc : b * (b + h) / (r + b) ^ 2 * D = h / 2 * (D * jac h b r) := by
    unfold jac
    field_simp
  rw [hc]
  apply H.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with s hs
  change s * (s - h) * deriv (w ∘ coord h b) s =
    h / 2 * ((coord h b s ^ 2 - 1) * deriv w (coord h b s))
  rw [((hw s hs).hasDerivAt.comp s (coordDeriv hh hb hs)).deriv]
  linear_combination deriv w (coord h b s) * radialFlux hh hb hs

open Filter Topology

theorem infinity {h b : ℝ} (hh : 0 < h) (hb : 0 < b) :
    Tendsto (coord h b) atTop (𝓝 (1 + 2 * b / h)) := by
  have ht : Tendsto (fun r : ℝ => r + b) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun r => le_add_of_nonneg_right hb.le) tendsto_id
  have hd := (tendsto_const_nhds (x := 2 * b * (b + h) / h)).div_atTop ht
  have hu := (tendsto_const_nhds (x := 1 + 2 * b / h)).sub hd
  rw [sub_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change 1 + 2 * b / h - 2 * b * (b + h) / h / (r + b) = coord h b r
  unfold coord
  field_simp
  ring

/-- Here B is the squared norm of the mean coupling, and μ is a transverse
eigenvalue of the charge-weighted covariance of the coupling rows. -/
def mode (B μ : ℝ) := 2 * μ / (1 + B)

/-- Equivalence at every exterior point, in both directions. -/
theorem legendre_iff {h b r q B μ : ℝ} (hh : 0 < h) (hb : 0 < b) (hr : h < r)
    (hq : q ^ 2 = b * (b + h) / (1 + B))
    (w : ℝ → ℝ) (hw : ∀ s, h < s → DifferentiableAt ℝ w (coord h b s))
    (hd : DifferentiableAt ℝ (fun x => (x ^ 2 - 1) * deriv w x) (coord h b r)) :
    HasDerivAt (fun s => s * (s - h) * deriv (w ∘ coord h b) s)
        (2 * q ^ 2 * μ / (r + b) ^ 2 * w (coord h b r)) r ↔
      HasDerivAt (fun x => (x ^ 2 - 1) * deriv w x)
        (mode B μ * w (coord h b r)) (coord h b r) := by
  have hr₀ := hh.trans hr
  have hp : 0 < b * (b + h) / (r + b) ^ 2 := by positivity
  have ht : 2 * q ^ 2 * μ / (r + b) ^ 2 * w (coord h b r) =
      b * (b + h) / (r + b) ^ 2 * (mode B μ * w (coord h b r)) := by
    rw [hq]
    unfold mode
    ring
  rw [ht]
  constructor
  · intro H
    have he := (radialOperator hh hb hr w hw hd.hasDerivAt).unique H
    rw [← mul_left_cancel₀ hp.ne' he]
    exact hd.hasDerivAt
  · exact radialOperator hh hb hr w hw

theorem gap {B μ : ℝ} (hB : 0 ≤ B) (hμ : 0 < μ) (hlt : μ < 1 + B) (l : ℕ) :
    mode B μ ≠ (l : ℝ) * (l + 1) := by
  have hl : mode B μ < 2 := by
    unfold mode
    apply (div_lt_iff₀ (by positivity : 0 < 1 + B)).mpr
    linarith
  rcases Nat.eq_zero_or_pos l with h | h
  · subst l
    simp only [Nat.cast_zero, zero_mul]
    unfold mode
    exact ne_of_gt (by positivity)
  · have h₁ : (1 : ℝ) ≤ l := by exact_mod_cast h
    apply ne_of_lt
    nlinarith

/-- Equal charge weights and equal row norms give squared mean and squared
difference (of the half-sum and half-difference) directly from the Gram matrix. -/
theorem twoRows (d c : ℝ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖ ^ 2 = d) (hv : ‖v‖ ^ 2 = d) (hc : inner ℝ u v = c) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = (d + c) / 2 ∧
    ‖(1 / 2 : ℝ) • (u - v)‖ ^ 2 = (d - c) / 2 ∧
    inner ℝ ((1 / 2 : ℝ) • (u + v)) ((1 / 2 : ℝ) • (u - v)) = 0 := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    mul_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real, hu, hv, hc]
  refine ⟨by ring, by ring, ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv,
    real_inner_comm v u]
  ring

theorem fiveOne :
    mode ((5 + 1) / 2) ((5 - 1) / 2) = 1 ∧
      ∀ l : ℕ, mode ((5 + 1) / 2) ((5 - 1) / 2) ≠ (l : ℝ) * (l + 1) := by
  refine ⟨by norm_num [mode], fun l => gap ?_ ?_ ?_ l⟩ <;> norm_num

end RotationImbalanceMode
