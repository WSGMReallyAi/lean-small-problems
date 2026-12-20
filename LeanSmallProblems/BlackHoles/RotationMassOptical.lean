module
public import LeanSmallProblems.BlackHoles.RotationFlowComparison

/-! # Shared dimensionless variables and the zero-energy optical distance -/
@[expose] public section
noncomputable section
namespace RotationMassOptical

theorem dimension {a : ℝ} (ha : 0 < a) :
    1 + 1 / a = 2 / (2 * a / (a + 1)) := by
  field_simp

theorem normalize {g : ℝ} (hg : 0 < g) (Q α σ : ℝ) :
    (√g * Q) ^ 2 = g * Q ^ 2 ∧ α / √g * (√g * σ) = α * σ ∧
      (√g * Q) ^ 2 * (α / √g) = √g * (Q ^ 2 * α) := by
  have hp := Real.sqrt_pos.mpr hg
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt hg.le]
  · field_simp
  · field_simp

theorem weighted {w : ℝ} (hw : 0 ≤ w) (v : ℝ) :
    v ^ 2 / 4 + w - √w * v = (v / 2 - √w) ^ 2 := by
  nlinarith [Real.sq_sqrt hw]

theorem equal_cost {w : ℝ} (hw : 0 ≤ w) :
    (2 * √w) ^ 2 / 4 + w = √w * (2 * √w) ∧ √w * (2 * √w) = 2 * w := by
  constructor <;> nlinarith [Real.sq_sqrt hw]

theorem truncate {m d w : ℝ} (hd : d ≤ m) (hu : m ≤ d + 2 * √w) :
    0 ≤ m - d ∧ m - d ≤ 2 * √w := by
  constructor <;> linarith

theorem normal_branch {v k b : ℝ} (hv : 0 < v) (hk : 0 < k)
    (he : v ^ 2 = k ^ 2 + b) (hb : 0 ≤ b) : k ≤ v := by nlinarith

theorem lower {s g v : ℝ} (hg : 0 < g)
    (h : 2 * s ≤ g * v) : 2 * s / g ≤ v := by
  rw [div_le_iff₀ hg]
  linarith

theorem scale_area {h X : ℝ} :
    h * Real.exp (X / 2) * Real.exp (-X / 2) = h := by
  rw [mul_assoc, ← Real.exp_add]
  rw [show X / 2 + -X / 2 = 0 by ring, Real.exp_zero, mul_one]

theorem threshold_order {m n : ℝ} (h : ∀ ε : ℝ, 0 < ε → m ≤ n + ε) : m ≤ n := by
  by_contra! he
  linarith [h ((m - n) / 2) (by linarith)]

/-- A convex combination of the active rows at zero gives a uniform lower
bound for the exponential potential without any bound on their lengths. -/
theorem hull {ι : Type*} [Fintype ι] (w z r : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hz : ∑ i, r i * z i = 0) (hw : ∀ i, c * r i ≤ w i) :
    c ≤ ∑ i, w i * Real.exp (z i) := by
  calc
    c = ∑ i, c * (r i * z i + r i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hs, hz]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z i))
        (mul_nonneg hc (hr i))
      linarith only [e, mul_le_mul_of_nonneg_right (hw i) (Real.exp_pos (z i)).le]


open Set

/-- The two radial flux derivatives in the combination Ric(t,t) + a Ric(θ,θ)
(in mixed components), with w = P^(a-1). -/
theorem flux {a w b c d : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hr : -b / 2 + a * (a * w - c) = 0)
    (hf : a * (a * w) * d = b + 2 * a * c) : d = 2 := by
  apply mul_left_cancel₀ (ne_of_gt (mul_pos ha (mul_pos ha hw)))
  linarith only [hr, hf]

theorem affine {F : ℝ → ℝ} {v : ℝ}
    (hd : ∀ s ≥ (0 : ℝ), HasDerivAt F v s) {s : ℝ} (hs : 0 ≤ s) :
    F s = F 0 + v * s := by
  let G := fun x => F x - v * x
  have h (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivAt G 0 x := by
    have hu := (hd x hx).sub ((hasDerivAt_id' x).const_mul v)
    rw [mul_one, sub_self] at hu
    exact hu
  have he (x : ℝ) (hx : x ∈ interior (Ici (0 : ℝ))) : deriv G x = 0 :=
    (h x (interior_subset hx)).deriv
  have hc : ContinuousOn G (Ici 0) := fun x hx => (h x hx).continuousAt.continuousWithinAt
  have ht : DifferentiableOn ℝ G (interior (Ici 0)) :=
    fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hu := monotoneOn_of_deriv_nonneg (convex_Ici _) hc ht (fun x hx => (he x hx).ge)
  have hl := antitoneOn_of_deriv_nonpos (convex_Ici _) hc ht (fun x hx => (he x hx).le)
  have heq : G s = G 0 := le_antisymm (hl le_rfl hs hs) (hu le_rfl hs hs)
  simpa [G, sub_eq_iff_eq_add] using heq

/-- In the outward coordinate s vanishing on the horizon the orbit polynomial
is forced by its initial data and its constant second derivative. -/
theorem quadratic {H P : ℝ → ℝ} (hz : H 0 = 0)
    (hd : ∀ s ≥ (0 : ℝ), HasDerivAt H (P s) s)
    (hp : ∀ s ≥ (0 : ℝ), HasDerivAt P 2 s) {s : ℝ} (hs : 0 ≤ s) :
    H s = s * (s + P 0) := by
  have h (x : ℝ) (hx : 0 ≤ x) : HasDerivAt (fun u => H u - u ^ 2) (P 0) x := by
    convert (hd x hx).sub ((hasDerivAt_id' x).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, affine hp hx]
    ring
  have he := affine h hs
  simp only [hz] at he
  linarith

end RotationMassOptical
